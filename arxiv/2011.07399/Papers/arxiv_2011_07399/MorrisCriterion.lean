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

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Domination
public import Papers.arxiv_2011_07399.Patchwork

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Order-Convex Realizations of Interval Graphs and Morris's Criterion

This module formalizes the first half of Section 7 (Proposition 18, Eqs. (2)–(3)) of
George M. Bergman, *A type of algebraic structure related to sets of intervals*
(`arXiv:2011.07399v1`). All results are proved under standard Lean axioms.

Given a family `C : Set (Set Ω)` of subsets of a ground set `Ω`, Section 7 relates Wehrung's
simultaneous order-convexity question (`AdmitsConvexLinearOrder C`) to real interval graphs
(`SimpleGraph.IsIntervalGraph` from `PaperLib.Combinatorics.IntervalGraph.Basic`) and set
intersection graphs (`setIntersectionGraph`, specializing `SimpleGraph.setFamilyGraph` from
`PaperLib.Combinatorics.IntervalGraph.Domination`):

1. **Order-convex intersection characterization of finite interval graphs**: a finite simple graph
   `G` is a real interval graph — equivalently, the set intersection graph of closed nondegenerate
   real intervals (`IsClosedRealInterval`) or of open nondegenerate real intervals
   (`IsOpenRealInterval`) — if and only if `G` is isomorphic to the set intersection graph of a
   collection of order-convex subsets of some linearly ordered set `(Ω, ≤)`.
2. **Insufficiency of bare intersection graphs on `3` elements**: on `Fin 3`, both the nested chain
   `{{0}, {0, 1}, {0, 1, 2}}` and the pair cycle `{{0, 1}, {1, 2}, {0, 2}}` have complete
   `3`-vertex intersection graphs (hence both are real interval graphs), yet the former admits a
   convex linear order while the latter does not under any linear order on `Fin 3`.
3. **Singleton augmentation and D. W. Morris's proposition**: for a finite ground set `Ω` and
   `C : Set (Set Ω)`, let `singletonAugmented C = (C \ {∅}) ∪ {{a} | a ∈ Ω}`. Then `C` admits a
   convex linear order on `Ω` if and only if `setIntersectionGraph (singletonAugmented C)` is a
   real interval graph.

## Main declarations

- `setIntersectionGraph`, `setIntersectionGraph_def`, `setIntersectionGraph_adj`,
  `setIntersectionGraph_adj_of_ne`: set intersection graph of a collection `F : Set (Set α)`,
  specializing `SimpleGraph.setFamilyGraph`.
- `IsClosedRealInterval`, `isClosedRealInterval_def`, `isClosedRealInterval_iff`,
  `IsClosedRealInterval.ordConnected`, `isIntervalGraph_iff_exists_closedRealInterval`,
  `isIntervalGraph_setIntersectionGraph_of_ordConnected`,
  `exists_linearOrder_ordConnected_of_isIntervalGraph`,
  `isIntervalGraph_iff_exists_linearOrder_ordConnected`,
  `IsOpenRealInterval`, `isOpenRealInterval_def`, `isOpenRealInterval_iff`,
  `IsOpenRealInterval.ordConnected`, `isIntervalGraph_iff_exists_openRealInterval`,
  `exists_closedRealInterval_iff_exists_openRealInterval`,
  `exists_openRealInterval_iff_exists_linearOrder_ordConnected`: order-convex and closed/open real
  interval characterizations of finite interval graphs.
- `fin3NestedChainFamily`, `fin3PairCycleFamily`, `fin3NestedChainIsoTop`, `fin3PairCycleIsoTop`,
  `fin3NestedChainIsoPairCycle`, `isIntervalGraph_fin3NestedChainFamily`,
  `isIntervalGraph_fin3PairCycleFamily`, `admitsConvexLinearOrder_fin3NestedChainFamily`,
  `not_admitsConvexLinearOrder_fin3PairCycleFamily`: `3`-element counterexample showing why
  singletons must be adjoined to `C`.
- `singletonAugmented`, `singletonAugmented_def`, `mem_singletonAugmented_iff`,
  `nonempty_of_mem_singletonAugmented`, `empty_notMem_singletonAugmented`,
  `singleton_mem_singletonAugmented`, `mem_singletonAugmented_of_mem_of_nonempty`,
  `finite_singletonAugmented`,
  `exists_linearOrder_ordConnected_iff_isIntervalGraph_singletonAugmented`,
  `admitsConvexLinearOrder_iff_isIntervalGraph_singletonAugmented`: singleton augmentation and
  D. W. Morris's proposition.

## Source correspondence

- Source file: `main.tex` (`arXiv:2011.07399v1`), Section 7.
- Section 7, lines 1103–1121 (set intersection graphs, closed/open real interval equivalence, and
  order-convex characterization of finite interval graphs):
  `setIntersectionGraph`, `IsClosedRealInterval`, `isIntervalGraph_iff_exists_closedRealInterval`,
  `isIntervalGraph_setIntersectionGraph_of_ordConnected`,
  `exists_linearOrder_ordConnected_of_isIntervalGraph`,
  `isIntervalGraph_iff_exists_linearOrder_ordConnected`, `IsOpenRealInterval`,
  `IsOpenRealInterval.ordConnected`, `isIntervalGraph_iff_exists_openRealInterval`,
  `exists_closedRealInterval_iff_exists_openRealInterval`,
  `exists_openRealInterval_iff_exists_linearOrder_ordConnected`.
- Section 7, lines 1129–1134 (`3`-element nested chain vs. pair cycle):
  `fin3NestedChainFamily`, `fin3PairCycleFamily`, `fin3NestedChainIsoTop`, `fin3PairCycleIsoTop`,
  `fin3NestedChainIsoPairCycle`, `isIntervalGraph_fin3NestedChainFamily`,
  `isIntervalGraph_fin3PairCycleFamily`, `admitsConvexLinearOrder_fin3NestedChainFamily`,
  `not_admitsConvexLinearOrder_fin3PairCycleFamily`.
- Proposition 18, Eqs. (2)–(3) (lines 1147–1226):
  `singletonAugmented`, `nonempty_of_mem_singletonAugmented`, `empty_notMem_singletonAugmented`,
  `singleton_mem_singletonAugmented`, `mem_singletonAugmented_of_mem_of_nonempty`,
  `finite_singletonAugmented`,
  `exists_linearOrder_ordConnected_iff_isIntervalGraph_singletonAugmented`,
  `admitsConvexLinearOrder_iff_isIntervalGraph_singletonAugmented`.
-/

public section

namespace SimpleGraph
export PaperLib.Combinatorics.IntervalGraph (IsIntervalGraph setFamilyGraph setFamilyGraph_adj)
end SimpleGraph

namespace Papers.arxiv_2011_07399

open Set SimpleGraph PaperLib.Combinatorics PaperLib.Combinatorics.IntervalGraph

/-! ### Set intersection graphs and closed/open real intervals -/

section SetIntersectionGraph

/-- The intersection graph of a collection `F : Set (Set α)` of subsets of `α`, specializing
`SimpleGraph.setFamilyGraph` to the subtype coercion `Subtype.val : F → Set α`. -/
def setIntersectionGraph {α : Type*} (F : Set (Set α)) : SimpleGraph F :=
  SimpleGraph.setFamilyGraph (Subtype.val : F → Set α)

/-- Definitional expansion of `setIntersectionGraph`. -/
lemma setIntersectionGraph_def {α : Type*} (F : Set (Set α)) :
    setIntersectionGraph F = SimpleGraph.setFamilyGraph (Subtype.val : F → Set α) := by rfl

/-- Adjacency characterization of `setIntersectionGraph`. -/
@[simp, grind =]
theorem setIntersectionGraph_adj {α : Type*} {F : Set (Set α)} {A B : F} :
    (setIntersectionGraph F).Adj A B ↔ A ≠ B ∧ (A.1 ∩ B.1).Nonempty :=
  SimpleGraph.setFamilyGraph_adj

/-- Distinct members `A ≠ B` of `F` are adjacent in `setIntersectionGraph F` if and only if
`A.1 ∩ B.1` is nonempty. -/
theorem setIntersectionGraph_adj_of_ne {α : Type*} {F : Set (Set α)} {A B : F} (hne : A ≠ B) :
    (setIntersectionGraph F).Adj A B ↔ (A.1 ∩ B.1).Nonempty := by
  rw [setIntersectionGraph_adj, and_iff_right hne]

/-- An injective indexed family `f : ι → Set α` induces a canonical isomorphism between
`SimpleGraph.setFamilyGraph f` and `setIntersectionGraph (Set.range f)`. -/
private noncomputable def setFamilyGraphIsoSet {ι α : Type*} {f : ι → Set α}
    (hf : Function.Injective f) :
    SimpleGraph.setFamilyGraph f ≃g setIntersectionGraph (Set.range f) where
  toEquiv := Equiv.ofInjective f hf
  map_rel_iff' := by
    intro i j
    exact and_congr_left' (Equiv.ofInjective f hf).injective.ne_iff

end SetIntersectionGraph

/-! ### Order-convex intersection characterization of finite interval graphs -/

section OrdConnectedCharacterization

/-- Pullback of a `LinearOrder` along an injective map. -/
@[instance_reducible]
private noncomputable def pullbackLinearOrder {α β : Type*} [LinearOrder β] (f : α → β)
    (hf : Function.Injective f) : LinearOrder α where
  le a b := f a ≤ f b
  le_refl a := le_refl (f a)
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := hf (le_antisymm h₁ h₂)
  le_total a b := le_total (f a) (f b)
  toDecidableLE := Classical.decRel _

private noncomputable def finSetMin {n : ℕ} (A : Set (Fin n)) (hne : A.Nonempty) : Fin n := by
  classical
  exact (Finset.univ.filter (· ∈ A)).min'
    (let ⟨x, hx⟩ := hne; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)

private noncomputable def finSetMax {n : ℕ} (A : Set (Fin n)) (hne : A.Nonempty) : Fin n := by
  classical
  exact (Finset.univ.filter (· ∈ A)).max'
    (let ⟨x, hx⟩ := hne; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)

private lemma finSetMin_le_finSetMax {n : ℕ} {A : Set (Fin n)} (hne : A.Nonempty) :
    finSetMin A hne ≤ finSetMax A hne := by
  classical
  dsimp only [finSetMin, finSetMax]
  exact Finset.min'_le _ _ (Finset.max'_mem _ _)

private lemma eq_Icc_finSetMin_finSetMax {n : ℕ} {A : Set (Fin n)}
    (hne : A.Nonempty) (hA : A.OrdConnected) :
    A = Set.Icc (finSetMin A hne) (finSetMax A hne) := by
  classical
  dsimp only [finSetMin, finSetMax]
  set F : Finset (Fin n) := Finset.univ.filter (· ∈ A)
  have hF : F.Nonempty := let ⟨x, hx⟩ := hne; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hloA : F.min' hF ∈ A := (Finset.mem_filter.mp (F.min'_mem hF)).2
  have hhiA : F.max' hF ∈ A := (Finset.mem_filter.mp (F.max'_mem hF)).2
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ hA.out hloA hhiA hx)
  have hxF : x ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  exact ⟨F.min'_le x hxF, F.le_max' x hxF⟩

private noncomputable def finSetLeft {n : ℕ} (A : Set (Fin n)) : ℝ := by
  classical
  exact if h : A.Nonempty then 2 * (finSetMin A h : ℝ) else -2

private noncomputable def finSetRight {n : ℕ} (A : Set (Fin n)) : ℝ := by
  classical
  exact if h : A.Nonempty then 2 * (finSetMax A h : ℝ) + 1 else -1

private lemma finSetLeft_lt_finSetRight {n : ℕ} (A : Set (Fin n)) :
    finSetLeft A < finSetRight A := by
  classical
  by_cases h : A.Nonempty
  · simp only [finSetLeft, finSetRight, h, ↓reduceDIte]
    have hcast : ((finSetMin A h : ℕ) : ℝ) ≤ ((finSetMax A h : ℕ) : ℝ) := by
      exact_mod_cast Fin.le_def.mp (finSetMin_le_finSetMax h)
    linarith
  · simp only [finSetLeft, finSetRight, h, ↓reduceDIte]
    norm_num

private lemma finSetLeft_ne_finSetRight {n : ℕ} (A B : Set (Fin n)) :
    finSetLeft A ≠ finSetRight B := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℤ, finSetLeft A = 2 * (k : ℝ) := by
    by_cases h : A.Nonempty
    · exact ⟨(finSetMin A h : ℕ), by simp [finSetLeft, h]⟩
    · exact ⟨-1, by simp [finSetLeft, h]⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, finSetRight B = 2 * (m : ℝ) + 1 := by
    by_cases h : B.Nonempty
    · exact ⟨(finSetMax B h : ℕ), by simp [finSetRight, h]⟩
    · exact ⟨-1, by simp [finSetRight, h]; norm_num⟩
  rw [hk, hm]
  intro heq
  have hint : (2 * k : ℤ) = 2 * m + 1 := by exact_mod_cast heq
  omega

private lemma eq_of_finSetEndpoints_eq {n : ℕ} {A B : Set (Fin n)}
    (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hL : finSetLeft A = finSetLeft B) (hR : finSetRight A = finSetRight B) : A = B := by
  classical
  by_cases hAne : A.Nonempty <;> by_cases hBne : B.Nonempty
  · simp only [finSetLeft, finSetRight, hAne, hBne, ↓reduceDIte] at hL hR
    have hlo_eq : finSetMin A hAne = finSetMin B hBne := by
      apply Fin.ext
      have hcast : ((finSetMin A hAne : ℕ) : ℝ) = ((finSetMin B hBne : ℕ) : ℝ) := by linarith
      exact_mod_cast hcast
    have hhi_eq : finSetMax A hAne = finSetMax B hBne := by
      apply Fin.ext
      have hcast : ((finSetMax A hAne : ℕ) : ℝ) = ((finSetMax B hBne : ℕ) : ℝ) := by linarith
      exact_mod_cast hcast
    rw [eq_Icc_finSetMin_finSetMax hAne hA, eq_Icc_finSetMin_finSetMax hBne hB, hlo_eq, hhi_eq]
  · simp only [finSetLeft, hAne, hBne, ↓reduceDIte] at hL
    have hpos : (0 : ℝ) ≤ (finSetMin A hAne : ℝ) := Nat.cast_nonneg _
    linarith
  · simp only [finSetLeft, hAne, hBne, ↓reduceDIte] at hL
    have hpos : (0 : ℝ) ≤ (finSetMin B hBne : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Set.not_nonempty_iff_eq_empty.mp hBne]

private lemma finSet_inter_nonempty_iff_endpoints {n : ℕ} {A B : Set (Fin n)}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hne : A ≠ B) :
    (A ∩ B).Nonempty ↔ finSetLeft A ≤ finSetRight B ∧ finSetLeft B ≤ finSetRight A := by
  classical
  by_cases hAne : A.Nonempty <;> by_cases hBne : B.Nonempty
  · simp only [finSetLeft, finSetRight, hAne, hBne, ↓reduceDIte]
    set loA := finSetMin A hAne
    set hiA := finSetMax A hAne
    set loB := finSetMin B hBne
    set hiB := finSetMax B hBne
    have hcast₁ : (2 * (loA : ℝ) ≤ 2 * (hiB : ℝ) + 1) ↔ 2 * loA.val ≤ 2 * hiB.val + 1 := by
      exact_mod_cast Iff.rfl
    have hcast₂ : (2 * (loB : ℝ) ≤ 2 * (hiA : ℝ) + 1) ↔ 2 * loB.val ≤ 2 * hiA.val + 1 := by
      exact_mod_cast Iff.rfl
    rw [hcast₁, hcast₂, eq_Icc_finSetMin_finSetMax hAne hA, eq_Icc_finSetMin_finSetMax hBne hB,
      Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff,
      Fin.le_def, Fin.le_def, Fin.le_def, Fin.le_def]
    have hA_val : loA.val ≤ hiA.val := Fin.le_def.mp (finSetMin_le_finSetMax hAne)
    have hB_val : loB.val ≤ hiB.val := Fin.le_def.mp (finSetMin_le_finSetMax hBne)
    omega
  · simp only [finSetLeft, finSetRight, hAne, ↓reduceDIte,
      Set.not_nonempty_iff_eq_empty.mp hBne, Set.inter_empty, Set.not_nonempty_empty, false_iff,
      not_and]
    intro hle
    have hpos : (0 : ℝ) ≤ (finSetMin A hAne : ℝ) := Nat.cast_nonneg _
    linarith
  · simp only [finSetLeft, finSetRight, hBne, ↓reduceDIte,
      Set.not_nonempty_iff_eq_empty.mp hAne, Set.empty_inter, Set.not_nonempty_empty, false_iff,
      not_and]
    intro _ hle
    have hpos : (0 : ℝ) ≤ (finSetMin B hBne : ℝ) := Nat.cast_nonneg _
    linarith
  · exact (hne ((Set.not_nonempty_iff_eq_empty.mp hAne).trans
      (Set.not_nonempty_iff_eq_empty.mp hBne).symm)).elim

/-- On any finite linearly ordered type `Ω`, the set intersection graph of any collection
`S : Set (Set Ω)` of order-convex subsets is a real interval graph. -/
theorem isIntervalGraph_setIntersectionGraph_of_ordConnected {Ω : Type*} [Finite Ω]
    [LinearOrder Ω] {S : Set (Set Ω)} (hS : ∀ A ∈ S, A.OrdConnected) :
    (setIntersectionGraph S).IsIntervalGraph := by
  cases nonempty_fintype Ω
  let iso : Fin (Fintype.card Ω) ≃o Ω := Fintype.orderIsoFinOfCardEq Ω rfl
  let toFinSet (A : Set Ω) : Set (Fin (Fintype.card Ω)) := iso ⁻¹' A
  have htoFin_inj : Function.Injective toFinSet := fun A B hAB ↦ by
    ext x
    have hmem := Set.ext_iff.mp hAB (iso.symm x)
    simpa [toFinSet] using hmem
  have htoFin_ord {A : Set Ω} (hA : A.OrdConnected) : (toFinSet A).OrdConnected :=
    ⟨fun _ hi _ hj _ hk ↦ hA.out hi hj ⟨iso.monotone hk.1, iso.monotone hk.2⟩⟩
  refine (isClosedIntervalRepr_iff.mpr
    ⟨fun A ↦ (finSetLeft_lt_finSetRight (toFinSet A.1)).le, fun A B hne ↦ ?_⟩).isIntervalGraph
  rw [setIntersectionGraph_adj_of_ne hne, Set.Icc_inter_Icc, Set.nonempty_Icc,
    max_le_iff, le_min_iff, le_min_iff,
    and_iff_right (finSetLeft_lt_finSetRight (toFinSet A.1)).le,
    and_iff_left (finSetLeft_lt_finSetRight (toFinSet B.1)).le,
    ← finSet_inter_nonempty_iff_endpoints (htoFin_ord (hS A.1 A.2))
      (htoFin_ord (hS B.1 B.2)) (htoFin_inj.ne (Subtype.coe_ne_coe.mpr hne))]
  exact ⟨fun ⟨x, hxA, hxB⟩ ↦ ⟨iso.symm x, by simp [toFinSet, hxA, hxB]⟩,
    fun ⟨i, hiA, hiB⟩ ↦ ⟨iso i, hiA, hiB⟩⟩

/-- A subset `I : Set ℝ` is a closed nondegenerate real interval if `I = Set.Icc s t` for some real
numbers `s < t`. -/
def IsClosedRealInterval (I : Set ℝ) : Prop :=
  ∃ s t : ℝ, s < t ∧ I = Set.Icc s t

lemma isClosedRealInterval_def (I : Set ℝ) :
    IsClosedRealInterval I = ∃ s t : ℝ, s < t ∧ I = Set.Icc s t := by rfl

@[simp, grind =]
theorem isClosedRealInterval_iff {I : Set ℝ} :
    IsClosedRealInterval I ↔ ∃ s t : ℝ, s < t ∧ I = Set.Icc s t := by rfl

/-- Every closed nondegenerate real interval is order-convex in `ℝ`. -/
theorem IsClosedRealInterval.ordConnected {I : Set ℝ} (hI : IsClosedRealInterval I) :
    I.OrdConnected := by
  obtain ⟨_, _, -, rfl⟩ := hI
  exact Set.ordConnected_Icc

/-- Left-endpoint perturbation: on a finite vertex type `V`, any closed interval endpoints
`l r : V → ℝ` (`l v ≤ r v`) can be perturbed to `l' v = l v - ε v` so that `l' v < r v`,
`v ↦ Set.Icc (l' v) (r v)` is injective, and `l' u ≤ r v ↔ l u ≤ r v` for all `u, v`. -/
private lemma exists_injective_Icc_perturbation {V : Type*} [Finite V] {l r : V → ℝ}
    (hlr : ∀ v, l v ≤ r v) :
    ∃ l' : V → ℝ, Function.Injective (fun v ↦ Set.Icc (l' v) (r v)) ∧
      (∀ v, l' v < r v) ∧ ∀ u v, l' u ≤ r v ↔ l u ≤ r v := by
  cases nonempty_fintype V
  classical
  let g₁ : Finset ℝ :=
    (Finset.univ.filter (fun p : V × V ↦ r p.2 < l p.1)).image (fun p ↦ l p.1 - r p.2)
  let g₂ : Finset ℝ :=
    (Finset.univ.filter (fun p : V × V ↦ l p.1 < l p.2)).image (fun p ↦ l p.2 - l p.1)
  let gaps : Finset ℝ := insert 1 (g₁ ∪ g₂)
  let δ : ℝ := gaps.inf' (Finset.insert_nonempty 1 _) (fun x ↦ x)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    simp only [gaps, g₁, g₂, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨⟨u, v⟩, hlt, rfl⟩ | ⟨⟨u, v⟩, hlt, rfl⟩ <;> linarith
  have hδ_le_lr {u v : V} (hlt : r v < l u) : δ ≤ l u - r v :=
    Finset.inf'_le (fun x ↦ x) (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)))
  have hδ_le_ll {u v : V} (hlt : l u < l v) : δ ≤ l v - l u :=
    Finset.inf'_le (fun x ↦ x) (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)))
  let eqv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let denom : ℝ := (Fintype.card V : ℝ) + 2
  have hdenom_pos : 0 < denom := by
    have : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    linarith
  let ε (v : V) : ℝ := δ * (((eqv v : ℕ) + 1 : ℝ) / denom)
  have hε_pos (v : V) : 0 < ε v := by
    have h0 : (0 : ℝ) ≤ ((eqv v : ℕ) : ℝ) := Nat.cast_nonneg _
    exact mul_pos hδ_pos (div_pos (by linarith) hdenom_pos)
  have hε_lt_δ (v : V) : ε v < δ := by
    have hlt_denom : ((eqv v : ℕ) + 1 : ℝ) < denom := by
      simp only [denom]
      have hnat : (eqv v : ℕ) + 1 < Fintype.card V + 2 := by have := (eqv v).isLt; omega
      exact_mod_cast hnat
    have hdiv : (((eqv v : ℕ) + 1 : ℝ) / denom) < 1 := (div_lt_one hdenom_pos).mpr hlt_denom
    linarith [mul_lt_mul_of_pos_left hdiv hδ_pos]
  have hε_inj : Function.Injective ε := fun u v huv ↦ by
    have hnum := (div_left_inj₀ hdenom_pos.ne').mp (mul_left_cancel₀ hδ_pos.ne' huv)
    have hcast : ((eqv u : ℕ) : ℝ) = ((eqv v : ℕ) : ℝ) := by linarith
    exact eqv.injective (Fin.ext (by exact_mod_cast hcast))
  let l' (v : V) : ℝ := l v - ε v
  have hl'_lt (v : V) : l' v < r v := by linarith [hε_pos v, hlr v]
  have hl'_inj : Function.Injective l' := fun u v huv ↦ by
    rcases lt_trichotomy (l u) (l v) with hlt | heq | hgt
    · linarith [hδ_le_ll hlt, hε_pos u, hε_lt_δ v]
    · exact hε_inj (by linarith)
    · linarith [hδ_le_ll hgt, hε_pos v, hε_lt_δ u]
  refine ⟨l', fun u v huv ↦ ?_, hl'_lt, fun u v ↦ ⟨fun hle ↦ ?_, fun hle ↦ by linarith [hε_pos u]⟩⟩
  · exact hl'_inj ((Set.Icc_eq_Icc_iff (hl'_lt u).le).mp huv).1
  · by_contra! hgt
    linarith [hδ_le_lr hgt, hε_lt_δ u]

/-- On a finite vertex type `V`, a simple graph `G` is a real interval graph (`G.IsIntervalGraph`)
if and only if `G` is isomorphic to the set intersection graph of a collection of closed
nondegenerate real intervals (`IsClosedRealInterval`). -/
theorem isIntervalGraph_iff_exists_closedRealInterval {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsIntervalGraph ↔
      ∃ S : Set (Set ℝ), (∀ I ∈ S, IsClosedRealInterval I) ∧
        Nonempty (G ≃g setIntersectionGraph S) := by
  refine ⟨fun hG ↦ ?_, fun ⟨S, hS, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨l, r, hlr⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
    obtain ⟨l', hinj, hl'r, hiff⟩ := exists_injective_Icc_perturbation hlr.le
    let f : V → Set ℝ := fun v ↦ Set.Icc (l' v) (r v)
    have hGf : G = setFamilyGraph f := by
      ext u v
      by_cases hne : u = v
      · subst hne; simp
      · rw [hlr.adj_iff_le hne, setFamilyGraph_adj, and_iff_right hne,
          Set.Icc_inter_Icc, Set.nonempty_Icc, max_le_iff, le_min_iff, le_min_iff,
          and_iff_right (hl'r u).le, and_iff_left (hl'r v).le, hiff u v, hiff v u]
    refine ⟨Set.range f, ?_, ⟨hGf ▸ setFamilyGraphIsoSet hinj⟩⟩
    rintro _ ⟨v, rfl⟩
    exact ⟨l' v, r v, hl'r v, rfl⟩
  · refine (IntervalGraph.Iso.isIntervalGraph_iff e).mpr ?_
    refine (isIntervalRepr_iff.mpr ⟨fun I ↦ ?_, fun I J hne ↦ setIntersectionGraph_adj_of_ne hne⟩
      ).isIntervalGraph
    obtain ⟨s, t, hst, heq⟩ := hS I.1 I.2
    exact ⟨heq ▸ Set.nonempty_Icc.mpr hst.le, heq ▸ Set.ordConnected_Icc⟩

/-- Every finite real interval graph is isomorphic to the set intersection graph of a collection
of order-convex subsets of a linearly ordered type in any universe `w` (lifted from `ℝ`). -/
theorem exists_linearOrder_ordConnected_of_isIntervalGraph.{w} {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsIntervalGraph) :
    ∃ (Ω : Type w) (l : LinearOrder Ω) (S : Set (Set Ω)),
      (∀ A ∈ S, @Set.OrdConnected Ω l.toPreorder A) ∧
        Nonempty (G ≃g setIntersectionGraph S) := by
  obtain ⟨S, hS, ⟨e⟩⟩ := isIntervalGraph_iff_exists_closedRealInterval.mp hG
  let l : LinearOrder (ULift.{w} ℝ) := pullbackLinearOrder ULift.down ULift.down_injective
  let f : S → Set (ULift.{w} ℝ) := fun I ↦ ULift.down ⁻¹' I.1
  have hf_inj : Function.Injective f := fun I J hIJ ↦ by
    apply Subtype.ext
    ext r
    exact Set.ext_iff.mp hIJ (ULift.up r)
  have hfg : setIntersectionGraph S = setFamilyGraph f := by
    ext I J
    by_cases hne : I = J
    · subst hne
      simp
    · rw [setIntersectionGraph_adj_of_ne hne, setFamilyGraph_adj, and_iff_right hne]
      exact ⟨fun ⟨r, hrI, hrJ⟩ ↦ ⟨ULift.up r, hrI, hrJ⟩,
        fun ⟨x, hxI, hxJ⟩ ↦ ⟨x.down, hxI, hxJ⟩⟩
  refine ⟨ULift.{w} ℝ, l, Set.range f, ?_,
    ⟨e.trans (hfg ▸ setFamilyGraphIsoSet hf_inj)⟩⟩
  rintro _ ⟨I, rfl⟩
  exact (@ordConnected_iff_forall_mem_of_le (ULift.{w} ℝ) l (f I)).mpr
    fun x y z hxy hyz hx hz ↦ (hS I.1 I.2).ordConnected.out hx hz ⟨hxy, hyz⟩

/-- Finite-domain reduction: if a finite simple graph `G` is isomorphic to `setIntersectionGraph S`
for a collection `S` of order-convex subsets of an arbitrary linearly ordered type `(Ω, l)`, then
`G` is isomorphic to `setIntersectionGraph S₀` for a collection `S₀` of order-convex subsets of
`Fin n` for some `n : ℕ`. -/
private lemma exists_fin_ordConnected_iso {V : Type*} [Finite V] {G : SimpleGraph V}
    {Ω : Type*} (l : LinearOrder Ω) {S : Set (Set Ω)}
    (hS : ∀ A ∈ S, @Set.OrdConnected Ω l.toPreorder A)
    (e : G ≃g setIntersectionGraph S) :
    ∃ (n : ℕ) (S₀ : Set (Set (Fin n))),
      (∀ B ∈ S₀, B.OrdConnected) ∧ Nonempty (G ≃g setIntersectionGraph S₀) := by
  classical
  have hfinS : Finite S := Finite.of_equiv V e.toEquiv
  let U₁ := {p : S × S // (p.1.1 ∩ p.2.1).Nonempty}
  let U₂ := {p : S × S // (p.1.1 \ p.2.1).Nonempty}
  let Ω₀ : Set Ω :=
    Set.range (fun p : U₁ ↦ p.2.some) ∪ Set.range (fun p : U₂ ↦ p.2.some)
  have hΩ₀_fin : Ω₀.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hfinΩ₀ : Finite Ω₀ := hΩ₀_fin
  cases nonempty_fintype Ω₀
  let l₀ : LinearOrder Ω₀ := @pullbackLinearOrder Ω₀ Ω l Subtype.val Subtype.val_injective
  let iso : Fin (Fintype.card Ω₀) ≃o Ω₀ := @Fintype.orderIsoFinOfCardEq Ω₀ l₀ _ _ rfl
  let f : S → Set (Fin (Fintype.card Ω₀)) := fun A ↦ iso ⁻¹' (Subtype.val ⁻¹' A.1)
  have hf_ord (A : S) : (f A).OrdConnected := by
    refine ⟨fun i hi j hj k hk ↦ ?_⟩
    have hik : @LE.le Ω₀ l₀.toLE (iso i) (iso k) := iso.monotone hk.1
    have hkj : @LE.le Ω₀ l₀.toLE (iso k) (iso j) := iso.monotone hk.2
    exact (@ordConnected_iff_forall_mem_of_le Ω l A.1).mp (hS A.1 A.2) hik hkj hi hj
  have hf_inj : Function.Injective f := by
    intro A B hAB
    by_contra hne
    have hne_set : A.1 ≠ B.1 := Subtype.coe_ne_coe.mpr hne
    have hdiff : (A.1 \ B.1).Nonempty ∨ (B.1 \ A.1).Nonempty := by
      by_contra! hsub
      simp only [Set.sdiff_eq_empty] at hsub
      exact hne_set (Set.Subset.antisymm hsub.1 hsub.2)
    rcases hdiff with hABd | hBAd
    · let p : U₂ := ⟨(A, B), hABd⟩
      have hxΩ₀ : p.2.some ∈ Ω₀ := .inr ⟨p, rfl⟩
      have hxAB : p.2.some ∈ A.1 \ B.1 := p.2.some_mem
      have hmem := Set.ext_iff.mp hAB (iso.symm ⟨p.2.some, hxΩ₀⟩)
      simp only [f, mem_preimage, OrderIso.apply_symm_apply] at hmem
      exact hxAB.2 (hmem.mp hxAB.1)
    · let p : U₂ := ⟨(B, A), hBAd⟩
      have hxΩ₀ : p.2.some ∈ Ω₀ := .inr ⟨p, rfl⟩
      have hxBA : p.2.some ∈ B.1 \ A.1 := p.2.some_mem
      have hmem := Set.ext_iff.mp hAB (iso.symm ⟨p.2.some, hxΩ₀⟩)
      simp only [f, mem_preimage, OrderIso.apply_symm_apply] at hmem
      exact hxBA.2 (hmem.mpr hxBA.1)
  have hfg : setIntersectionGraph S = setFamilyGraph f := by
    ext A B
    by_cases hne : A = B
    · subst hne
      simp
    · rw [setIntersectionGraph_adj_of_ne hne, setFamilyGraph_adj, and_iff_right hne]
      refine ⟨fun hinter ↦ ?_, fun ⟨i, hiA, hiB⟩ ↦ ⟨(iso i).1, hiA, hiB⟩⟩
      let p : U₁ := ⟨(A, B), hinter⟩
      have hxΩ₀ : p.2.some ∈ Ω₀ := .inl ⟨p, rfl⟩
      refine ⟨iso.symm ⟨p.2.some, hxΩ₀⟩, ?_, ?_⟩
      · simp only [f, mem_preimage, OrderIso.apply_symm_apply]
        exact p.2.some_mem.1
      · simp only [f, mem_preimage, OrderIso.apply_symm_apply]
        exact p.2.some_mem.2
  refine ⟨Fintype.card Ω₀, Set.range f, ?_,
    ⟨e.trans (hfg ▸ setFamilyGraphIsoSet hf_inj)⟩⟩
  rintro _ ⟨A, rfl⟩
  exact hf_ord A

/-- **Order-convex intersection characterization of finite interval graphs**: a finite simple graph
`G` is a real interval graph if and only if there exist a linearly ordered set `(Ω, ≤)` and a
collection `S : Set (Set Ω)` of order-convex subsets of `Ω` such that `G` is isomorphic to
`setIntersectionGraph S`. -/
theorem isIntervalGraph_iff_exists_linearOrder_ordConnected.{w} {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsIntervalGraph ↔
      ∃ (Ω : Type w) (l : LinearOrder Ω) (S : Set (Set Ω)),
        (∀ A ∈ S, @Set.OrdConnected Ω l.toPreorder A) ∧
          Nonempty (G ≃g setIntersectionGraph S) := by
  refine ⟨exists_linearOrder_ordConnected_of_isIntervalGraph.{w}, ?_⟩
  rintro ⟨Ω, l, S, hS, ⟨e⟩⟩
  obtain ⟨n, S₀, hS₀, ⟨e₀⟩⟩ := exists_fin_ordConnected_iso l hS e
  exact (IntervalGraph.Iso.isIntervalGraph_iff e₀).mpr
    (isIntervalGraph_setIntersectionGraph_of_ordConnected hS₀)

/-- A subset `I : Set ℝ` is an open nondegenerate real interval if `I = Set.Ioo s t` for some real
numbers `s < t`. -/
def IsOpenRealInterval (I : Set ℝ) : Prop :=
  ∃ s t : ℝ, s < t ∧ I = Set.Ioo s t

lemma isOpenRealInterval_def (I : Set ℝ) :
    IsOpenRealInterval I = ∃ s t : ℝ, s < t ∧ I = Set.Ioo s t := by rfl

@[simp, grind =]
theorem isOpenRealInterval_iff {I : Set ℝ} :
    IsOpenRealInterval I ↔ ∃ s t : ℝ, s < t ∧ I = Set.Ioo s t := by rfl

/-- Every open nondegenerate real interval is order-convex in `ℝ`. -/
theorem IsOpenRealInterval.ordConnected {I : Set ℝ} (hI : IsOpenRealInterval I) :
    I.OrdConnected := by
  obtain ⟨_, _, -, rfl⟩ := hI
  exact Set.ordConnected_Ioo

private lemma ioo_eq_ioo_iff_of_lt {s₁ t₁ s₂ t₂ : ℝ} (h₁ : s₁ < t₁) (h₂ : s₂ < t₂) :
    Set.Ioo s₁ t₁ = Set.Ioo s₂ t₂ ↔ s₁ = s₂ ∧ t₁ = t₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hs, ht⟩ ↦ hs ▸ ht ▸ rfl⟩
  have hle_s : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₁ < b₁ → Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂ → a₂ ≤ a₁ := by
    intro a₁ b₁ a₂ b₂ hab hsub
    by_contra! hlt
    have h1 : a₁ < (a₁ + min b₁ a₂) / 2 := by linarith [lt_min hab hlt]
    have h2 : (a₁ + min b₁ a₂) / 2 < b₁ := by linarith [min_le_left b₁ a₂]
    have h3 : (a₁ + min b₁ a₂) / 2 < a₂ := by linarith [min_le_right b₁ a₂]
    exact lt_irrefl a₂ ((hsub ⟨h1, h2⟩).1.trans h3)
  have hle_t : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₁ < b₁ → Set.Ioo a₁ b₁ ⊆ Set.Ioo a₂ b₂ → b₁ ≤ b₂ := by
    intro a₁ b₁ a₂ b₂ hab hsub
    by_contra! hlt
    have h1 : a₁ < (max a₁ b₂ + b₁) / 2 := by linarith [le_max_left a₁ b₂]
    have h2 : b₂ < (max a₁ b₂ + b₁) / 2 := by linarith [le_max_right a₁ b₂]
    have h3 : (max a₁ b₂ + b₁) / 2 < b₁ := by linarith [max_lt hab hlt]
    exact lt_irrefl b₂ (h2.trans (hsub ⟨h1, h3⟩).2)
  exact ⟨le_antisymm (hle_s h₂ heq.symm.subset) (hle_s h₁ heq.subset),
    le_antisymm (hle_t h₁ heq.subset) (hle_t h₂ heq.symm.subset)⟩

/-- On a finite vertex type `V`, a simple graph `G` is a real interval graph (`G.IsIntervalGraph`)
if and only if `G` is isomorphic to the set intersection graph of a collection of open
nondegenerate real intervals (`IsOpenRealInterval`). -/
theorem isIntervalGraph_iff_exists_openRealInterval {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    G.IsIntervalGraph ↔
      ∃ S : Set (Set ℝ), (∀ I ∈ S, IsOpenRealInterval I) ∧
        Nonempty (G ≃g setIntersectionGraph S) := by
  refine ⟨fun hG ↦ ?_, fun ⟨S, hS, ⟨e⟩⟩ ↦ ?_⟩
  · obtain ⟨Ω, l, S, hS, ⟨e⟩⟩ := exists_linearOrder_ordConnected_of_isIntervalGraph.{0} hG
    obtain ⟨n, S₀, hS₀, ⟨e₀⟩⟩ := exists_fin_ordConnected_iso l hS e
    let g : S₀ → Set ℝ := fun A ↦ Set.Ioo (finSetLeft A.1) (finSetRight A.1)
    have hg_inj : Function.Injective g := fun A B heq ↦ by
      obtain ⟨hL, hR⟩ := (ioo_eq_ioo_iff_of_lt (finSetLeft_lt_finSetRight A.1)
        (finSetLeft_lt_finSetRight B.1)).mp heq
      exact Subtype.ext (eq_of_finSetEndpoints_eq (hS₀ A.1 A.2) (hS₀ B.1 B.2) hL hR)
    have hfg : setIntersectionGraph S₀ = setFamilyGraph g := by
      ext A B
      by_cases hne : A = B
      · subst hne
        simp
      · rw [setIntersectionGraph_adj_of_ne hne, setFamilyGraph_adj, and_iff_right hne,
          finSet_inter_nonempty_iff_endpoints (hS₀ A.1 A.2) (hS₀ B.1 B.2)
            (Subtype.coe_ne_coe.mpr hne)]
        dsimp only [g]
        rw [Set.Ioo_inter_Ioo, Set.nonempty_Ioo, max_lt_iff, lt_min_iff, lt_min_iff,
          and_iff_right (finSetLeft_lt_finSetRight A.1),
          and_iff_left (finSetLeft_lt_finSetRight B.1),
          lt_iff_le_and_ne, lt_iff_le_and_ne,
          and_iff_left (finSetLeft_ne_finSetRight A.1 B.1),
          and_iff_left (finSetLeft_ne_finSetRight B.1 A.1)]
    refine ⟨Set.range g, ?_, ⟨e₀.trans (hfg ▸ setFamilyGraphIsoSet hg_inj)⟩⟩
    rintro _ ⟨A, rfl⟩
    exact ⟨finSetLeft A.1, finSetRight A.1, finSetLeft_lt_finSetRight A.1, rfl⟩
  · exact isIntervalGraph_iff_exists_linearOrder_ordConnected.{0}.mpr
      ⟨ℝ, inferInstance, S, fun I hI ↦ (hS I hI).ordConnected, ⟨e⟩⟩

/-- On a finite vertex type `V`, `G` is isomorphic to the set intersection graph of closed
nondegenerate real intervals if and only if it is isomorphic to the set intersection graph of open
nondegenerate real intervals. -/
theorem exists_closedRealInterval_iff_exists_openRealInterval {V : Type*} [Finite V]
    {G : SimpleGraph V} :
    (∃ S : Set (Set ℝ), (∀ I ∈ S, IsClosedRealInterval I) ∧
      Nonempty (G ≃g setIntersectionGraph S)) ↔
      ∃ S : Set (Set ℝ), (∀ I ∈ S, IsOpenRealInterval I) ∧
        Nonempty (G ≃g setIntersectionGraph S) := by
  rw [← isIntervalGraph_iff_exists_closedRealInterval, isIntervalGraph_iff_exists_openRealInterval]

/-- On a finite vertex type `V`, `G` is isomorphic to the set intersection graph of a collection of
open nondegenerate real intervals if and only if `G` is isomorphic to the set intersection graph of
a collection of order-convex subsets of some linearly ordered set `(Ω, ≤)`. -/
theorem exists_openRealInterval_iff_exists_linearOrder_ordConnected.{w} {V : Type*}
    [Finite V] {G : SimpleGraph V} :
    (∃ S : Set (Set ℝ), (∀ I ∈ S, IsOpenRealInterval I) ∧
      Nonempty (G ≃g setIntersectionGraph S)) ↔
      ∃ (Ω : Type w) (l : LinearOrder Ω) (S : Set (Set Ω)),
        (∀ A ∈ S, @Set.OrdConnected Ω l.toPreorder A) ∧
          Nonempty (G ≃g setIntersectionGraph S) := by
  rw [← isIntervalGraph_iff_exists_openRealInterval,
    isIntervalGraph_iff_exists_linearOrder_ordConnected.{w}]

end OrdConnectedCharacterization

/-! ### Motivating `3`-element non-sufficiency example without singletons -/

section Fin3Example

/-- The nested chain `{{0}, {0, 1}, {0, 1, 2}}` of subsets of `Fin 3`. -/
def fin3NestedChainFamily : Set (Set (Fin 3)) :=
  {{0}, {0, 1}, {0, 1, 2}}

lemma fin3NestedChainFamily_def :
    fin3NestedChainFamily = ({{0}, {0, 1}, {0, 1, 2}} : Set (Set (Fin 3))) := by rfl

@[simp, grind =]
theorem mem_fin3NestedChainFamily_iff {A : Set (Fin 3)} :
    A ∈ fin3NestedChainFamily ↔ A = {0} ∨ A = {0, 1} ∨ A = {0, 1, 2} := by
  simp [fin3NestedChainFamily]

/-- The pair cycle `{{0, 1}, {1, 2}, {0, 2}}` of `2`-element subsets of `Fin 3`. -/
def fin3PairCycleFamily : Set (Set (Fin 3)) :=
  {{0, 1}, {1, 2}, {0, 2}}

lemma fin3PairCycleFamily_def :
    fin3PairCycleFamily = ({{0, 1}, {1, 2}, {0, 2}} : Set (Set (Fin 3))) := by rfl

@[simp, grind =]
theorem mem_fin3PairCycleFamily_iff {A : Set (Fin 3)} :
    A ∈ fin3PairCycleFamily ↔ A = {0, 1} ∨ A = {1, 2} ∨ A = {0, 2} := by
  simp [fin3PairCycleFamily]

/-- The intersection graph of `fin3NestedChainFamily` is isomorphic to the complete graph `⊤` on
`Fin 3`. -/
noncomputable def fin3NestedChainIsoTop :
    setIntersectionGraph fin3NestedChainFamily ≃g (⊤ : SimpleGraph (Fin 3)) :=
  let toChain : Fin 3 → fin3NestedChainFamily
    | 0 => ⟨{0}, by simp⟩
    | 1 => ⟨{0, 1}, by simp⟩
    | 2 => ⟨{0, 1, 2}, by simp⟩
  have hbij : Function.Bijective toChain := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
    · have hset := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; have h1 := Set.ext_iff.mp hset 1; simp [toChain] at h1
      · exfalso; have h2 := Set.ext_iff.mp hset 2; simp [toChain] at h2
      · exfalso; have h1 := Set.ext_iff.mp hset 1; simp [toChain] at h1
      · rfl
      · exfalso; have h2 := Set.ext_iff.mp hset 2; simp [toChain] at h2
      · exfalso; have h2 := Set.ext_iff.mp hset 2; simp [toChain] at h2
      · exfalso; have h2 := Set.ext_iff.mp hset 2; simp [toChain] at h2
      · rfl
    · rcases mem_fin3NestedChainFamily_iff.mp hA with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  { toEquiv := (Equiv.ofBijective toChain hbij).symm
    map_rel_iff' := by
      rintro ⟨A, hA⟩ ⟨B, hB⟩
      simp only [top_adj, setIntersectionGraph_adj, ne_eq, Equiv.symm_apply_eq]
      refine ⟨fun hne ↦ ⟨by simpa using hne, 0, ?_, ?_⟩,
        fun ⟨hne, _⟩ heq ↦ hne (by simpa using heq)⟩
      · rcases mem_fin3NestedChainFamily_iff.mp hA with rfl | rfl | rfl <;> simp
      · rcases mem_fin3NestedChainFamily_iff.mp hB with rfl | rfl | rfl <;> simp }

/-- The intersection graph of `fin3PairCycleFamily` is isomorphic to the complete graph `⊤` on
`Fin 3`. -/
noncomputable def fin3PairCycleIsoTop :
    setIntersectionGraph fin3PairCycleFamily ≃g (⊤ : SimpleGraph (Fin 3)) :=
  let toCycle : Fin 3 → fin3PairCycleFamily
    | 0 => ⟨{0, 1}, by simp⟩
    | 1 => ⟨{1, 2}, by simp⟩
    | 2 => ⟨{0, 2}, by simp⟩
  have hbij : Function.Bijective toCycle := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨A, hA⟩ ↦ ?_⟩
    · have hset := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; have h0 := Set.ext_iff.mp hset 0; simp [toCycle] at h0
      · exfalso; have h1 := Set.ext_iff.mp hset 1; simp [toCycle] at h1
      · exfalso; have h0 := Set.ext_iff.mp hset 0; simp [toCycle] at h0
      · rfl
      · exfalso; have h1 := Set.ext_iff.mp hset 1; simp [toCycle] at h1
      · exfalso; have h1 := Set.ext_iff.mp hset 1; simp [toCycle] at h1
      · exfalso; have h1 := Set.ext_iff.mp hset 1; simp [toCycle] at h1
      · rfl
    · rcases mem_fin3PairCycleFamily_iff.mp hA with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  { toEquiv := (Equiv.ofBijective toCycle hbij).symm
    map_rel_iff' := by
      rintro ⟨A, hA⟩ ⟨B, hB⟩
      simp only [top_adj, setIntersectionGraph_adj, ne_eq]
      refine ⟨fun hne ↦ ⟨fun h ↦ hne (congrArg _ h), ?_⟩,
        fun ⟨hne, _⟩ h ↦ hne ((Equiv.ofBijective toCycle hbij).symm.injective h)⟩
      rcases mem_fin3PairCycleFamily_iff.mp hA with rfl | rfl | rfl <;>
        rcases mem_fin3PairCycleFamily_iff.mp hB with rfl | rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨2, by simp, by simp⟩
      · exact ⟨0, by simp, by simp⟩ }

/-- Both `fin3NestedChainFamily` and `fin3PairCycleFamily` have isomorphic intersection graphs
(both isomorphic to `K₃`). -/
noncomputable def fin3NestedChainIsoPairCycle :
    setIntersectionGraph fin3NestedChainFamily ≃g setIntersectionGraph fin3PairCycleFamily :=
  fin3NestedChainIsoTop.trans fin3PairCycleIsoTop.symm

lemma fin3NestedChainIsoPairCycle_def :
    fin3NestedChainIsoPairCycle = fin3NestedChainIsoTop.trans fin3PairCycleIsoTop.symm := by rfl

/-- The intersection graph of `fin3NestedChainFamily` is a real interval graph. -/
theorem isIntervalGraph_fin3NestedChainFamily :
    (setIntersectionGraph fin3NestedChainFamily).IsIntervalGraph :=
  (Iso.isIntervalGraph_iff fin3NestedChainIsoTop).mpr isIntervalGraph_top

/-- The intersection graph of `fin3PairCycleFamily` is a real interval graph. -/
theorem isIntervalGraph_fin3PairCycleFamily :
    (setIntersectionGraph fin3PairCycleFamily).IsIntervalGraph :=
  (Iso.isIntervalGraph_iff fin3NestedChainIsoPairCycle).mp isIntervalGraph_fin3NestedChainFamily

/-- `fin3NestedChainFamily` admits a convex linear order (the standard linear order on `Fin 3`). -/
theorem admitsConvexLinearOrder_fin3NestedChainFamily :
    AdmitsConvexLinearOrder fin3NestedChainFamily := by
  rw [admitsConvexLinearOrder_iff]
  refine ⟨inferInstance, fun A hA ↦ ?_⟩
  rcases mem_fin3NestedChainFamily_iff.mp hA with rfl | rfl | rfl
  · exact Set.ordConnected_singleton
  · have heq : ({0, 1} : Set (Fin 3)) = Set.Icc 0 1 := by
      ext x; fin_cases x <;> decide
    rw [heq]
    exact Set.ordConnected_Icc
  · have heq : ({0, 1, 2} : Set (Fin 3)) = Set.Icc 0 2 := by
      ext x; fin_cases x <;> decide
    rw [heq]
    exact Set.ordConnected_Icc

/-- `fin3PairCycleFamily` does not admit a convex linear order under any linear order on `Fin 3`,
even though its intersection graph is isomorphic to that of `fin3NestedChainFamily`. -/
theorem not_admitsConvexLinearOrder_fin3PairCycleFamily :
    ¬ AdmitsConvexLinearOrder fin3PairCycleFamily := by
  rw [admitsConvexLinearOrder_iff]
  rintro ⟨l, hl⟩
  have not_between {a b c : Fin 3} (hac : ({a, c} : Set (Fin 3)) ∈ fin3PairCycleFamily)
      (hb : b ∉ ({a, c} : Set (Fin 3))) (hab : @LE.le (Fin 3) l.toLE a b)
      (hbc : @LE.le (Fin 3) l.toLE b c) : False :=
    hb ((@ordConnected_iff_forall_mem_of_le (Fin 3) l {a, c}).mp (hl {a, c} hac)
      hab hbc (by simp) (by simp))
  rcases l.le_total 0 1 with h01 | h10 <;>
    rcases l.le_total 1 2 with h12 | h21 <;>
      rcases l.le_total 0 2 with h02 | h20
  · exact not_between (a := 0) (b := 1) (c := 2) (by simp) (by decide) h01 h12
  · have h02 : @LE.le (Fin 3) l.toLE 0 2 := l.le_trans 0 1 2 h01 h12
    have h0eq2 : (0 : Fin 3) = 2 := l.le_antisymm 0 2 h02 h20
    exact absurd h0eq2 (by decide)
  · exact not_between (a := 0) (b := 2) (c := 1) (by simp [pair_comm]) (by decide) h02 h21
  · exact not_between (a := 2) (b := 0) (c := 1) (by simp [pair_comm]) (by decide) h20 h01
  · exact not_between (a := 1) (b := 0) (c := 2) (by simp) (by decide) h10 h02
  · exact not_between (a := 1) (b := 2) (c := 0) (by simp [pair_comm]) (by decide) h12 h20
  · have h20 : @LE.le (Fin 3) l.toLE 2 0 := l.le_trans 2 1 0 h21 h10
    have h0eq2 : (0 : Fin 3) = 2 := l.le_antisymm 0 2 h02 h20
    exact absurd h0eq2 (by decide)
  · exact not_between (a := 2) (b := 1) (c := 0) (by simp [pair_comm]) (by decide) h21 h10

end Fin3Example

/-! ### Singleton-augmented family and D. W. Morris's proposition -/

section SingletonAugmented

variable {Ω : Type*}

/-- The singleton-augmented family `C⁺ = (C \ {∅}) ∪ {{a} | a ∈ Ω}` obtained by removing `∅` from
`C` and adjoining all singleton subsets of `Ω`. -/
def singletonAugmented (C : Set (Set Ω)) : Set (Set Ω) :=
  (C \ {∅}) ∪ Set.range (fun a : Ω ↦ ({a} : Set Ω))

lemma singletonAugmented_def (C : Set (Set Ω)) :
    singletonAugmented C = (C \ {∅}) ∪ Set.range (fun a : Ω ↦ ({a} : Set Ω)) := by rfl

@[simp, grind =]
theorem mem_singletonAugmented_iff {C : Set (Set Ω)} {A : Set Ω} :
    A ∈ singletonAugmented C ↔ (A ∈ C ∧ A ≠ ∅) ∨ ∃ a : Ω, A = {a} := by
  simp only [singletonAugmented, mem_union, mem_sdiff, mem_singleton_iff, mem_range, eq_comm]

/-- Every member of `singletonAugmented C` is nonempty. -/
theorem nonempty_of_mem_singletonAugmented {C : Set (Set Ω)} {A : Set Ω}
    (hA : A ∈ singletonAugmented C) : A.Nonempty := by
  rcases mem_singletonAugmented_iff.mp hA with ⟨-, hne⟩ | ⟨a, rfl⟩
  · exact nonempty_iff_ne_empty.mpr hne
  · exact singleton_nonempty a

-- `@[simp]` omitted because `mem_singletonAugmented_iff` already simplifies the LHS.
/-- The empty set `∅` never belongs to `singletonAugmented C`. -/
theorem empty_notMem_singletonAugmented (C : Set (Set Ω)) : ∅ ∉ singletonAugmented C :=
  fun h ↦ not_nonempty_empty (nonempty_of_mem_singletonAugmented h)

-- `@[simp]` omitted because `mem_singletonAugmented_iff` already simplifies the LHS.
/-- Every singleton `{a}` (`a : Ω`) belongs to `singletonAugmented C`. -/
theorem singleton_mem_singletonAugmented (C : Set (Set Ω)) (a : Ω) :
    {a} ∈ singletonAugmented C :=
  mem_singletonAugmented_iff.mpr (.inr ⟨a, rfl⟩)

/-- Every nonempty member of `C` belongs to `singletonAugmented C`. -/
theorem mem_singletonAugmented_of_mem_of_nonempty {C : Set (Set Ω)} {A : Set Ω}
    (hA : A ∈ C) (hne : A.Nonempty) : A ∈ singletonAugmented C :=
  mem_singletonAugmented_iff.mpr (.inl ⟨hA, nonempty_iff_ne_empty.mp hne⟩)

/-- On a finite ground type `Ω`, `singletonAugmented C` is finite. -/
theorem finite_singletonAugmented [Finite Ω] (C : Set (Set Ω)) :
    (singletonAugmented C).Finite :=
  Set.toFinite _

/-- **D. W. Morris's Proposition**: on a finite ground set `Ω`, there exists a linear order on `Ω`
making every member of `C : Set (Set Ω)` order-convex if and only if the intersection graph of
`singletonAugmented C` is a real interval graph. -/
theorem exists_linearOrder_ordConnected_iff_isIntervalGraph_singletonAugmented [Finite Ω]
    (C : Set (Set Ω)) :
    (∃ l : LinearOrder Ω, ∀ A ∈ C, @Set.OrdConnected Ω l.toPreorder A) ↔
      (setIntersectionGraph (singletonAugmented C)).IsIntervalGraph := by
  refine ⟨fun ⟨l, hl⟩ ↦ ?_, fun hG ↦ ?_⟩
  · refine @isIntervalGraph_setIntersectionGraph_of_ordConnected Ω _ l
      (singletonAugmented C) fun A hA ↦ ?_
    rcases mem_singletonAugmented_iff.mp hA with ⟨hAC, -⟩ | ⟨a, rfl⟩
    · exact hl A hAC
    · exact @Set.ordConnected_singleton Ω l.toPartialOrder a
  · obtain ⟨s, t, hst_repr⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
    have hst (X : singletonAugmented C) : s X ≤ t X := hst_repr.le X
    have hd_nonempty (X Y : singletonAugmented C) :
        (X.1 ∩ Y.1).Nonempty ↔ s X ≤ t Y ∧ s Y ≤ t X := by
      by_cases hXY : X = Y
      · subst hXY
        rw [inter_self]
        exact ⟨fun _ ↦ ⟨hst X, hst X⟩, fun _ ↦ nonempty_of_mem_singletonAugmented X.2⟩
      · rw [← setIntersectionGraph_adj_of_ne hXY, hst_repr.adj_iff_le hXY]
    let sing (a : Ω) : singletonAugmented C := ⟨{a}, singleton_mem_singletonAugmented C a⟩
    have hsing_disj {a b : Ω} (hne : a ≠ b) :
        t (sing a) < s (sing b) ∨ t (sing b) < s (sing a) := by
      have hn : ¬ (({a} : Set Ω) ∩ {b}).Nonempty := by
        rintro ⟨x, rfl, hxb⟩
        exact hne (mem_singleton_iff.mp hxb)
      have hnot := mt (hd_nonempty (sing a) (sing b)).mpr hn
      push Not at hnot
      by_cases hle : s (sing a) ≤ t (sing b)
      · exact .inl (hnot hle)
      · exact .inr (lt_of_not_ge hle)
    have hsing_inj : Function.Injective (fun a : Ω ↦ s (sing a)) := by
      intro a b heq
      by_contra hne
      rcases hsing_disj hne with hlt | hlt
      · linarith [hst (sing a)]
      · linarith [hst (sing b)]
    have hlt_imp_t_lt_s {a b : Ω} (hlt : s (sing a) < s (sing b)) :
        t (sing a) < s (sing b) := by
      have hne : a ≠ b := fun h ↦ hlt.ne (congrArg (fun x ↦ s (sing x)) h)
      rcases hsing_disj hne with h | h
      · exact h
      · linarith [hst (sing b)]
    let l : LinearOrder Ω := pullbackLinearOrder (fun a : Ω ↦ s (sing a)) hsing_inj
    refine ⟨l, fun A hA ↦ ?_⟩
    by_cases hAne : A.Nonempty
    · let X_A : singletonAugmented C := ⟨A, mem_singletonAugmented_of_mem_of_nonempty hA hAne⟩
      have hd_in_iff (a : Ω) : a ∈ A ↔ s (sing a) ≤ t X_A ∧ s X_A ≤ t (sing a) := by
        rw [← singleton_inter_nonempty, hd_nonempty (sing a) X_A]
      refine (@ordConnected_iff_forall_mem_of_le Ω l A).mpr fun p q r hpq hqr hpA hrA ↦ ?_
      change s (sing p) ≤ s (sing q) at hpq
      change s (sing q) ≤ s (sing r) at hqr
      rcases eq_or_lt_of_le hpq with heq_pq | hlt_pq
      · exact hsing_inj heq_pq ▸ hpA
      · rcases eq_or_lt_of_le hqr with heq_qr | hlt_qr
        · exact (hsing_inj heq_qr).symm ▸ hrA
        · have htp : t (sing p) < s (sing q) := hlt_imp_t_lt_s hlt_pq
          have htq : t (sing q) < s (sing r) := hlt_imp_t_lt_s hlt_qr
          have hp_int := (hd_in_iff p).mp hpA
          have hr_int := (hd_in_iff r).mp hrA
          have hq_le : s (sing q) ≤ t (sing q) := hst (sing q)
          exact (hd_in_iff q).mpr ⟨by linarith, by linarith⟩
    · rw [not_nonempty_iff_eq_empty.mp hAne]
      exact @Set.ordConnected_empty Ω l.toPreorder

/-- `AdmitsConvexLinearOrder` formulation of D. W. Morris's Proposition: on a finite ground set
`Ω`, `C` admits a convex linear order if and only if `setIntersectionGraph (singletonAugmented C)`
is a real interval graph. -/
theorem admitsConvexLinearOrder_iff_isIntervalGraph_singletonAugmented [Finite Ω]
    (C : Set (Set Ω)) :
    AdmitsConvexLinearOrder C ↔
      (setIntersectionGraph (singletonAugmented C)).IsIntervalGraph := by
  rw [admitsConvexLinearOrder_iff,
    exists_linearOrder_ordConnected_iff_isIntervalGraph_singletonAugmented]

end SingletonAugmented

end Papers.arxiv_2011_07399
