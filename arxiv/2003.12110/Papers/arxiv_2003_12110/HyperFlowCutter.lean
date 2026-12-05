module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Gottesbüren, Michael Hamann, Sebastian
   Schlag, Dorothea Wagner, "Advanced Flow-Based Multilevel Hypergraph Partitioning",
   arXiv:2003.12110, https://arxiv.org/abs/2003.12110. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_12110.LawlerNetwork
import Mathlib.Tactic.Linarith

/-!
# Weighted HyperFlowCutter, Multilevel Refinement, and Keep-Piercing (`arXiv:2003.12110`, §3 & §4)

This module formalizes the core HyperFlowCutter (HFC) incremental maximum-flow framework,
multilevel `k`-way block-pair refinement, Picard–Queyranne residual SCC / keep-piercing sweeps,
and the piercing-vertex BFS/DFS initialization optimization from Sections 3 and 4
(`main.tex:235-307`, `main.tex:386`) of Gottesbüren, Hamann, Schlag, and Wagner,
*Advanced Flow-Based Multilevel Hypergraph Partitioning* (`arXiv:2003.12110`).

## Main definitions

- `expandTerminals`: preserves flow feasibility and value under monotone terminal expansion
  `S ⊆ S'`, `T ⊆ T'` (`main.tex:263`).
- `IsBalancedCut`: `ε`-balance predicate for bipartitions `(A, Aᶜ)` on a finite vertex set.
- `bothTerminalEdges`: hyperedges incident to both terminal sets `S` and `T` (`main.tex:275`).
- `refineBlockPair`: replaces two blocks `(P i, P j)` of a `k`-way partition with a new bipartition
  `(Vi', Vj')` of `P i ∪ P j` (`main.tex:270-278`).
- `blockPairCutEdges` and `blockPairCutVal`: hyperedges crossing between two blocks.
- `InSameResidualSCC`: mutual reachability in the residual network (`main.tex:299`).

## Main results

- `isMaximum_expand_sourceReachable`: adding `S_r` to `S` preserves maximality (`main.tex:263`).
- `pierceSource_hasAugmentingPath_iff` and `pierceTarget_hasAugmentingPath_iff`: piercing `S` with
  `u` creates an augmenting path iff `u ∈ T_r`, and piercing `T` with `u` creates an augmenting
  path iff `u ∈ S_r` (`main.tex:266`).
- `pierceSource_strict_ssubset` and `maxFlowVal_le_of_subset`: strict cut progression and cut-size
  monotonicity across HFC iterations (`main.tex:253, 258`).
- `hfc_unweighted_terminates_balanced`: growing the smaller cutside finds an `ε`-balanced
  bipartition in at most `|V|` iterations with monotonically non-decreasing cut values
  (`main.tex:253-259`).
- `cutVal_deleteEdges_bothTerminalEdges` and `isMinTerminalCut_deleteEdges_bothTerminalEdges_iff`:
  deleting hyperedges containing both terminals shifts cut weights by a constant and preserves
  minimum cuts (`main.tex:275`).
- `connectivityMetric_sub_refineBlockPair` and `connectivity_decrease_eq_remainingOrigCut_sub_flow`:
  the connectivity decrease equals the weight of the remaining original cut hyperedges minus the
  maximum flow value (`main.tex:277-278`).
- `minCut_mem_iff_of_inSameResidualSCC` and `keepPiercing_preserves_minCut`: Picard–Queyranne SCC
  invariance and keep-piercing sweeps through equal-weight minimum cuts (`main.tex:299-306`).
- `mem_sourceReachable_pierceSource_iff` and `mem_targetReachable_pierceTarget_iff`: only the last
  piercing vertex `p` can yield newly reachable vertices (`main.tex:386`).
-/

public section

namespace Papers.arxiv_2003_12110

open Finset

/-! ### Section 3.1 & Section 4 (`L386`): Terminal Expansion, Piercing, and Incremental Flows -/

section IncrementalFlow

universe u v w

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ x y, Fintype (Q x y)]
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Expanding disjoint terminal sets `S ⊆ S'` and `T ⊆ T'` preserves flow feasibility
(`main.tex:263`). -/
def expandTerminals {cap : TauCeti.Assignment Q K} {S T S' T' : Finset V}
    (f : TauCeti.SetFlow cap S T) (hS : S ⊆ S') (hT : T ⊆ T') (hDisj : Disjoint S' T') :
    TauCeti.SetFlow cap S' T' where
  toFun := f.toFun
  mem_Icc := f.mem_Icc
  conserve v hvS' hvT' := f.conserve v (fun h ↦ hvS' (hS h)) (fun h ↦ hvT' (hT h))
  excessAt_nonpos a haS' := by
    by_cases haS : a ∈ S
    · exact f.excessAt_nonpos a haS
    · have haT : a ∉ T := fun h ↦ Finset.disjoint_left.mp hDisj haS' (hT h)
      exact (f.conserve a haS haT).le
  excessAt_nonneg b hbT' := by
    by_cases hbT : b ∈ T
    · exact f.excessAt_nonneg b hbT
    · have hbS : b ∉ S := fun h ↦ Finset.disjoint_left.mp hDisj (hS h) hbT'
      exact (f.conserve b hbS hbT).ge

omit [IsOrderedAddMonoid K] in
/-- `expandTerminals` leaves the underlying arrow assignment unchanged. -/
@[simp]
lemma expandTerminals_toFun {cap : TauCeti.Assignment Q K} {S T S' T' : Finset V}
    (f : TauCeti.SetFlow cap S T) (hS : S ⊆ S') (hT : T ⊆ T') (hDisj : Disjoint S' T') :
    (expandTerminals f hS hT hDisj).toFun = f.toFun := by rfl

omit [IsOrderedAddMonoid K] in
/-- `expandTerminals` preserves the flow value (`main.tex:263`). -/
@[simp]
theorem val_expandTerminals {cap : TauCeti.Assignment Q K} {S T S' T' : Finset V}
    (f : TauCeti.SetFlow cap S T) (hS : S ⊆ S') (hT : T ⊆ T') (hDisj : Disjoint S' T') :
    (expandTerminals f hS hT hDisj).val = f.val := by
  rw [TauCeti.SetFlow.val_def, TauCeti.SetFlow.val_def, expandTerminals_toFun]
  symm
  refine Finset.sum_subset hT fun b hbT' hbT ↦ ?_
  exact f.conserve b (fun hbS ↦ Finset.disjoint_left.mp hDisj (hS hbS) hbT') hbT

omit [IsOrderedAddMonoid K] in
/-- **Monotonicity of maximum flow value (`main.tex:253`)**: expanding terminal sets can only
increase (or keep equal) the maximum flow / minimum cut value. -/
theorem maxFlowVal_le_of_subset {cap : TauCeti.Assignment Q K} {S T S' T' : Finset V}
    (f : TauCeti.SetFlow cap S T) {f' : TauCeti.SetFlow cap S' T'} (hf' : f'.IsMaximum)
    (hS : S ⊆ S') (hT : T ⊆ T') (hDisj : Disjoint S' T') :
    f.val ≤ f'.val := by
  rw [← val_expandTerminals f hS hT hDisj]
  exact TauCeti.SetFlow.isMaximum_iff.mp hf' (expandTerminals f hS hT hDisj)

/-- **Adding `S_r` to `S` preserves maximality (`main.tex:263`)**: only the piercing vertex can
break maximality of the previous flow. -/
theorem isMaximum_expand_sourceReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) :
    (expandTerminals f (subset_sourceReachable f) Finset.Subset.rfl
      ((disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
        (subset_targetReachable f))).IsMaximum := by
  have hDisj : Disjoint (sourceReachable f) T :=
    (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
      (subset_targetReachable f)
  rw [setFlow_isMaximum_iff_not_hasAugmentingPath hDisj, hasAugmentingPath_iff]
  rintro ⟨u, huSr, t, htT, hut⟩
  obtain ⟨s, hsS, hsu⟩ := (mem_sourceReachable_iff f).mp huSr
  exact (setFlow_isMaximum_iff_not_hasAugmentingPath hST f).mp hf
    ((hasAugmentingPath_iff f).mpr ⟨s, hsS, t, htT, hsu.trans hut⟩)

/-- Symmetrically, adding `T_r` to `T` preserves maximality of the previous flow. -/
theorem isMaximum_expand_targetReachable {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum) :
    (expandTerminals f Finset.Subset.rfl (subset_targetReachable f)
      ((disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_left
        (subset_sourceReachable f))).IsMaximum := by
  have hDisj : Disjoint S (targetReachable f) :=
    (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_left
      (subset_sourceReachable f)
  rw [setFlow_isMaximum_iff_not_hasAugmentingPath hDisj, hasAugmentingPath_iff]
  rintro ⟨s, hsS, v, hvTr, hsv⟩
  obtain ⟨t, htT, hvt⟩ := (mem_targetReachable_iff f).mp hvTr
  exact (setFlow_isMaximum_iff_not_hasAugmentingPath hST f).mp hf
    ((hasAugmentingPath_iff f).mpr ⟨s, hsS, t, htT, hsv.trans hvt⟩)

section Piercing

variable [DecidableEq V]

/-- **Avoid-augmenting-paths characterization (`main.tex:266`)**:
for a maximum `S`-`T` flow `f`, adding a piercing vertex `p ∉ T` to `S_r` creates an augmenting
path if and only if `p ∈ T_r`. -/
theorem pierceSource_hasAugmentingPath_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {p : V} (hpT : p ∉ T) :
    let hDisj : Disjoint (insert p (sourceReachable f)) T :=
      Finset.disjoint_insert_left.mpr ⟨hpT,
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
          (subset_targetReachable f)⟩
    HasAugmentingPath (expandTerminals f
      ((subset_sourceReachable f).trans (Finset.subset_insert p _)) Finset.Subset.rfl hDisj) ↔
      p ∈ targetReachable f := by
  intro hDisj
  rw [hasAugmentingPath_iff]
  constructor
  · rintro ⟨u, hu, t, ht, hut⟩
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | huSr
    · exact (mem_targetReachable_iff f).mpr ⟨t, ht, hut⟩
    · obtain ⟨s, hs, hsu⟩ := (mem_sourceReachable_iff f).mp huSr
      exact False.elim ((setFlow_isMaximum_iff_not_hasAugmentingPath hST f).mp hf
        ((hasAugmentingPath_iff f).mpr ⟨s, hs, t, ht, hsu.trans hut⟩))
  · intro hpTr
    obtain ⟨t, ht, hpt⟩ := (mem_targetReachable_iff f).mp hpTr
    exact ⟨p, Finset.mem_insert_self p _, t, ht, hpt⟩

/-- Equivalently, piercing `S_r` with `p ∉ T` maintains maximality of `f` if and only if
`p ∉ T_r` (`main.tex:264-266`). -/
theorem pierceSource_isMaximum_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {p : V} (hpT : p ∉ T) :
    let hDisj : Disjoint (insert p (sourceReachable f)) T :=
      Finset.disjoint_insert_left.mpr ⟨hpT,
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
          (subset_targetReachable f)⟩
    (expandTerminals f
      ((subset_sourceReachable f).trans (Finset.subset_insert p _)) Finset.Subset.rfl
        hDisj).IsMaximum ↔ p ∉ targetReachable f := by
  intro hDisj
  have hiff := pierceSource_hasAugmentingPath_iff hST hf hpT
  dsimp only at hiff
  rw [setFlow_isMaximum_iff_not_hasAugmentingPath hDisj, hiff]

/-- Symmetric avoid-augmenting-paths characterization for piercing the target side `T_r`:
adding `p ∉ S` to `T_r` creates an augmenting path if and only if `p ∈ S_r`. -/
theorem pierceTarget_hasAugmentingPath_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {p : V} (hpS : p ∉ S) :
    let hDisj : Disjoint S (insert p (targetReachable f)) :=
      Finset.disjoint_insert_right.mpr ⟨hpS,
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_left
          (subset_sourceReachable f)⟩
    HasAugmentingPath (expandTerminals f Finset.Subset.rfl
      ((subset_targetReachable f).trans (Finset.subset_insert p _)) hDisj) ↔
      p ∈ sourceReachable f := by
  intro hDisj
  rw [hasAugmentingPath_iff]
  constructor
  · rintro ⟨s, hs, v, hv, hsv⟩
    rw [Finset.mem_insert] at hv
    rcases hv with rfl | hvTr
    · exact (mem_sourceReachable_iff f).mpr ⟨s, hs, hsv⟩
    · obtain ⟨t, ht, hvt⟩ := (mem_targetReachable_iff f).mp hvTr
      exact False.elim ((setFlow_isMaximum_iff_not_hasAugmentingPath hST f).mp hf
        ((hasAugmentingPath_iff f).mpr ⟨s, hs, t, ht, hsv.trans hvt⟩))
  · intro hpSr
    obtain ⟨s, hs, hsp⟩ := (mem_sourceReachable_iff f).mp hpSr
    exact ⟨s, hs, p, Finset.mem_insert_self p _, hsp⟩

omit [IsOrderedAddMonoid K] in
/-- **Strict cut progression (`main.tex:258`)**: piercing `S_r` with `p ∉ S_r` guarantees that
every subsequent flow on `(insert p S_r, T)` has strictly larger source-reachable set `S'_r ⊃ S_r`,
yielding a different cut. -/
theorem pierceSource_strict_ssubset {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) {p : V} (hpSr : p ∉ sourceReachable f)
    (f' : TauCeti.SetFlow cap (insert p (sourceReachable f)) T) :
    sourceReachable f ⊂ sourceReachable f' := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨(Finset.subset_insert p (sourceReachable f)).trans (subset_sourceReachable f'), ?_⟩
  intro heq
  exact hpSr (heq ▸ subset_sourceReachable f' (Finset.mem_insert_self p _))

/-- **Piercing-vertex BFS/DFS initialization (`main.tex:386`)**:
after setting `S' = insert p S_r`, a vertex `v` is reachable from `S'` in the residual network of
`f` if and only if `v ∈ S_r` or `v` is positively reachable from `p`. Thus initializing BFS/DFS
solely at the piercing vertex `p` discovers all newly reachable vertices. -/
theorem mem_sourceReachable_pierceSource_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {p : V} (hpT : p ∉ T) (v : V) :
    let hDisj : Disjoint (insert p (sourceReachable f)) T :=
      Finset.disjoint_insert_left.mpr ⟨hpT,
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
          (subset_targetReachable f)⟩
    v ∈ sourceReachable (expandTerminals f
      ((subset_sourceReachable f).trans (Finset.subset_insert p _)) Finset.Subset.rfl hDisj) ↔
      v ∈ sourceReachable f ∨
        TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) p v := by
  intro hDisj
  rw [mem_sourceReachable_iff]
  constructor
  · rintro ⟨u, hu, huv⟩
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | huSr
    · exact Or.inr huv
    · exact Or.inl (mem_sourceReachable_of_positiveReachable f huSr huv)
  · rintro (hvSr | hpv)
    · exact ⟨v, Finset.mem_insert_of_mem hvSr, .refl _ v⟩
    · exact ⟨p, Finset.mem_insert_self p _, hpv⟩

/-- Symmetric piercing-vertex initialization for piercing the target side `T' = insert p T_r`
(`main.tex:386`). -/
theorem mem_targetReachable_pierceTarget_iff {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {p : V} (hpS : p ∉ S) (v : V) :
    let hDisj : Disjoint S (insert p (targetReachable f)) :=
      Finset.disjoint_insert_right.mpr ⟨hpS,
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_left
          (subset_sourceReachable f)⟩
    v ∈ targetReachable (expandTerminals f Finset.Subset.rfl
      ((subset_targetReachable f).trans (Finset.subset_insert p _)) hDisj) ↔
      v ∈ targetReachable f ∨
        TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) v p := by
  intro hDisj
  rw [mem_targetReachable_iff]
  constructor
  · rintro ⟨u, hu, hvu⟩
    rw [Finset.mem_insert] at hu
    rcases hu with rfl | huTr
    · exact Or.inr hvu
    · exact Or.inl (mem_targetReachable_of_positiveReachable f huTr hvu)
  · rintro (hvTr | hvp)
    · exact ⟨v, Finset.mem_insert_of_mem hvTr, .refl _ v⟩
    · exact ⟨p, Finset.mem_insert_self p _, hvp⟩

end Piercing

end IncrementalFlow

/-! ### Section 3.1 (`L253-259`): Unweighted HFC Termination and Balance Guarantee -/

section UnweightedHFC

universe u v w

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- An unweighted bipartition `(A, Aᶜ)` of `V` is *`ε`-balanced* if both sides are nonempty and
each has cardinality at most `(1 + ε) * (|V| / 2)`. -/
def IsBalancedCut (ε : ℝ) (A : Finset V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧
    (#A : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) ∧
    (#Aᶜ : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2)

/-- Characterization of `IsBalancedCut`. -/
lemma isBalancedCut_iff (ε : ℝ) (A : Finset V) :
    IsBalancedCut ε A ↔
      A.Nonempty ∧ Aᶜ.Nonempty ∧
        (#A : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) ∧
        (#Aᶜ : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) := by rfl

/-- One step of the core unweighted HFC algorithm (`main.tex:254-259`): given a maximum `S`-`T` flow
`f` whose source-side and target-side cuts are both unbalanced, HFC adds the smaller cutside to its
terminal set and pierces it with a vertex `p` outside the union of that cutside and the opposite
terminals. -/
def IsHFCStep {cap : TauCeti.Assignment Q K} (ε : ℝ)
    (S T S' T' : Finset V) (f : TauCeti.SetFlow cap S T) : Prop :=
  ¬ IsBalancedCut ε (sourceReachable f) ∧
  ¬ IsBalancedCut ε (targetReachable f)ᶜ ∧
  ((#(sourceReachable f) ≤ #(targetReachable f) ∧
      ∃ p ∈ (sourceReachable f ∪ T)ᶜ, S' = insert p (sourceReachable f) ∧ T' = T) ∨
    (#(targetReachable f) < #(sourceReachable f) ∧
      ∃ p ∈ (S ∪ targetReachable f)ᶜ, S' = S ∧ T' = insert p (targetReachable f)))

omit [IsOrderedAddMonoid K] in
/-- Characterization of `IsHFCStep`. -/
lemma isHFCStep_iff {cap : TauCeti.Assignment Q K} (ε : ℝ)
    (S T S' T' : Finset V) (f : TauCeti.SetFlow cap S T) :
    IsHFCStep ε S T S' T' f ↔
      ¬ IsBalancedCut ε (sourceReachable f) ∧
      ¬ IsBalancedCut ε (targetReachable f)ᶜ ∧
      ((#(sourceReachable f) ≤ #(targetReachable f) ∧
          ∃ p ∈ (sourceReachable f ∪ T)ᶜ, S' = insert p (sourceReachable f) ∧ T' = T) ∨
        (#(targetReachable f) < #(sourceReachable f) ∧
          ∃ p ∈ (S ∪ targetReachable f)ᶜ, S' = S ∧ T' = insert p (targetReachable f))) := by rfl

/-- Inductive execution trace of core unweighted HFC terminating in `steps` iterations with an
`ε`-balanced minimum cut and monotonically non-decreasing flow values (`main.tex:253-259`). -/
inductive HFCTerminates (cap : TauCeti.Assignment Q K) (ε : ℝ) :
    ℕ → Finset V → Finset V → K → Finset V → Prop
  | done {S T : Finset V} (f : TauCeti.SetFlow cap S T) (A : Finset V) :
      Disjoint S T → f.IsMaximum →
      (A = sourceReachable f ∨ A = (targetReachable f)ᶜ) →
      IsBalancedCut ε A →
      HFCTerminates cap ε 0 S T f.val A
  | step {n : ℕ} {S T S' T' A : Finset V} {val' : K}
      (f : TauCeti.SetFlow cap S T) :
      Disjoint S T → f.IsMaximum →
      IsHFCStep ε S T S' T' f →
      f.val ≤ val' →
      HFCTerminates cap ε n S' T' val' A →
      HFCTerminates cap ε (n + 1) S T f.val A

private lemma hfc_step_invariant (ε : ℝ) {S T Sr Tr : Finset V}
    (hfeas : (((Fintype.card V + 1) / 2 : ℕ) : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2))
    (hSn : S.Nonempty) (hTn : T.Nonempty)
    (hSL : (#S : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2))
    (hTL : (#T : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2))
    (hSSr : S ⊆ Sr) (hTTr : T ⊆ Tr) (hSrTr : Disjoint Sr Tr)
    (hunbalS : ¬ IsBalancedCut ε Sr) (hunbalT : ¬ IsBalancedCut ε Trᶜ) :
    (#Sr ≤ #Tr →
      ((#Sr + 1 : ℕ) : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) ∧ (Sr ∪ T)ᶜ.Nonempty) ∧
    (#Tr < #Sr →
      ((#Tr + 1 : ℕ) : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) ∧ (S ∪ Tr)ᶜ.Nonempty) := by
  have hsum : #Sr + #Tr ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hSrTr]
    exact Finset.card_le_univ _
  have hSr_ne : Sr.Nonempty := hSn.mono hSSr
  have hTr_ne : Tr.Nonempty := hTn.mono hTTr
  have hSrc_ne : Srᶜ.Nonempty := hTr_ne.mono (Finset.subset_compl_iff_disjoint_left.mpr hSrTr)
  have hTrc_ne : Trᶜ.Nonempty := hSr_ne.mono (Finset.subset_compl_iff_disjoint_right.mpr hSrTr)
  constructor
  · intro hle
    have hSr_half : #Sr ≤ Fintype.card V / 2 := by omega
    have hSr_le_L : (#Sr : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) := by
      have h1 : (#Sr : ℝ) ≤ (((Fintype.card V + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show #Sr ≤ (Fintype.card V + 1) / 2 by omega)
      exact h1.trans hfeas
    have hSrc_gt : (1 + ε) * ((Fintype.card V : ℝ) / 2) < (#Srᶜ : ℝ) := by
      by_contra hnot
      push Not at hnot
      exact hunbalS ⟨hSr_ne, hSrc_ne, hSr_le_L, hnot⟩
    have hcard_c : #Srᶜ = Fintype.card V - #Sr := Finset.card_compl Sr
    have hnat_lt : (Fintype.card V + 1) / 2 < Fintype.card V - #Sr := by
      have hreal : (((Fintype.card V + 1) / 2 : ℕ) : ℝ) < ((Fintype.card V - #Sr : ℕ) : ℝ) := by
        rw [← hcard_c]
        exact hfeas.trans_lt hSrc_gt
      exact_mod_cast hreal
    have hsucc : #Sr + 1 ≤ (Fintype.card V + 1) / 2 := by omega
    refine ⟨(Nat.cast_le.mpr hsucc).trans hfeas, ?_⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
    have hsub : Srᶜ ⊆ T := fun x hx ↦ by
      have hxU : x ∈ Sr ∪ T := hempty ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hxU).resolve_left (Finset.mem_compl.mp hx)
    have hcard_le : (#Srᶜ : ℝ) ≤ (#T : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith
  · intro hlt
    have hTr_half : #Tr ≤ Fintype.card V / 2 := by omega
    have hTr_le_L : (#Tr : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) := by
      have h1 : (#Tr : ℝ) ≤ (((Fintype.card V + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show #Tr ≤ (Fintype.card V + 1) / 2 by omega)
      exact h1.trans hfeas
    have hTrc_gt : (1 + ε) * ((Fintype.card V : ℝ) / 2) < (#Trᶜ : ℝ) := by
      by_contra hnot
      push Not at hnot
      exact hunbalT ⟨hTrc_ne, by simpa [compl_compl] using hTr_ne, hnot,
        by simpa [compl_compl] using hTr_le_L⟩
    have hcard_c : #Trᶜ = Fintype.card V - #Tr := Finset.card_compl Tr
    have hnat_lt : (Fintype.card V + 1) / 2 < Fintype.card V - #Tr := by
      have hreal : (((Fintype.card V + 1) / 2 : ℕ) : ℝ) < ((Fintype.card V - #Tr : ℕ) : ℝ) := by
        rw [← hcard_c]
        exact hfeas.trans_lt hTrc_gt
      exact_mod_cast hreal
    have hsucc : #Tr + 1 ≤ (Fintype.card V + 1) / 2 := by omega
    refine ⟨(Nat.cast_le.mpr hsucc).trans hfeas, ?_⟩
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
    have hsub : Trᶜ ⊆ S := fun x hx ↦ by
      have hxU : x ∈ S ∪ Tr := hempty ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hxU).resolve_right (Finset.mem_compl.mp hx)
    have hcard_le : (#Trᶜ : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    linarith

/-- **Unweighted HFC termination, balance, and iteration bound (`main.tex:253-259`)**:
whenever an `ε`-balanced bipartition of `V` exists (`⌈|V|/2⌉ ≤ (1+ε)|V|/2`), starting from any
nonempty disjoint terminals `S₀, T₀` of size at most `(1+ε)|V|/2`, growing the smaller cutside
terminates in at most `|V| - (|S₀| + |T₀|) ≤ |V|` iterations with an `ε`-balanced bipartition and
monotonically non-decreasing flow values. -/
theorem hfc_unweighted_terminates_balanced {cap : TauCeti.Assignment Q K} (hcap : 0 ≤ cap)
    {ε : ℝ}
    (hfeas : (((Fintype.card V + 1) / 2 : ℕ) : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2))
    (S₀ T₀ : Finset V) (hSn : S₀.Nonempty) (hTn : T₀.Nonempty) (hDisj : Disjoint S₀ T₀)
    (hSL : (#S₀ : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2))
    (hTL : (#T₀ : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2)) :
    ∃ (steps : ℕ) (val : K) (A : Finset V),
      steps ≤ Fintype.card V - (#S₀ + #T₀) ∧
      HFCTerminates cap ε steps S₀ T₀ val A := by
  suffices h : ∀ k : ℕ, ∀ (S T : Finset V),
      Fintype.card V - (#S + #T) ≤ k →
      S.Nonempty → T.Nonempty → Disjoint S T →
      (#S : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) →
      (#T : ℝ) ≤ (1 + ε) * ((Fintype.card V : ℝ) / 2) →
      ∃ (steps : ℕ) (val : K) (A : Finset V),
        steps ≤ Fintype.card V - (#S + #T) ∧ HFCTerminates cap ε steps S T val A from
    h (Fintype.card V - (#S₀ + #T₀)) S₀ T₀ le_rfl hSn hTn hDisj hSL hTL
  intro k
  induction k with
  | zero =>
    intro S T hk hS hT hST hSL' hTL'
    obtain ⟨f, hf⟩ := TauCeti.SetFlow.exists_isMaximum (A := S) (B := T) hcap
    have hcard_le : #S + #T ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hST]; exact Finset.card_le_univ _
    have hcard_eq : #S + #T = Fintype.card V := by omega
    have huniv : S ∪ T = Finset.univ := Finset.eq_univ_of_card _
      (by rw [Finset.card_union_of_disjoint hST, hcard_eq])
    have hSr_eq : sourceReachable f = S := by
      apply Finset.Subset.antisymm _ (subset_sourceReachable f)
      intro x hx
      have hdisjST := (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
        (subset_targetReachable f)
      have hxU : x ∈ S ∪ T := huniv ▸ Finset.mem_univ x
      exact (Finset.mem_union.mp hxU).resolve_right (Finset.disjoint_left.mp hdisjST hx)
    have hSc_eq : Sᶜ = T := by
      ext x; simp only [Finset.mem_compl]
      constructor
      · intro hx; exact (Finset.mem_union.mp (huniv ▸ Finset.mem_univ x)).resolve_left hx
      · intro hx; exact Finset.disjoint_right.mp hST hx
    have hbal : IsBalancedCut ε (sourceReachable f) := by
      rw [hSr_eq]
      exact ⟨hS, by rwa [hSc_eq], hSL', by rwa [hSc_eq]⟩
    exact ⟨0, f.val, sourceReachable f, Nat.zero_le _,
      HFCTerminates.done f (sourceReachable f) hST hf (Or.inl rfl) hbal⟩
  | succ k ih =>
    intro S T hk hS hT hST hSL' hTL'
    obtain ⟨f, hf⟩ := TauCeti.SetFlow.exists_isMaximum (A := S) (B := T) hcap
    by_cases hbalS : IsBalancedCut ε (sourceReachable f)
    · exact ⟨0, f.val, sourceReachable f, Nat.zero_le _,
        HFCTerminates.done f (sourceReachable f) hST hf (Or.inl rfl) hbalS⟩
    · by_cases hbalT : IsBalancedCut ε (targetReachable f)ᶜ
      · exact ⟨0, f.val, (targetReachable f)ᶜ, Nat.zero_le _,
          HFCTerminates.done f (targetReachable f)ᶜ hST hf (Or.inr rfl) hbalT⟩
      · have hSrTr := disjoint_sourceReachable_targetReachable_of_isMaximum hST hf
        have hinv := hfc_step_invariant ε hfeas hS hT hSL' hTL'
          (subset_sourceReachable f) (subset_targetReachable f) hSrTr hbalS hbalT
        by_cases hle : #(sourceReachable f) ≤ #(targetReachable f)
        · obtain ⟨hL', ⟨p, hp⟩⟩ := hinv.1 hle
          have hp_not_Sr : p ∉ sourceReachable f := fun h ↦
            (Finset.mem_compl.mp hp) (Finset.mem_union_left T h)
          have hp_not_T : p ∉ T := fun h ↦
            (Finset.mem_compl.mp hp) (Finset.mem_union_right _ h)
          let S' := insert p (sourceReachable f)
          have hDisj' : Disjoint S' T :=
            Finset.disjoint_insert_left.mpr ⟨hp_not_T,
              hSrTr.mono_right (subset_targetReachable f)⟩
          have hcardS' : #S' = #(sourceReachable f) + 1 := Finset.card_insert_of_notMem hp_not_Sr
          have hcardS_le : #S ≤ #(sourceReachable f) :=
            Finset.card_le_card (subset_sourceReachable f)
          have hcard_lt : #S + #T < #S' + #T := by omega
          have hcard_le' : #S' + #T ≤ Fintype.card V := by
            rw [← Finset.card_union_of_disjoint hDisj']; exact Finset.card_le_univ _
          obtain ⟨steps, val', A, hsteps, hterm⟩ := ih S' T (by omega)
            ⟨p, Finset.mem_insert_self p _⟩ hT hDisj' (by rw [hcardS']; exact hL') hTL'
          have hmono : f.val ≤ val' := by
            cases hterm with
            | done f' _ _ hf' _ _ =>
              exact maxFlowVal_le_of_subset f hf'
                ((subset_sourceReachable f).trans (Finset.subset_insert p _)) Finset.Subset.rfl
                hDisj'
            | step f' _ hf' _ _ _ =>
              exact maxFlowVal_le_of_subset f hf'
                ((subset_sourceReachable f).trans (Finset.subset_insert p _)) Finset.Subset.rfl
                hDisj'
          exact ⟨steps + 1, f.val, A, by omega,
            HFCTerminates.step f hST hf
              ⟨hbalS, hbalT, Or.inl ⟨hle, p, hp, rfl, rfl⟩⟩ hmono hterm⟩
        · push Not at hle
          obtain ⟨hL', ⟨p, hp⟩⟩ := hinv.2 hle
          have hp_not_S : p ∉ S := fun h ↦
            (Finset.mem_compl.mp hp) (Finset.mem_union_left _ h)
          have hp_not_Tr : p ∉ targetReachable f := fun h ↦
            (Finset.mem_compl.mp hp) (Finset.mem_union_right S h)
          let T' := insert p (targetReachable f)
          have hDisj' : Disjoint S T' :=
            Finset.disjoint_insert_right.mpr ⟨hp_not_S,
              hSrTr.mono_left (subset_sourceReachable f)⟩
          have hcardT' : #T' = #(targetReachable f) + 1 := Finset.card_insert_of_notMem hp_not_Tr
          have hcardT_le : #T ≤ #(targetReachable f) :=
            Finset.card_le_card (subset_targetReachable f)
          have hcard_lt : #S + #T < #S + #T' := by omega
          have hcard_le' : #S + #T' ≤ Fintype.card V := by
            rw [← Finset.card_union_of_disjoint hDisj']; exact Finset.card_le_univ _
          obtain ⟨steps, val', A, hsteps, hterm⟩ := ih S T' (by omega)
            hS ⟨p, Finset.mem_insert_self p _⟩ hDisj' hSL' (by rw [hcardT']; exact hL')
          have hmono : f.val ≤ val' := by
            cases hterm with
            | done f' _ _ hf' _ _ =>
              exact maxFlowVal_le_of_subset f hf' Finset.Subset.rfl
                ((subset_targetReachable f).trans (Finset.subset_insert p _)) hDisj'
            | step f' _ hf' _ _ _ =>
              exact maxFlowVal_le_of_subset f hf' Finset.Subset.rfl
                ((subset_targetReachable f).trans (Finset.subset_insert p _)) hDisj'
          exact ⟨steps + 1, f.val, A, by omega,
            HFCTerminates.step f hST hf
              ⟨hbalS, hbalT, Or.inr ⟨hle, p, hp, rfl, rfl⟩⟩ hmono hterm⟩

end UnweightedHFC

/-! ### Section 3.2: Multilevel `k`-Way Block-Pair Refinement (`main.tex:268-288`) -/

section MultilevelRefinement

variable {V E : Type*}

/-- Hyperedges containing pins in both terminal sets `S` and `T` (`main.tex:275`). -/
def bothTerminalEdges [DecidableEq V] (H : MultiHypergraph V E) (S T : Finset V) : Finset E :=
  H.edges.filter fun e ↦ (∃ u ∈ H.inc e, u ∈ S) ∧ (∃ v ∈ H.inc e, v ∈ T)

/-- Membership characterization for `bothTerminalEdges`. -/
lemma mem_bothTerminalEdges_iff [DecidableEq V] {H : MultiHypergraph V E} {S T : Finset V} {e : E} :
    e ∈ bothTerminalEdges H S T ↔
      e ∈ H.edges ∧ (∃ u ∈ H.inc e, u ∈ S) ∧ (∃ v ∈ H.inc e, v ∈ T) := by
  simp [bothTerminalEdges]

/-- Every hyperedge meeting both `S` and `T` belongs to `H.cutEdges A` for every `(S, T)`-terminal
cut `A` (`main.tex:275`). -/
theorem bothTerminalEdges_subset_cutEdges [DecidableEq V] {H : MultiHypergraph V E}
    {S T A : Finset V} (hA : H.IsTerminalCut S T A) :
    bothTerminalEdges H S T ⊆ H.cutEdges A := by
  intro e he
  obtain ⟨heE, ⟨u, huInc, huS⟩, ⟨v, hvInc, hvT⟩⟩ := mem_bothTerminalEdges_iff.mp he
  exact MultiHypergraph.mem_cutEdges_iff.mpr
    ⟨heE, ⟨u, huInc, hA.2.1 huS⟩, ⟨v, hvInc, Finset.disjoint_right.mp hA.2.2 hvT⟩⟩

/-- **Constant-shift identity for removing both-terminal hyperedges (`main.tex:275`)**:
deleting `bothTerminalEdges H S T` lowers the weight of every `(S, T)`-terminal cut by the exact
constant `∑ e ∈ bothTerminalEdges H S T, ω e`. -/
theorem cutVal_deleteEdges_bothTerminalEdges [DecidableEq V]
    {K : Type*} [AddCommMonoid K] {H : MultiHypergraph V E} (ω : E → K)
    {S T A : Finset V} (hA : H.IsTerminalCut S T A) :
    H.cutVal ω A =
      (H.deleteEdges (bothTerminalEdges H S T)).cutVal ω A +
        ∑ e ∈ bothTerminalEdges H S T, ω e := by
  classical
  have hcutEq : (H.deleteEdges (bothTerminalEdges H S T)).cutEdges A =
      H.cutEdges A \ bothTerminalEdges H S T := by
    ext e
    simp only [MultiHypergraph.mem_cutEdges_iff, MultiHypergraph.mem_deleteEdges_edges_iff,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨heE, heNot⟩, h1, h2⟩
      rw [H.deleteEdges_inc_of_notMem heNot] at h1 h2
      exact ⟨⟨heE, h1, h2⟩, heNot⟩
    · rintro ⟨⟨heE, h1, h2⟩, heNot⟩
      refine ⟨⟨heE, heNot⟩, ?_, ?_⟩
      · rwa [H.deleteEdges_inc_of_notMem heNot]
      · rwa [H.deleteEdges_inc_of_notMem heNot]
  rw [MultiHypergraph.cutVal_def, MultiHypergraph.cutVal_def, hcutEq]
  exact (Finset.sum_sdiff (bothTerminalEdges_subset_cutEdges hA)).symm

/-- Removing hyperedges containing both terminals preserves minimum `(S, T)`-terminal cuts
(`main.tex:275`). -/
theorem isMinTerminalCut_deleteEdges_bothTerminalEdges_iff [DecidableEq V]
    {K : Type*} [AddCommMonoid K] [PartialOrder K] [IsOrderedCancelAddMonoid K]
    {H : MultiHypergraph V E} (ω : E → K) {S T A : Finset V} :
    H.IsMinTerminalCut ω S T A ↔
      (H.deleteEdges (bothTerminalEdges H S T)).IsMinTerminalCut ω S T A := by
  have hterm : ∀ B, H.IsTerminalCut S T B ↔
      (H.deleteEdges (bothTerminalEdges H S T)).IsTerminalCut S T B := fun B ↦ by
    simp [MultiHypergraph.isTerminalCut_iff, MultiHypergraph.deleteEdges_verts]
  constructor
  · rintro ⟨hA, hmin⟩
    refine ⟨(hterm A).mp hA, fun B hB ↦ ?_⟩
    have hB' := (hterm B).mpr hB
    have hle := hmin B hB'
    rw [cutVal_deleteEdges_bothTerminalEdges ω hA,
      cutVal_deleteEdges_bothTerminalEdges ω hB'] at hle
    exact le_of_add_le_add_right hle
  · rintro ⟨hA, hmin⟩
    have hA' := (hterm A).mpr hA
    refine ⟨hA', fun B hB ↦ ?_⟩
    rw [cutVal_deleteEdges_bothTerminalEdges ω hA',
      cutVal_deleteEdges_bothTerminalEdges ω hB]
    exact add_le_add (hmin B ((hterm B).mp hB)) le_rfl

/-- Hyperedges crossing between two vertex subsets `A` and `B`. -/
def blockPairCutEdges [DecidableEq V] (H : MultiHypergraph V E) (A B : Finset V) : Finset E :=
  H.edges.filter fun e ↦ (∃ u ∈ H.inc e, u ∈ A) ∧ (∃ v ∈ H.inc e, v ∈ B)

/-- Membership characterization for `blockPairCutEdges`. -/
lemma mem_blockPairCutEdges_iff [DecidableEq V] {H : MultiHypergraph V E} {A B : Finset V} {e : E} :
    e ∈ blockPairCutEdges H A B ↔
      e ∈ H.edges ∧ (∃ u ∈ H.inc e, u ∈ A) ∧ (∃ v ∈ H.inc e, v ∈ B) := by
  simp [blockPairCutEdges]

/-- Weighted cut between two blocks `A` and `B`. -/
def blockPairCutVal [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℕ) (A B : Finset V) : ℕ :=
  ∑ e ∈ blockPairCutEdges H A B, ω e

/-- Explicit sum formula for `blockPairCutVal`. -/
lemma blockPairCutVal_eq_sum [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℕ)
    (A B : Finset V) :
    blockPairCutVal H ω A B = ∑ e ∈ blockPairCutEdges H A B, ω e := by rfl

/-- Refining a block pair `(i, j)` of a `k`-way partition `P` by replacing `P i ↦ Vi'` and
`P j ↦ Vj'` while keeping all other blocks unchanged (`main.tex:270-278`). -/
def refineBlockPair {k : ℕ} (P : Fin k → Finset V) (i j : Fin k) (Vi' Vj' : Finset V)
    (ℓ : Fin k) : Finset V :=
  if ℓ = i then Vi' else if ℓ = j then Vj' else P ℓ

/-- Value of `refineBlockPair` at block `i`. -/
@[simp]
lemma refineBlockPair_left {k : ℕ} (P : Fin k → Finset V) (i j : Fin k) (Vi' Vj' : Finset V) :
    refineBlockPair P i j Vi' Vj' i = Vi' := by
  simp [refineBlockPair]

/-- Value of `refineBlockPair` at block `j` when `i ≠ j`. -/
@[simp]
lemma refineBlockPair_right {k : ℕ} (P : Fin k → Finset V) {i j : Fin k} (hij : i ≠ j)
    (Vi' Vj' : Finset V) :
    refineBlockPair P i j Vi' Vj' j = Vj' := by
  simp [refineBlockPair, hij.symm]

/-- Value of `refineBlockPair` at any block `ℓ ∉ {i, j}`. -/
lemma refineBlockPair_ne {k : ℕ} (P : Fin k → Finset V) {i j ℓ : Fin k} (hℓi : ℓ ≠ i)
    (hℓj : ℓ ≠ j) (Vi' Vj' : Finset V) :
    refineBlockPair P i j Vi' Vj' ℓ = P ℓ := by
  simp [refineBlockPair, hℓi, hℓj]

/-- Replacing a pair of blocks `(P i, P j)` (`i ≠ j`) by a bipartition `(Vi', Vj')` of `P i ∪ P j`
yields a valid `k`-way partition of `H`. -/
theorem isKPartition_refineBlockPair [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    {P : Fin k → Finset V} (hP : H.IsKPartition P) {i j : Fin k} (hij : i ≠ j)
    {Vi' Vj' : Finset V} (hVi : Vi'.Nonempty) (hVj : Vj'.Nonempty)
    (hDisj : Disjoint Vi' Vj') (hUnion : Vi' ∪ Vj' = P i ∪ P j) :
    H.IsKPartition (refineBlockPair P i j Vi' Vj') := by
  have hsubVi : Vi' ⊆ P i ∪ P j := hUnion ▸ Finset.subset_union_left
  have hsubVj : Vj' ⊆ P i ∪ P j := hUnion ▸ Finset.subset_union_right
  refine ⟨fun ℓ ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · unfold refineBlockPair
    split_ifs
    · exact hVi
    · exact hVj
    · exact hP.1 ℓ
  · dsimp only [Function.onFun, refineBlockPair]
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp only [hai, haj, hbi, hbj, hij.symm, ↓reduceIte]
    all_goals first
      | exact absurd (hai.trans hbi.symm) hab
      | exact absurd (haj.trans hbj.symm) hab
      | exact absurd (hai.symm.trans haj) hij
      | exact absurd (hbi.symm.trans hbj) hij
      | exact hDisj
      | exact hDisj.symm
      | exact (Finset.disjoint_union_left.mpr
          ⟨hP.2.1 (Ne.symm hbi), hP.2.1 (Ne.symm hbj)⟩).mono_left hsubVi
      | exact (Finset.disjoint_union_left.mpr
          ⟨hP.2.1 (Ne.symm hbi), hP.2.1 (Ne.symm hbj)⟩).mono_left hsubVj
      | exact (Finset.disjoint_union_right.mpr ⟨hP.2.1 hai, hP.2.1 haj⟩).mono_right hsubVi
      | exact (Finset.disjoint_union_right.mpr ⟨hP.2.1 hai, hP.2.1 haj⟩).mono_right hsubVj
      | exact hP.2.1 hab
  · have hbi : Finset.univ.biUnion P = H.verts := by convert hP.2.2
    rw [Subsingleton.elim (Classical.decEq V) inferInstance, ← hbi]
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, refineBlockPair]
    constructor
    · rintro ⟨ℓ, hv⟩
      split_ifs at hv with h1 h2
      · rcases Finset.mem_union.mp (hsubVi hv) with h | h
        · exact ⟨i, h⟩
        · exact ⟨j, h⟩
      · rcases Finset.mem_union.mp (hsubVj hv) with h | h
        · exact ⟨i, h⟩
        · exact ⟨j, h⟩
      · exact ⟨ℓ, hv⟩
    · rintro ⟨ℓ, hv⟩
      by_cases h1 : ℓ = i
      · rw [h1] at hv
        rcases Finset.mem_union.mp (hUnion.symm ▸ Finset.mem_union_left (P j) hv) with h | h
        · exact ⟨i, by simp [h]⟩
        · exact ⟨j, by simp [hij.symm, h]⟩
      · by_cases h2 : ℓ = j
        · rw [h2] at hv
          rcases Finset.mem_union.mp (hUnion.symm ▸ Finset.mem_union_right (P i) hv) with h | h
          · exact ⟨i, by simp [h]⟩
          · exact ⟨j, by simp [hij.symm, h]⟩
        · exact ⟨ℓ, by simp [h1, h2, hv]⟩

private lemma hyperedgeConnectivity_diff_refineBlockPair [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {k : ℕ} {P : Fin k → Finset V} {i j : Fin k} (hij : i ≠ j)
    {Vi' Vj' : Finset V} (hUnion : Vi' ∪ Vj' = P i ∪ P j) {e : E} (he : e ∈ H.edges) :
    ((hyperedgeConnectivity H P e - 1 : ℕ) : ℤ) -
        ((hyperedgeConnectivity H (refineBlockPair P i j Vi' Vj') e - 1 : ℕ) : ℤ) =
      (if e ∈ blockPairCutEdges H (P i) (P j) then (1 : ℤ) else 0) -
        (if e ∈ blockPairCutEdges H Vi' Vj' then (1 : ℤ) else 0) := by
  let P' := refineBlockPair P i j Vi' Vj'
  let rest := (connectedBlocks H P e).erase i |>.erase j
  have hrest_eq : ((connectedBlocks H P' e).erase i).erase j = rest := by
    ext ℓ
    simp only [rest, Finset.mem_erase, mem_connectedBlocks_iff, P', refineBlockPair]
    constructor
    · rintro ⟨hℓj, hℓi, v, hv, hvP'⟩
      simp only [hℓi, hℓj, ↓reduceIte] at hvP'
      exact ⟨hℓj, hℓi, v, hv, hvP'⟩
    · rintro ⟨hℓj, hℓi, v, hv, hvP⟩
      refine ⟨hℓj, hℓi, v, hv, ?_⟩
      simp only [hℓi, hℓj, ↓reduceIte]
      exact hvP
  have hcard_split : ∀ (Q : Fin k → Finset V),
      #(connectedBlocks H Q e) =
        #(((connectedBlocks H Q e).erase i).erase j) +
          (if i ∈ connectedBlocks H Q e then 1 else 0) +
          (if j ∈ connectedBlocks H Q e then 1 else 0) := fun Q ↦ by
    have h1 : #(connectedBlocks H Q e) =
        #((connectedBlocks H Q e).erase i) + (if i ∈ connectedBlocks H Q e then 1 else 0) := by
      by_cases hi : i ∈ connectedBlocks H Q e
      · simp only [hi, ↓reduceIte]
        exact (Finset.card_erase_add_one hi).symm
      · simp [hi]
    have h2 : #((connectedBlocks H Q e).erase i) =
        #(((connectedBlocks H Q e).erase i).erase j) +
          (if j ∈ connectedBlocks H Q e then 1 else 0) := by
      have hj_iff : j ∈ (connectedBlocks H Q e).erase i ↔ j ∈ connectedBlocks H Q e := by
        simp [hij.symm]
      by_cases hj : j ∈ connectedBlocks H Q e
      · have hj' : j ∈ (connectedBlocks H Q e).erase i := hj_iff.mpr hj
        simp only [hj, ↓reduceIte]
        exact (Finset.card_erase_add_one hj').symm
      · simp [hj]
    omega
  have hcP := hcard_split P
  have hcP' := hcard_split P'
  rw [hrest_eq] at hcP'
  have hP'_i : i ∈ connectedBlocks H P' e ↔ ∃ v ∈ H.inc e, v ∈ Vi' := by
    simp [mem_connectedBlocks_iff, P', refineBlockPair]
  have hP'_j : j ∈ connectedBlocks H P' e ↔ ∃ v ∈ H.inc e, v ∈ Vj' := by
    simp [mem_connectedBlocks_iff, P', refineBlockPair, hij.symm]
  have hP_i : i ∈ connectedBlocks H P e ↔ ∃ v ∈ H.inc e, v ∈ P i := mem_connectedBlocks_iff
  have hP_j : j ∈ connectedBlocks H P e ↔ ∃ v ∈ H.inc e, v ∈ P j := mem_connectedBlocks_iff
  have hEither : (i ∈ connectedBlocks H P e ∨ j ∈ connectedBlocks H P e) ↔
      (i ∈ connectedBlocks H P' e ∨ j ∈ connectedBlocks H P' e) := by
    rw [hP_i, hP_j, hP'_i, hP'_j]
    have hEq : (∃ v ∈ H.inc e, v ∈ P i ∪ P j) ↔ (∃ v ∈ H.inc e, v ∈ Vi' ∪ Vj') := by
      rw [hUnion]
    simpa [Finset.mem_union, exists_or, and_or_left] using hEq
  have hcutP : e ∈ blockPairCutEdges H (P i) (P j) ↔
      i ∈ connectedBlocks H P e ∧ j ∈ connectedBlocks H P e := by
    rw [blockPairCutEdges, Finset.mem_filter, hP_i, hP_j, and_iff_right he]
  have hcutP' : e ∈ blockPairCutEdges H Vi' Vj' ↔
      i ∈ connectedBlocks H P' e ∧ j ∈ connectedBlocks H P' e := by
    rw [blockPairCutEdges, Finset.mem_filter, hP'_i, hP'_j, and_iff_right he]
  simp only [hyperedgeConnectivity_eq_card, hcutP, hcutP']
  dsimp only [P', rest] at hcP hcP' hEither ⊢
  by_cases hi : i ∈ connectedBlocks H P e <;> by_cases hj : j ∈ connectedBlocks H P e <;>
    by_cases hi' : i ∈ connectedBlocks H (refineBlockPair P i j Vi' Vj') e <;>
    by_cases hj' : j ∈ connectedBlocks H (refineBlockPair P i j Vi' Vj') e <;>
    simp only [hi, hj, hi', hj', ↓reduceIte, and_true, and_false, or_true, or_false,
      iff_false, iff_true, not_true_eq_false] at hcP hcP' hEither ⊢ <;>
    omega

/-- **Block-pair refinement connectivity identity (`main.tex:278`)**:
refining a block pair `(P i, P j)` (`i ≠ j`) by `(Vi', Vj')` changes the global `k`-way
connectivity metric by the exact difference between the old and new pairwise cut weights. -/
theorem connectivityMetric_sub_refineBlockPair [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ}
    (ω : E → ℕ) {P : Fin k → Finset V} {i j : Fin k} (hij : i ≠ j)
    {Vi' Vj' : Finset V} (hUnion : Vi' ∪ Vj' = P i ∪ P j) :
    (connectivityMetric H ω P : ℤ) -
        (connectivityMetric H ω (refineBlockPair P i j Vi' Vj') : ℤ) =
      (blockPairCutVal H ω (P i) (P j) : ℤ) - (blockPairCutVal H ω Vi' Vj' : ℤ) := by
  classical
  have hsum_cut : ∀ A B : Finset V,
      (blockPairCutVal H ω A B : ℤ) =
        ∑ e ∈ H.edges, (ω e : ℤ) * (if e ∈ blockPairCutEdges H A B then 1 else 0) := fun A B ↦ by
    rw [blockPairCutVal, Nat.cast_sum]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1
    ext e
    simp only [Finset.mem_filter, blockPairCutEdges]
    tauto
  rw [connectivityMetric_eq_sum, connectivityMetric_eq_sum, Nat.cast_sum, Nat.cast_sum,
    ← Finset.sum_sub_distrib, hsum_cut (P i) (P j), hsum_cut Vi' Vj', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  push_cast
  rw [← mul_sub, ← mul_sub, hyperedgeConnectivity_diff_refineBlockPair hij hUnion he]

/-- **Connectivity decrease equals remaining original cut minus max flow (`main.tex:277-278`)**:
for a block pair `(P i, P j)` (`i ≠ j`) of a `k`-way partition `P`, let `H_sub = H[P i ∪ P j]` and
`H_flow` be obtained from `H_sub` by removing hyperedges with pins in both `S ⊆ P i` and
`T ⊆ P j`. If `(Vi', Vj')` is induced by a minimum `(S, T)`-terminal cut `Vi'` of `H_flow` and `f`
is a maximum `S`-`T` flow in the Lawler network of `H_flow`, then the decrease in global `k`-way
connectivity equals `H_flow.cutVal ω (P i) - f.val`. -/
theorem connectivity_decrease_eq_remainingOrigCut_sub_flow [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (ω : E → ℕ) {k : ℕ} {P : Fin k → Finset V} (hP : H.IsKPartition P)
    {i j : Fin k} (hij : i ≠ j) {S T Vi' Vj' : Finset V}
    (hSPi : S ⊆ P i) (hTPj : T ⊆ P j)
    (hDisj' : Disjoint Vi' Vj') (hUnion : Vi' ∪ Vj' = P i ∪ P j)
    (hHflow :
      let Hsub := restrictHypergraph H (P i ∪ P j)
      let Hflow := Hsub.deleteEdges (bothTerminalEdges Hsub S T)
      Hflow.IsMinTerminalCut (fun e ↦ (ω e : ℤ)) S T Vi')
    (f :
      let Hsub := restrictHypergraph H (P i ∪ P j)
      let Hflow := Hsub.deleteEdges (bothTerminalEdges Hsub S T)
      TauCeti.SetFlow (lawlerCap Hflow ω) (lawlerVertSet Hflow S) (lawlerVertSet Hflow T))
    (hf : f.IsMaximum) :
    let Hsub := restrictHypergraph H (P i ∪ P j)
    let Hflow := Hsub.deleteEdges (bothTerminalEdges Hsub S T)
    (connectivityMetric H ω P : ℤ) -
        (connectivityMetric H ω (refineBlockPair P i j Vi' Vj') : ℤ) =
      Hflow.cutVal (fun e ↦ (ω e : ℤ)) (P i) - f.val := by
  intro Hsub Hflow
  have hU_sub : P i ∪ P j ⊆ H.verts := Finset.union_subset (hP.subset_verts i) (hP.subset_verts j)
  have hHsub_verts : Hsub.verts = P i ∪ P j := by
    rw [restrictHypergraph_verts]
    exact Finset.inter_eq_right.mpr hU_sub
  have hS_verts : S ⊆ Hsub.verts := hHsub_verts ▸ hSPi.trans Finset.subset_union_left
  have hST : Disjoint S T := (hP.2.1 hij).mono hSPi hTPj
  have hPi_term : Hsub.IsTerminalCut S T (P i) :=
    ⟨hHsub_verts ▸ Finset.subset_union_left, hSPi, (hP.2.1 hij).mono_right hTPj⟩
  have hVi'_term : Hsub.IsTerminalCut S T Vi' := by
    have hvsub : Vi' ⊆ Hsub.verts := by
      have h := hHflow.1.1
      rwa [MultiHypergraph.deleteEdges_verts] at h
    exact ⟨hvsub, hHflow.1.2.1, hHflow.1.2.2⟩
  have hcut_eq : ∀ A B : Finset V, Disjoint A B → A ∪ B = P i ∪ P j →
      (blockPairCutVal H ω A B : ℤ) = Hsub.cutVal (fun e ↦ (ω e : ℤ)) A := fun A B hAB hABU ↦ by
    have hE : blockPairCutEdges H A B = Hsub.cutEdges A := by
      ext e
      simp only [blockPairCutEdges, Finset.mem_filter, MultiHypergraph.mem_cutEdges_iff,
        Hsub, restrictHypergraph_edges, restrictHypergraph_inc, Finset.mem_inter]
      constructor
      · rintro ⟨he, ⟨u, hu, huA⟩, ⟨v, hv, hvB⟩⟩
        refine ⟨he, ⟨u, ⟨hu, hABU ▸ Finset.mem_union_left B huA⟩, huA⟩,
          ⟨v, ⟨hv, hABU ▸ Finset.mem_union_right A hvB⟩, Finset.disjoint_right.mp hAB hvB⟩⟩
      · rintro ⟨he, ⟨u, ⟨hu, _⟩, huA⟩, ⟨v, ⟨hv, hvU⟩, hvA⟩⟩
        have hvB : v ∈ B := (Finset.mem_union.mp (hABU.symm ▸ hvU)).resolve_left hvA
        exact ⟨he, ⟨u, hu, huA⟩, ⟨v, hv, hvB⟩⟩
    rw [blockPairCutVal, MultiHypergraph.cutVal_def, hE, Nat.cast_sum]
  have hval_f : f.val = Hflow.cutVal (fun e ↦ (ω e : ℤ)) Vi' := by
    have hS_flow : S ⊆ Hflow.verts := by
      simpa [Hflow, MultiHypergraph.deleteEdges_verts] using hS_verts
    obtain ⟨f₀, A₀, hf₀, hminA₀, hval₀⟩ := lawler_maxFlow_eq_hypergraph_minCut Hflow ω hS_flow hST
    have hfeq : f.val = f₀.val :=
      le_antisymm (TauCeti.SetFlow.isMaximum_iff.mp hf₀ f)
        (TauCeti.SetFlow.isMaximum_iff.mp hf f₀)
    rw [hfeq, hval₀, hminA₀.val_eq hHflow]
  rw [connectivityMetric_sub_refineBlockPair ω hij hUnion,
    hcut_eq (P i) (P j) (hP.2.1 hij) rfl, hcut_eq Vi' Vj' hDisj' hUnion,
    cutVal_deleteEdges_bothTerminalEdges (H := Hsub) (fun e ↦ (ω e : ℤ)) hPi_term,
    cutVal_deleteEdges_bothTerminalEdges (H := Hsub) (fun e ↦ (ω e : ℤ)) hVi'_term,
    hval_f]
  dsimp only [Hflow]
  omega

end MultilevelRefinement

/-! ### Section 3.3: Residual SCCs and Keep-Piercing Minimum-Cut Sweeps (`main.tex:296-306`) -/

section KeepPiercing

universe u v w

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ x y, Fintype (Q x y)]
variable [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Two vertices lie in the same *strongly connected component (SCC)* of the residual network of
`f` if each is positively reachable from the other (`main.tex:299`). -/
def InSameResidualSCC {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (f : TauCeti.SetFlow cap S T) (u v : V) : Prop :=
  TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) u v ∧
  TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) v u

/-- **Picard–Queyranne SCC invariance (`main.tex:299`)**:
all vertices in the same strongly connected component of the residual network belong to the same
side of every minimum `S`-`T` cut. -/
theorem minCut_mem_iff_of_inSameResidualSCC {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {A : Finset V}
    (hA : TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A)
    {u v : V} (hscc : InSameResidualSCC f u v) :
    u ∈ A ↔ v ∈ A := by
  have hclosed := ((isMinimum_cut_iff_residualClosed hST hf).mp hA).2
  exact ⟨fun hu ↦ hclosed u hu v hscc.1, fun hv ↦ hclosed v hv u hscc.2⟩

/-- **Topological-prefix minimum-cut sweep (`main.tex:300-301`)**:
any vertex set `A` satisfying `S_r ⊆ A`, `Disjoint A T_r`, and closure under positive residual
reachability (such as any prefix of a reverse topological ordering of the SCC DAG) is a minimum
`S`-`T` cut of capacity `f.val`. -/
theorem isMinCut_of_between_cutsides_residualClosed {cap : TauCeti.Assignment Q K}
    {S T : Finset V} (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {A : Finset V} (hSr : sourceReachable f ⊆ A) (hTr : Disjoint A (targetReachable f))
    (hclosed : ∀ u ∈ A, ∀ v,
      TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) u v → v ∈ A) :
    TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A ∧
      TauCeti.arrowSum cap A Aᶜ = f.val := by
  have hmin :
      TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T A := by
    rw [isMinimum_cut_iff_residualClosed hST hf]
    exact ⟨TauCeti.TerminalCut.isAdmissible_iff.mpr
      ⟨(subset_sourceReachable f).trans hSr, hTr.mono_right (subset_targetReachable f)⟩, hclosed⟩
  exact ⟨hmin, ((isMinimum_cut_iff_val_eq hST hf).mp hmin).2.symm⟩

/-- **Keep-piercing sweep correctness (`main.tex:304-306`)**:
when piercing `S_r` with a vertex `p ∉ S_r ∪ T_r` (avoiding augmenting paths):
1. `f` remains a maximum flow on `(insert p S_r, T)` of identical value `f.val`;
2. the new source-side cut `S'_r` is strictly larger than `S_r` and disjoint from `T_r`; and
3. `S'_r` is still a minimum `S`-`T` cut of the *original* `(S, T)` problem (identical cut weight).
-/
theorem keepPiercing_preserves_minCut {cap : TauCeti.Assignment Q K} {S T : Finset V}
    (hST : Disjoint S T) {f : TauCeti.SetFlow cap S T} (hf : f.IsMaximum)
    {p : V} (hpSr : p ∉ sourceReachable f) (hpTr : p ∉ targetReachable f) :
    let hpT : p ∉ T := fun h ↦ hpTr (subset_targetReachable f h)
    let hDisj : Disjoint (insert p (sourceReachable f)) T :=
      Finset.disjoint_insert_left.mpr ⟨hpT,
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf).mono_right
          (subset_targetReachable f)⟩
    let f' := expandTerminals f
      ((subset_sourceReachable f).trans (Finset.subset_insert p _)) Finset.Subset.rfl hDisj
    f'.IsMaximum ∧
      f'.val = f.val ∧
      sourceReachable f ⊂ sourceReachable f' ∧
      Disjoint (sourceReachable f') (targetReachable f) ∧
      TauCeti.TerminalCut.IsMinimum (fun X : Finset V ↦ TauCeti.arrowSum cap X Xᶜ) S T
        (sourceReachable f') ∧
      TauCeti.arrowSum cap (sourceReachable f') (sourceReachable f')ᶜ = f.val := by
  intro hpT hDisj f'
  have hf' : f'.IsMaximum := (pierceSource_isMaximum_iff hST hf hpT).mpr hpTr
  have hval' : f'.val = f.val := val_expandTerminals f _ _ hDisj
  have hssub : sourceReachable f ⊂ sourceReachable f' := pierceSource_strict_ssubset f hpSr f'
  have hdisjTr : Disjoint (sourceReachable f') (targetReachable f) := by
    rw [Finset.disjoint_left]
    intro v hvS' hvTr
    rcases (mem_sourceReachable_pierceSource_iff hST hf hpT v).mp hvS' with hvSr | hpv
    · exact Finset.disjoint_left.mp
        (disjoint_sourceReachable_targetReachable_of_isMaximum hST hf) hvSr hvTr
    · exact hpTr (mem_targetReachable_of_positiveReachable f hvTr hpv)
  have hclosed : ∀ u ∈ sourceReachable f', ∀ v,
      TauCeti.PositiveReachable (TauCeti.residualCapacity 0 cap f.toFun) u v →
      v ∈ sourceReachable f' := fun u hu v huv ↦
    mem_sourceReachable_of_positiveReachable f' hu huv
  obtain ⟨hmin, hcapEq⟩ := isMinCut_of_between_cutsides_residualClosed hST hf hssub.subset hdisjTr
    hclosed
  exact ⟨hf', hval', hssub, hdisjTr, hmin, hcapEq⟩

end KeepPiercing

end Papers.arxiv_2003_12110
