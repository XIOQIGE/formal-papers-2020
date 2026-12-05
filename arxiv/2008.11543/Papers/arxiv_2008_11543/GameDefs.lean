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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extensive-Form Tree Search Game, Value Functions, and Bellman Recurrences

This module formalizes, under standard Lean axioms, the extensive-form two-player search game on a
simple graph `T` (specializing to finite trees `hT : T.IsTree`), its strategic and uniform-random
play regimes, isomorphism invariance, Bellman recurrences, leaf-move reductions, and pure-strategy
equilibrium and optimality theorems.

## Main declarations

- `Papers.arxiv_2008_11543.Strategy`, `Papers.arxiv_2008_11543.targetCompFinset`,
  `Papers.arxiv_2008_11543.targetCompUnivIsoToSimpleGraph`: strategies and candidate restriction.
- `Papers.arxiv_2008_11543.optOptWinProb`, `Papers.arxiv_2008_11543.optOptMoveWinProb`,
  `Papers.arxiv_2008_11543.strategyWins`, `Papers.arxiv_2008_11543.optOptStrategyWinProb`,
  `Papers.arxiv_2008_11543.exists_saddlePoint_optOpt`: optimal-versus-optimal values and
  pure-strategy saddle-point equilibrium.
- `Papers.arxiv_2008_11543.optRandFirstWinProb`, `Papers.arxiv_2008_11543.optRandSecondWinProb`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb`,
  `Papers.arxiv_2008_11543.optRandSecondMoveWinProb`,
  `Papers.arxiv_2008_11543.optRandStrategyTargetProb`,
  `Papers.arxiv_2008_11543.optRandFirstStrategyWinProb`,
  `Papers.arxiv_2008_11543.optRandSecondStrategyWinProb`,
  `Papers.arxiv_2008_11543.exists_optimalStrategy_optRand`: optimal-versus-random values and
  universal optimal deterministic strategy.
- `Papers.arxiv_2008_11543.fixedTargetRandWinProb`, `Papers.arxiv_2008_11543.randRandWinProb`,
  `Papers.arxiv_2008_11543.randRandMoveWinProb`,
  `Papers.arxiv_2008_11543.fixedTargetRandWinProb_eq`,
  `Papers.arxiv_2008_11543.fixedTargetRandWinProb_eq_compl`,
  `Papers.arxiv_2008_11543.randRandWinProb_eq_avg_fixedTarget`: all-random and fixed-target
  values, Bellman recurrences, and uniform-target averaging identity.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`), Sections 1, 3, 4, 5,
and 6.4 (lines 58–83, 532–637, 1362–1389, 1956–1966).
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Extensive-Form Game States, Candidate Restriction, and Strategies -/

/-- A history-dependent deterministic strategy on vertex type `V`, mapping the list of previously
guessed vertices and the current nonempty finset `U` of remaining candidate vertices to a vertex in
`U`. -/
@[expose] def Strategy (V : Type*) : Type _ :=
  List V → (U : Finset V) → U.Nonempty → {v : V // v ∈ U}

/-- Definitional unfolding of `Strategy`. -/
theorem Strategy_def (V : Type*) :
    Strategy V = (List V → (U : Finset V) → U.Nonempty → {v : V // v ∈ U}) := rfl

/-- Given a graph `T`, candidate finset `U`, guessed vertex `v`, and hidden target `t`,
`targetCompFinset T U v t` is the connected component of `T.induce ((U : Set V) \ {v})` containing
`t`, mapped back to `Finset V` (and `∅` if `t ∉ (U : Set V) \ {v}`). -/
noncomputable def targetCompFinset {V : Type*} (T : SimpleGraph V) (U : Finset V) (v t : V) :
    Finset V := by
  classical
  exact U.filter fun w ↦ ∃ (ht : t ∈ (U : Set V) \ {v}) (hw : w ∈ (U : Set V) \ {v}),
    (T.induce ((U : Set V) \ {v})).Reachable ⟨t, ht⟩ ⟨w, hw⟩

/-- Characterization of membership in `targetCompFinset T U v t`. -/
@[simp, grind =]
theorem mem_targetCompFinset_iff {V : Type*} (T : SimpleGraph V) (U : Finset V) (v t w : V) :
    w ∈ targetCompFinset T U v t ↔
      ∃ (ht : t ∈ (U : Set V) \ {v}) (hw : w ∈ (U : Set V) \ {v}),
        (T.induce ((U : Set V) \ {v})).Reachable ⟨t, ht⟩ ⟨w, hw⟩ := by
  classical
  simp only [targetCompFinset, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨ht, hw, hr⟩ ↦ ⟨hw.1, ht, hw, hr⟩⟩

/-- Explicit filter characterization of `targetCompFinset`. -/
theorem targetCompFinset_def {V : Type*} (T : SimpleGraph V) (U : Finset V) (v t : V) :
    targetCompFinset T U v t =
      @Finset.filter V (fun w ↦ ∃ (ht : t ∈ (U : Set V) \ {v}) (hw : w ∈ (U : Set V) \ {v}),
        (T.induce ((U : Set V) \ {v})).Reachable ⟨t, ht⟩ ⟨w, hw⟩)
        (fun _ ↦ Classical.propDecidable _) U := by
  ext w; simp only [mem_targetCompFinset_iff, Finset.mem_filter]
  exact ⟨fun ⟨ht, hw, hr⟩ ↦ ⟨hw.1, ht, hw, hr⟩, fun ⟨_, h⟩ ↦ h⟩

/-- When `t ∈ U` and `v ≠ t`, the target `t` remains in `targetCompFinset T U v t`. -/
theorem self_mem_targetCompFinset {V : Type*} (T : SimpleGraph V) {U : Finset V} {v t : V}
    (htU : t ∈ U) (hvt : v ≠ t) : t ∈ targetCompFinset T U v t :=
  (mem_targetCompFinset_iff T U v t t).mpr ⟨⟨htU, hvt.symm⟩, ⟨htU, hvt.symm⟩, .rfl⟩

/-- When `t ∈ U` and `v ≠ t`, `targetCompFinset T U v t` is nonempty. -/
theorem targetCompFinset_nonempty {V : Type*} (T : SimpleGraph V) {U : Finset V} {v t : V}
    (htU : t ∈ U) (hvt : v ≠ t) : (targetCompFinset T U v t).Nonempty :=
  ⟨t, self_mem_targetCompFinset T htU hvt⟩

/-- Every vertex in `targetCompFinset T U v t` belongs to `U`. -/
theorem targetCompFinset_subset {V : Type*} (T : SimpleGraph V) (U : Finset V) (v t : V) :
    targetCompFinset T U v t ⊆ U := fun _ hw ↦
  let ⟨_, hw', _⟩ := (mem_targetCompFinset_iff T U v t _).mp hw; hw'.1

/-- The guessed vertex `v` is never in `targetCompFinset T U v t`. -/
theorem notMem_targetCompFinset_self {V : Type*} (T : SimpleGraph V) (U : Finset V) (v t : V) :
    v ∉ targetCompFinset T U v t := fun hv ↦
  let ⟨_, hw, _⟩ := (mem_targetCompFinset_iff T U v t v).mp hv; hw.2 rfl

/-- `targetCompFinset T U v t` is contained in `U.erase v`. -/
theorem targetCompFinset_subset_erase {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (U : Finset V) (v t : V) : targetCompFinset T U v t ⊆ U.erase v := fun _ hw ↦ by
  obtain ⟨_, ⟨hwU, hwv⟩, _⟩ := (mem_targetCompFinset_iff T U v t _).mp hw
  exact Finset.mem_erase.mpr ⟨hwv, hwU⟩

/-- Guessing any `v ∈ U` strictly decreases the candidate finset size. -/
theorem card_targetCompFinset_lt {V : Type*} (T : SimpleGraph V) {U : Finset V} {v : V}
    (hv : v ∈ U) (t : V) : (targetCompFinset T U v t).card < U.card := by
  classical
  exact (Finset.card_le_card (targetCompFinset_subset_erase T U v t)).trans_lt
    (Finset.card_erase_lt_of_mem hv)

/-! ### 2. Connected-Component Decomposition of Candidate Subsets -/

private noncomputable def subCompFinset {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) : Finset V := by
  classical exact U.filter fun w ↦
    ∃ hw : w ∈ (U : Set V) \ {v}, (T.induce ((U : Set V) \ {v})).connectedComponentMk ⟨w, hw⟩ = C

private lemma mem_subCompFinset_iff {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) (w : V) :
    w ∈ subCompFinset T U v C ↔ ∃ hw : w ∈ (U : Set V) \ {v},
      (T.induce ((U : Set V) \ {v})).connectedComponentMk ⟨w, hw⟩ = C := by
  classical
  simp only [subCompFinset, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hw, hC⟩ ↦ ⟨hw.1, hw, hC⟩⟩

private lemma targetCompFinset_eq_subCompFinset {V : Type*} (T : SimpleGraph V) (U : Finset V)
    (v t : V) (ht : t ∈ (U : Set V) \ {v}) : targetCompFinset T U v t =
      subCompFinset T U v ((T.induce ((U : Set V) \ {v})).connectedComponentMk ⟨t, ht⟩) := by
  ext w; rw [mem_targetCompFinset_iff, mem_subCompFinset_iff]
  exact ⟨fun ⟨_, hw, hr⟩ ↦ ⟨hw, SimpleGraph.ConnectedComponent.eq.mpr hr.symm⟩,
    fun ⟨hw, hC⟩ ↦ ⟨ht, hw, (SimpleGraph.ConnectedComponent.eq.mp hC).symm⟩⟩

private lemma subCompFinset_nonempty {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) :
    (subCompFinset T U v C).Nonempty :=
  let ⟨⟨w, hw⟩, hwC⟩ := C.nonempty_supp; ⟨w, (mem_subCompFinset_iff T U v C w).mpr ⟨hw, hwC⟩⟩

private lemma card_subCompFinset_lt {V : Type*} (T : SimpleGraph V) {U : Finset V} {v : V}
    (hv : v ∈ U) (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) :
    (subCompFinset T U v C).card < U.card :=
  C.ind fun ⟨t, ht⟩ ↦ targetCompFinset_eq_subCompFinset T U v t ht ▸ card_targetCompFinset_lt T hv t

private noncomputable def subCompEquiv {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) :
    ↥(subCompFinset T U v C : Set V) ≃ C where
  toFun x := ⟨⟨x.1, ((mem_subCompFinset_iff T U v C x.1).mp x.2).choose⟩,
    ((mem_subCompFinset_iff T U v C x.1).mp x.2).choose_spec⟩
  invFun y := ⟨y.1.1, (mem_subCompFinset_iff T U v C y.1.1).mpr ⟨y.1.2, y.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)

private noncomputable def subCompIso {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) :
    T.induce (subCompFinset T U v C : Set V) ≃g C.toSimpleGraph := ⟨subCompEquiv T U v C, Iff.rfl⟩

private lemma card_subCompFinset_eq_natCard {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) :
    (subCompFinset T U v C).card = Nat.card C := by
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr (subCompEquiv T U v C)

private lemma natCard_mul_div_subComp {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) (x : ℝ) :
    (Nat.card C : ℝ) * (x / ((subCompFinset T U v C).card : ℝ)) = x := by
  have hc : (Nat.card C : ℝ) = (subCompFinset T U v C).card := by
    exact_mod_cast (card_subCompFinset_eq_natCard T U v C).symm
  rw [hc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (subCompFinset_nonempty T U v C).card_pos.ne')]

private lemma sum_candidates_eq_add_tsum_subComp {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {U : Finset V} {v : V} (hv : v ∈ U) (c : ℝ) (g : Finset V → V → ℝ) :
    (∑ t ∈ U, if v = t then c else g (targetCompFinset T U v t) t) =
      c + ∑' C : (T.induce ((U : Set V) \ {v})).ConnectedComponent,
        ∑ t ∈ subCompFinset T U v C, g (subCompFinset T U v C) t := by
  classical
  let H := T.induce ((U : Set V) \ {v})
  have _ : Finite ↥((U : Set V) \ {v}) := (U.finite_toSet.sdiff).to_subtype
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  rw [← Finset.add_sum_erase U (fun t ↦ if v = t then c else g (targetCompFinset T U v t) t) hv]
  simp only [↓reduceIte]; congr 1
  rw [Finset.sum_congr rfl (fun t ht ↦ by simp [(Finset.mem_erase.mp ht).1.symm] :
    ∀ t ∈ U.erase v, (if v = t then c else g (targetCompFinset T U v t) t) =
      g (targetCompFinset T U v t) t),
    tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  have hdisj : ((Finset.univ : Finset H.ConnectedComponent) : Set H.ConnectedComponent)
      |>.PairwiseDisjoint (subCompFinset T U v) := fun C₁ _ C₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne (((mem_subCompFinset_iff T U v C₁ w).mp hw₁).choose_spec.symm.trans
        ((mem_subCompFinset_iff T U v C₂ w).mp hw₂).choose_spec)
  have hbiU : Finset.univ.biUnion (subCompFinset T U v) = U.erase v := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_subCompFinset_iff,
      Finset.mem_erase]
    exact ⟨fun ⟨_, ⟨hwU, hwv⟩, _⟩ ↦ ⟨hwv, hwU⟩,
      fun ⟨hwv, hwU⟩ ↦ ⟨H.connectedComponentMk ⟨w, hwU, hwv⟩, ⟨hwU, hwv⟩, rfl⟩⟩
  rw [← hbiU, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨htS, rfl⟩ := (mem_subCompFinset_iff T U v C t).mp ht
  rw [targetCompFinset_eq_subCompFinset T U v t htS]

private lemma sum_candidates_const_eq_add_tsum_subComp {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) {U : Finset V} {v : V} (hv : v ∈ U) (c : ℝ) (f : Finset V → ℝ) :
    (∑ t ∈ U, if v = t then c else f (targetCompFinset T U v t)) =
      c + ∑' C : (T.induce ((U : Set V) \ {v})).ConnectedComponent,
        (Nat.card C : ℝ) * f (subCompFinset T U v C) := by
  rw [sum_candidates_eq_add_tsum_subComp T hv c (fun W _ ↦ f W)]; congr 1
  exact tsum_congr fun C ↦ by rw [Finset.sum_const, nsmul_eq_mul, card_subCompFinset_eq_natCard]

private def univDiffIsoCompl {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    T.induce (((Finset.univ : Finset V) : Set V) \ {v}) ≃g T.induce ({v}ᶜ : Set V) :=
  ⟨⟨fun x ↦ ⟨x.1, x.2.2⟩, fun y ↦ ⟨y.1, Finset.mem_univ y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Iff.rfl⟩

private def toSimpleGraphIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) (C : G₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph :=
  ⟨C.isoEquivSupp φ, φ.map_rel_iff⟩

/-- Canonical graph isomorphism between `T.induce (targetCompFinset T Finset.univ v t)` (for
`v ≠ t`) and the connected component of `t` in `T.induce {v}ᶜ`. -/
noncomputable def targetCompUnivIsoToSimpleGraph {V : Type*} [Fintype V] (T : SimpleGraph V)
    {v t : V} (hvt : v ≠ t) :
    T.induce (targetCompFinset T Finset.univ v t : Set V) ≃g
      ((T.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨t, hvt.symm⟩).toSimpleGraph where
  toEquiv :=
    { toFun := fun x ↦ ⟨⟨x.1, fun h ↦
          notMem_targetCompFinset_self T Finset.univ v t (by have hx := x.2; rwa [h] at hx)⟩,
        by obtain ⟨_, _, ⟨p⟩⟩ := (mem_targetCompFinset_iff T Finset.univ v t x.1).mp x.2
           exact SimpleGraph.ConnectedComponent.eq.mpr
             (p.map (univDiffIsoCompl T v).toHom).reachable.symm⟩
      invFun := fun y ↦ ⟨y.1.1, by
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp y.2.symm
        exact (mem_targetCompFinset_iff T Finset.univ v t y.1.1).mpr
          ⟨⟨Finset.mem_univ t, hvt.symm⟩, ⟨Finset.mem_univ y.1.1, y.1.2⟩,
            (p.map (univDiffIsoCompl T v).symm.toHom).reachable⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  map_rel_iff' := Iff.rfl

/-- `targetCompUnivIsoToSimpleGraph T hvt` maps the target `t` to `⟨⟨t, hvt.symm⟩, rfl⟩`. -/
theorem targetCompUnivIsoToSimpleGraph_target {V : Type*} [Fintype V] (T : SimpleGraph V)
    {v t : V} (hvt : v ≠ t) :
    targetCompUnivIsoToSimpleGraph T hvt
      ⟨t, self_mem_targetCompFinset T (Finset.mem_univ t) hvt⟩ = ⟨⟨t, hvt.symm⟩, rfl⟩ := by rfl

/-! ### 3. Subset Value Recursions and Typeclass-Free Graph Value Functions -/

private noncomputable def evalGraph {V : Type*} (F : Finset V → ℝ) : ℝ := by
  classical exact if h : Finite V then let _ := Fintype.ofFinite V; F Finset.univ else 0

private lemma evalGraph_eq {V : Type*} [Fintype V] (F : Finset V → ℝ) :
    evalGraph F = F Finset.univ := by
  rw [evalGraph, dite_eq_left_of_eq_true (eq_true (Finite.of_fintype V))]
  exact congrArg F (congrArg (@Finset.univ V) (Subsingleton.elim _ _))

private lemma evalGraph_of_infinite {V : Type*} (h : ¬Finite V) (F : Finset V → ℝ) :
    evalGraph F = 0 := by simp [evalGraph, h]

private def induceUnivIso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (e : T₁ ≃g T₂) :
    T₁.induce ((Finset.univ : Finset V₁) : Set V₁) ≃g
      T₂.induce ((Finset.univ : Finset V₂) : Set V₂) :=
  ⟨⟨fun x ↦ ⟨e x.1, Finset.mem_univ _⟩, fun y ↦ ⟨e.symm y.1, Finset.mem_univ _⟩,
    fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
    fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩, e.map_rel_iff⟩

private lemma evalGraph_congr_iso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (F₁ : Finset V₁ → ℝ) (F₂ : Finset V₂ → ℝ)
    (h : ∀ [Fintype V₁] [Fintype V₂], F₁ Finset.univ = F₂ Finset.univ) :
    evalGraph F₁ = evalGraph F₂ := by
  by_cases h₁ : Finite V₁
  · have _ : Finite V₂ := Finite.of_equiv V₁ e.toEquiv
    let _ := Fintype.ofFinite V₁; let _ := Fintype.ofFinite V₂
    rw [evalGraph_eq, evalGraph_eq]; exact h
  · rw [evalGraph_of_infinite h₁,
      evalGraph_of_infinite (fun h₂ ↦ h₁ (Finite.of_equiv V₂ e.toEquiv.symm))]

private lemma evalGraph_bounds {V : Type*} (F : Finset V → ℝ)
    (hb : ∀ [Fintype V], 0 ≤ F Finset.univ ∧ F Finset.univ ≤ 1) :
    0 ≤ evalGraph F ∧ evalGraph F ≤ 1 := by
  by_cases h : Finite V
  · let _ := Fintype.ofFinite V; rw [evalGraph_eq]; exact hb
  · rw [evalGraph_of_infinite h]; exact ⟨le_rfl, zero_le_one⟩

private noncomputable def subsetMoveVal {V : Type*} (T : SimpleGraph V) (U : Finset V)
    (c : ℝ) (k : Finset V → ℝ) (v : V) : ℝ := by
  classical exact (∑ t ∈ U, if v = t then c else k (targetCompFinset T U v t)) / (U.card : ℝ)

private lemma subsetMoveVal_eq {V : Type*} [DecidableEq V] (T : SimpleGraph V) (U : Finset V)
    (c : ℝ) (k : Finset V → ℝ) (v : V) : subsetMoveVal T U c k v =
      (∑ t ∈ U, if v = t then c else k (targetCompFinset T U v t)) / (U.card : ℝ) := by
  rw [subsetMoveVal]; congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> rfl

private lemma sup'_attach_eq {V : Type*} {U : Finset V} (hU : U.Nonempty)
    (g : {v // v ∈ U} → ℝ) (f : V → ℝ) (hfg : ∀ x : {v // v ∈ U}, g x = f x.1) :
    U.attach.sup' hU.attach g = U.sup' hU f :=
  le_antisymm (Finset.sup'_le _ _ fun x _ ↦ (hfg x).trans_le (Finset.le_sup' f x.2))
    (Finset.sup'_le _ _ fun v hv ↦
      (hfg ⟨v, hv⟩).symm.trans_le (Finset.le_sup' g (Finset.mem_attach U ⟨v, hv⟩)))

private noncomputable def optOptSubsetAux {V : Type*} (T : SimpleGraph V) (U : Finset V) : ℝ := by
  classical exact if hU : U.Nonempty then U.attach.sup' hU.attach fun ⟨v, hv⟩ ↦
    (∑ t ∈ U, if v = t then (1 : ℝ) else 1 - optOptSubsetAux T (targetCompFinset T U v t)) /
      (U.card : ℝ) else 0
termination_by U.card
decreasing_by exact card_targetCompFinset_lt T hv t

private lemma optOptSubsetAux_empty {V : Type*} (T : SimpleGraph V) :
    optOptSubsetAux T ∅ = 0 := by rw [optOptSubsetAux]; simp

private lemma optOptSubsetAux_eq_sup' {V : Type*} (T : SimpleGraph V) {U : Finset V}
    (hU : U.Nonempty) :
    optOptSubsetAux T U = U.sup' hU (subsetMoveVal T U 1 (1 - optOptSubsetAux T ·)) := by
  classical
  rw [optOptSubsetAux]; simp only [hU, ↓reduceDIte]
  exact sup'_attach_eq hU _ _ fun x ↦ (subsetMoveVal_eq T U 1 (1 - optOptSubsetAux T ·) x.1).symm

private noncomputable def optRandSubsetAux {V : Type*} (T : SimpleGraph V)
    (U : Finset V) (first : Bool) : ℝ := by
  classical exact if hU : U.Nonempty then match first with
    | true => U.attach.sup' hU.attach fun ⟨v, hv⟩ ↦ (∑ t ∈ U, if v = t then (1 : ℝ)
        else optRandSubsetAux T (targetCompFinset T U v t) false) / (U.card : ℝ)
    | false => (∑ v ∈ U.attach, (∑ t ∈ U, if v.1 = t then (0 : ℝ)
        else optRandSubsetAux T (targetCompFinset T U v.1 t) true) / (U.card : ℝ)) / (U.card : ℝ)
  else 0
termination_by U.card
decreasing_by
  · exact card_targetCompFinset_lt T hv t
  · exact card_targetCompFinset_lt T v.2 t

private lemma optRandSubsetAux_empty {V : Type*} (T : SimpleGraph V) (b : Bool) :
    optRandSubsetAux T ∅ b = 0 := by rw [optRandSubsetAux]; simp

private lemma optRandSubsetAux_true_eq_sup' {V : Type*} (T : SimpleGraph V) {U : Finset V}
    (hU : U.Nonempty) :
    optRandSubsetAux T U true = U.sup' hU (subsetMoveVal T U 1 (optRandSubsetAux T · false)) := by
  classical
  rw [optRandSubsetAux]; simp only [hU, ↓reduceDIte]
  exact sup'_attach_eq hU _ _ fun x ↦
    (subsetMoveVal_eq T U 1 (optRandSubsetAux T · false) x.1).symm

private lemma optRandSubsetAux_false_eq_avg {V : Type*} (T : SimpleGraph V) (U : Finset V) :
    optRandSubsetAux T U false =
      (∑ v ∈ U, subsetMoveVal T U 0 (optRandSubsetAux T · true) v) / (U.card : ℝ) := by
  classical
  rw [optRandSubsetAux]; by_cases hU : U.Nonempty
  · simp only [hU, ↓reduceDIte, ← Finset.sum_attach U (subsetMoveVal T U 0 _)]; congr 1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]; simp

private noncomputable def fixedTargetRandSubsetAux {V : Type*} (T : SimpleGraph V)
    (U : Finset V) (t : V) : ℝ := by
  classical exact if ht : t ∈ U then (∑ v ∈ U.attach, if v.1 = t then (1 : ℝ)
    else 1 - fixedTargetRandSubsetAux T (targetCompFinset T U v.1 t) t) / (U.card : ℝ) else 0
termination_by U.card
decreasing_by exact card_targetCompFinset_lt T v.2 t

private lemma fixedTargetRandSubsetAux_of_mem {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    {U : Finset V} {t : V} (ht : t ∈ U) :
    fixedTargetRandSubsetAux T U t = (∑ v ∈ U, if v = t then (1 : ℝ)
      else 1 - fixedTargetRandSubsetAux T (targetCompFinset T U v t) t) / (U.card : ℝ) := by
  rw [fixedTargetRandSubsetAux]; simp only [ht, ↓reduceDIte]; congr 1
  rw [← Finset.sum_attach U (fun v ↦ if v = t then (1 : ℝ)
    else 1 - fixedTargetRandSubsetAux T (targetCompFinset T U v t) t)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> rfl

private lemma fixedTargetRandSubsetAux_of_notMem {V : Type*} (T : SimpleGraph V)
    {U : Finset V} {t : V} (ht : t ∉ U) : fixedTargetRandSubsetAux T U t = 0 := by
  rw [fixedTargetRandSubsetAux]; simp [ht]

private noncomputable def randRandSubsetAux {V : Type*} (T : SimpleGraph V) (U : Finset V) : ℝ := by
  classical exact if hU : U.Nonempty then (∑ v ∈ U.attach, (∑ t ∈ U, if v.1 = t then (1 : ℝ)
    else 1 - randRandSubsetAux T (targetCompFinset T U v.1 t)) / (U.card : ℝ)) / (U.card : ℝ) else 0
termination_by U.card
decreasing_by exact card_targetCompFinset_lt T v.2 t

private lemma randRandSubsetAux_eq_avg {V : Type*} (T : SimpleGraph V) (U : Finset V) :
    randRandSubsetAux T U =
      (∑ v ∈ U, subsetMoveVal T U 1 (1 - randRandSubsetAux T ·) v) / (U.card : ℝ) := by
  classical
  rw [randRandSubsetAux]; by_cases hU : U.Nonempty
  · simp only [hU, ↓reduceDIte, ← Finset.sum_attach U (subsetMoveVal T U 1 _)]; congr 1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]; simp

/-- First-player win probability on `T` when both players play optimally (`0` on empty/infinite). -/
noncomputable def optOptWinProb {V : Type*} (T : SimpleGraph V) : ℝ := evalGraph (optOptSubsetAux T)

/-- First-player win probability on `T` under optimal play given initial guess `v`. -/
noncomputable def optOptMoveWinProb {V : Type*} (T : SimpleGraph V) (v : V) : ℝ :=
  evalGraph (subsetMoveVal T · 1 (1 - optOptSubsetAux T ·) v)

/-- Win probability of an optimal first player on `T` against a uniform-random opponent. -/
noncomputable def optRandFirstWinProb {V : Type*} (T : SimpleGraph V) : ℝ :=
  evalGraph (optRandSubsetAux T · true)

/-- Win probability of an optimal second player on `T` against a uniform-random opponent. -/
noncomputable def optRandSecondWinProb {V : Type*} (T : SimpleGraph V) : ℝ :=
  evalGraph (optRandSubsetAux T · false)

/-- Win probability of an optimal first player on `T` against a random opponent after guess `v`. -/
noncomputable def optRandFirstMoveWinProb {V : Type*} (T : SimpleGraph V) (v : V) : ℝ :=
  evalGraph (subsetMoveVal T · 1 (optRandSubsetAux T · false) v)

/-- Conditional win probability of an optimal second player on `T` after random guess `v`. -/
noncomputable def optRandSecondMoveWinProb {V : Type*} (T : SimpleGraph V) (v : V) : ℝ :=
  evalGraph (subsetMoveVal T · 0 (optRandSubsetAux T · true) v)

/-- First-player win probability on `T` when both players play randomly and target is `t`. -/
noncomputable def fixedTargetRandWinProb {V : Type*} (T : SimpleGraph V) (t : V) : ℝ :=
  evalGraph (fixedTargetRandSubsetAux T · t)

/-- First-player win probability on `T` when both players and target are uniform at random. -/
noncomputable def randRandWinProb {V : Type*} (T : SimpleGraph V) : ℝ :=
  evalGraph (randRandSubsetAux T)

/-- Conditional first-player win probability in the all-random game on `T` given first guess `v`. -/
noncomputable def randRandMoveWinProb {V : Type*} (T : SimpleGraph V) (v : V) : ℝ :=
  evalGraph (subsetMoveVal T · 1 (1 - randRandSubsetAux T ·) v)

/-! ### 4. Subset-Isomorphism Invariance and Graph-Isomorphism Invariance -/

private lemma mem_targetCompFinset_iso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {U₁ : Finset V₁} {U₂ : Finset V₂}
    (e : T₁.induce (U₁ : Set V₁) ≃g T₂.induce (U₂ : Set V₂)) (v t : ↥(U₁ : Set V₁))
    (z : ↥(targetCompFinset T₁ U₁ v.1 t.1 : Set V₁)) :
    (e ⟨z.1, targetCompFinset_subset T₁ U₁ v.1 t.1 z.2⟩).1 ∈
      targetCompFinset T₂ U₂ (e v).1 (e t).1 := by
  have heq : ∀ x y : ↥(U₁ : Set V₁), (e x).1 = (e y).1 ↔ x.1 = y.1 := fun x y ↦ by
    rw [← Subtype.ext_iff, e.injective.eq_iff, Subtype.ext_iff]
  obtain ⟨ht₁, hz₁, ⟨p⟩⟩ := (mem_targetCompFinset_iff T₁ U₁ v.1 t.1 z.1).mp z.2
  have ht₂ : (e t).1 ∈ (U₂ : Set V₂) \ {(e v).1} := ⟨(e t).2, fun h ↦ ht₁.2 ((heq t v).mp h)⟩
  have hz₂ : (e ⟨z.1, hz₁.1⟩).1 ∈ (U₂ : Set V₂) \ {(e v).1} :=
    ⟨(e ⟨z.1, hz₁.1⟩).2, fun h ↦ hz₁.2 ((heq ⟨z.1, hz₁.1⟩ v).mp h)⟩
  let φ : T₁.induce ((U₁ : Set V₁) \ {v.1}) →g T₂.induce ((U₂ : Set V₂) \ {(e v).1}) :=
    ⟨fun w ↦ ⟨(e ⟨w.1, w.2.1⟩).1, (e ⟨w.1, w.2.1⟩).2,
      fun h ↦ w.2.2 ((heq ⟨w.1, w.2.1⟩ v).mp h)⟩, fun hab ↦ e.map_rel_iff.mpr hab⟩
  exact (mem_targetCompFinset_iff T₂ U₂ (e v).1 (e t).1 _).mpr ⟨ht₂, hz₂, (p.map φ).reachable⟩

private noncomputable def targetCompSubsetIso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {U₁ : Finset V₁} {U₂ : Finset V₂}
    (e : T₁.induce (U₁ : Set V₁) ≃g T₂.induce (U₂ : Set V₂)) (v t : ↥(U₁ : Set V₁)) :
    T₁.induce (targetCompFinset T₁ U₁ v.1 t.1 : Set V₁) ≃g
      T₂.induce (targetCompFinset T₂ U₂ (e v).1 (e t).1 : Set V₂) where
  toEquiv :=
    { toFun := fun z ↦
        ⟨(e ⟨z.1, targetCompFinset_subset T₁ U₁ v.1 t.1 z.2⟩).1, mem_targetCompFinset_iso e v t z⟩
      invFun := fun w ↦
        ⟨(e.symm ⟨w.1, targetCompFinset_subset T₂ U₂ (e v).1 (e t).1 w.2⟩).1, by
          have hm := mem_targetCompFinset_iso e.symm (e v) (e t) w
          rwa [e.symm_apply_apply, e.symm_apply_apply] at hm⟩
      left_inv := fun z ↦ Subtype.ext (by
        change (e.symm (e ⟨z.1, targetCompFinset_subset T₁ U₁ v.1 t.1 z.2⟩)).1 = z.1
        rw [e.symm_apply_apply])
      right_inv := fun w ↦ Subtype.ext (by
        change (e (e.symm ⟨w.1, targetCompFinset_subset T₂ U₂ (e v).1 (e t).1 w.2⟩)).1 = w.1
        rw [e.apply_symm_apply]) }
  map_rel_iff' {a b} := e.map_rel_iff (a := ⟨a.1, _⟩) (b := ⟨b.1, _⟩)

private lemma sum_subset_iso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {U₁ : Finset V₁} {U₂ : Finset V₂} (e : T₁.induce (U₁ : Set V₁) ≃g T₂.induce (U₂ : Set V₂))
    (g₁ : V₁ → ℝ) (g₂ : V₂ → ℝ) (hg : ∀ x : ↥(U₁ : Set V₁), g₁ x.1 = g₂ (e x).1) :
    ∑ x ∈ U₁, g₁ x = ∑ y ∈ U₂, g₂ y :=
  Finset.sum_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
    (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
    (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
      congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩) (fun x hx ↦ hg ⟨x, hx⟩)

private lemma sup'_or_empty_subset_iso {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    {U₁ : Finset V₁} {U₂ : Finset V₂} (e : T₁.induce (U₁ : Set V₁) ≃g T₂.induce (U₂ : Set V₂))
    {val₁ val₂ : ℝ} {g₁ : V₁ → ℝ} {g₂ : V₂ → ℝ}
    (he₁ : U₁ = ∅ → val₁ = 0) (he₂ : U₂ = ∅ → val₂ = 0)
    (hs₁ : ∀ hU : U₁.Nonempty, val₁ = U₁.sup' hU g₁)
    (hs₂ : ∀ hU : U₂.Nonempty, val₂ = U₂.sup' hU g₂)
    (hg : ∀ x : ↥(U₁ : Set V₁), g₁ x.1 = g₂ (e x).1) : val₁ = val₂ := by
  by_cases hU₁ : U₁.Nonempty
  · obtain ⟨x, hx⟩ := hU₁
    have hU₂ : U₂.Nonempty := ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩
    rw [hs₁ ⟨x, hx⟩, hs₂ hU₂]
    exact le_antisymm
      (Finset.sup'_le _ _ fun a ha ↦ hg ⟨a, ha⟩ ▸ Finset.le_sup' g₂ (e ⟨a, ha⟩).2)
      (Finset.sup'_le _ _ fun b hb ↦ by
        let a := e.symm ⟨b, hb⟩
        have ha : (e a).1 = b := congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)
        rw [← ha, ← hg a]; exact Finset.le_sup' g₁ a.2)
  · have hU₂ : ¬U₂.Nonempty := fun ⟨y, hy⟩ ↦ hU₁ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2⟩
    rw [he₁ (Finset.not_nonempty_iff_eq_empty.mp hU₁),
      he₂ (Finset.not_nonempty_iff_eq_empty.mp hU₂)]

private lemma subsetMoveVal_congr_iso {V₁ V₂ : Type*}
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {U₁ : Finset V₁} {U₂ : Finset V₂}
    (e : T₁.induce (U₁ : Set V₁) ≃g T₂.induce (U₂ : Set V₂)) (v : ↥(U₁ : Set V₁))
    (c : ℝ) (k₁ : Finset V₁ → ℝ) (k₂ : Finset V₂ → ℝ)
    (hk : ∀ t : ↥(U₁ : Set V₁), v.1 ≠ t.1 →
      k₁ (targetCompFinset T₁ U₁ v.1 t.1) = k₂ (targetCompFinset T₂ U₂ (e v).1 (e t).1)) :
    subsetMoveVal T₁ U₁ c k₁ v.1 = subsetMoveVal T₂ U₂ c k₂ (e v).1 := by
  classical
  have hcard : U₁.card = U₂.card := by simpa using Fintype.card_congr e.toEquiv
  have heq_val : ∀ x y : ↥(U₁ : Set V₁), (e x).1 = (e y).1 ↔ x.1 = y.1 := fun x y ↦ by
    rw [← Subtype.ext_iff, e.injective.eq_iff, Subtype.ext_iff]
  rw [subsetMoveVal_eq, subsetMoveVal_eq, hcard]; congr 1; refine sum_subset_iso e _ _ fun t ↦ ?_
  by_cases h₁ : v.1 = t.1
  · simp only [h₁, (heq_val v t).mpr h₁, ↓reduceIte]
  · have h₂ : (e v).1 ≠ (e t).1 := fun h ↦ h₁ ((heq_val v t).mp h)
    simp only [h₁, h₂, ↓reduceIte]; exact hk t h₁

private lemma subsetAux_congr_iso :
    ∀ (n : ℕ) {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {U₁ : Finset V₁}
      {U₂ : Finset V₂} (e : T₁.induce (U₁ : Set V₁) ≃g T₂.induce (U₂ : Set V₂)), U₁.card = n →
      (optOptSubsetAux T₁ U₁ = optOptSubsetAux T₂ U₂ ∧
       (∀ b : Bool, optRandSubsetAux T₁ U₁ b = optRandSubsetAux T₂ U₂ b) ∧
       (∀ t : ↥(U₁ : Set V₁),
         fixedTargetRandSubsetAux T₁ U₁ t.1 = fixedTargetRandSubsetAux T₂ U₂ (e t).1) ∧
       randRandSubsetAux T₁ U₁ = randRandSubsetAux T₂ U₂) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V₁ V₂ T₁ T₂ U₁ U₂ e hcard₁; classical
    have hcard : U₁.card = U₂.card := by simpa using Fintype.card_congr e.toEquiv
    have heq_val : ∀ x y : ↥(U₁ : Set V₁), (e x).1 = (e y).1 ↔ x.1 = y.1 := fun x y ↦ by
      rw [← Subtype.ext_iff, e.injective.eq_iff, Subtype.ext_iff]
    refine ⟨sup'_or_empty_subset_iso e (fun h ↦ h ▸ optOptSubsetAux_empty T₁)
        (fun h ↦ h ▸ optOptSubsetAux_empty T₂) (optOptSubsetAux_eq_sup' T₁)
        (optOptSubsetAux_eq_sup' T₂) fun v ↦ subsetMoveVal_congr_iso e v 1 _ _ fun t _ ↦ by
          rw [(ih _ (hcard₁ ▸ card_targetCompFinset_lt T₁ v.2 t.1)
            (targetCompSubsetIso e v t) rfl).1],
      fun b ↦ ?_, fun t ↦ ?_, ?_⟩
    · cases b
      · rw [optRandSubsetAux_false_eq_avg, optRandSubsetAux_false_eq_avg, hcard]; congr 1
        exact sum_subset_iso e _ _ fun v ↦ subsetMoveVal_congr_iso e v 0 _ _ fun t _ ↦
          (ih _ (hcard₁ ▸ card_targetCompFinset_lt T₁ v.2 t.1)
            (targetCompSubsetIso e v t) rfl).2.1 true
      · exact sup'_or_empty_subset_iso e (fun h ↦ h ▸ optRandSubsetAux_empty T₁ true)
          (fun h ↦ h ▸ optRandSubsetAux_empty T₂ true) (optRandSubsetAux_true_eq_sup' T₁)
          (optRandSubsetAux_true_eq_sup' T₂) fun v ↦ subsetMoveVal_congr_iso e v 1 _ _ fun t _ ↦
            (ih _ (hcard₁ ▸ card_targetCompFinset_lt T₁ v.2 t.1)
              (targetCompSubsetIso e v t) rfl).2.1 false
    · rw [fixedTargetRandSubsetAux_of_mem T₁ t.2, fixedTargetRandSubsetAux_of_mem T₂ (e t).2, hcard]
      congr 1; refine sum_subset_iso e _ _ fun v ↦ ?_
      by_cases h₁ : v.1 = t.1
      · simp only [h₁, (heq_val v t).mpr h₁, ↓reduceIte]
      · have h₂ : (e v).1 ≠ (e t).1 := fun h ↦ h₁ ((heq_val v t).mp h)
        simp only [h₁, h₂, ↓reduceIte]; congr 1
        exact (ih _ (hcard₁ ▸ card_targetCompFinset_lt T₁ v.2 t.1)
          (targetCompSubsetIso e v t) rfl).2.2.1 ⟨t.1, self_mem_targetCompFinset T₁ t.2 h₁⟩
    · rw [randRandSubsetAux_eq_avg, randRandSubsetAux_eq_avg, hcard]; congr 1
      exact sum_subset_iso e _ _ fun v ↦ subsetMoveVal_congr_iso e v 1 _ _ fun t _ ↦ by
        rw [(ih _ (hcard₁ ▸ card_targetCompFinset_lt T₁ v.2 t.1)
          (targetCompSubsetIso e v t) rfl).2.2.2]

/-- Graph isomorphisms preserve `optOptWinProb`. -/
theorem Iso.optOptWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) : optOptWinProb T₁ = optOptWinProb T₂ :=
  evalGraph_congr_iso e _ _ (subsetAux_congr_iso _ (induceUnivIso e) rfl).1

/-- Graph isomorphisms preserve `optOptMoveWinProb`. -/
theorem Iso.optOptMoveWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (v : V₁) : optOptMoveWinProb T₁ v = optOptMoveWinProb T₂ (e v) :=
  evalGraph_congr_iso e _ _ (subsetMoveVal_congr_iso (induceUnivIso e) ⟨v, Finset.mem_univ v⟩ 1 _ _
    fun t _ ↦ by rw [(subsetAux_congr_iso _ (targetCompSubsetIso (induceUnivIso e) _ t) rfl).1])

/-- Graph isomorphisms preserve `optRandFirstWinProb`. -/
theorem Iso.optRandFirstWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) : optRandFirstWinProb T₁ = optRandFirstWinProb T₂ :=
  evalGraph_congr_iso e _ _ ((subsetAux_congr_iso _ (induceUnivIso e) rfl).2.1 true)

/-- Graph isomorphisms preserve `optRandSecondWinProb`. -/
theorem Iso.optRandSecondWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) : optRandSecondWinProb T₁ = optRandSecondWinProb T₂ :=
  evalGraph_congr_iso e _ _ ((subsetAux_congr_iso _ (induceUnivIso e) rfl).2.1 false)

/-- Graph isomorphisms preserve `optRandFirstMoveWinProb`. -/
theorem Iso.optRandFirstMoveWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (v : V₁) : optRandFirstMoveWinProb T₁ v = optRandFirstMoveWinProb T₂ (e v) :=
  evalGraph_congr_iso e _ _ (subsetMoveVal_congr_iso (induceUnivIso e) ⟨v, Finset.mem_univ v⟩ 1 _ _
    fun t _ ↦ (subsetAux_congr_iso _ (targetCompSubsetIso (induceUnivIso e) _ t) rfl).2.1 false)

/-- Graph isomorphisms preserve `optRandSecondMoveWinProb`. -/
theorem Iso.optRandSecondMoveWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (v : V₁) : optRandSecondMoveWinProb T₁ v = optRandSecondMoveWinProb T₂ (e v) :=
  evalGraph_congr_iso e _ _ (subsetMoveVal_congr_iso (induceUnivIso e) ⟨v, Finset.mem_univ v⟩ 0 _ _
    fun t _ ↦ (subsetAux_congr_iso _ (targetCompSubsetIso (induceUnivIso e) _ t) rfl).2.1 true)

/-- Graph isomorphisms preserve `fixedTargetRandWinProb`. -/
theorem Iso.fixedTargetRandWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (t : V₁) : fixedTargetRandWinProb T₁ t = fixedTargetRandWinProb T₂ (e t) :=
  evalGraph_congr_iso e _ _
    ((subsetAux_congr_iso _ (induceUnivIso e) rfl).2.2.1 ⟨t, Finset.mem_univ t⟩)

/-- Graph isomorphisms preserve `randRandWinProb`. -/
theorem Iso.randRandWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) : randRandWinProb T₁ = randRandWinProb T₂ :=
  evalGraph_congr_iso e _ _ (subsetAux_congr_iso _ (induceUnivIso e) rfl).2.2.2

/-- Graph isomorphisms preserve `randRandMoveWinProb`. -/
theorem Iso.randRandMoveWinProb_eq {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (e : T₁ ≃g T₂) (v : V₁) : randRandMoveWinProb T₁ v = randRandMoveWinProb T₂ (e v) :=
  evalGraph_congr_iso e _ _ (subsetMoveVal_congr_iso (induceUnivIso e) ⟨v, Finset.mem_univ v⟩ 1 _ _
    fun t _ ↦ by rw [(subsetAux_congr_iso _ (targetCompSubsetIso (induceUnivIso e) _ t) rfl).2.2.2])

/-! ### 5. Bellman Recurrence Equations, Bounds, Base Cases, and Leaf Reductions -/

private lemma subsetAux_eq_toSimpleGraph {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (C : (T.induce ((U : Set V) \ {v})).ConnectedComponent) :
    optOptSubsetAux T (subCompFinset T U v C) = optOptWinProb C.toSimpleGraph ∧
    optRandSubsetAux T (subCompFinset T U v C) true = optRandFirstWinProb C.toSimpleGraph ∧
    optRandSubsetAux T (subCompFinset T U v C) false = optRandSecondWinProb C.toSimpleGraph ∧
    randRandSubsetAux T (subCompFinset T U v C) = randRandWinProb C.toSimpleGraph := by
  have _ : Finite ↥((U : Set V) \ {v}) := (U.finite_toSet.sdiff).to_subtype
  let _ : Fintype C := Fintype.ofFinite C
  let eUniv : C.toSimpleGraph ≃g C.toSimpleGraph.induce ((Finset.univ : Finset C) : Set C) :=
    ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun y ↦ y.1, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  have h := subsetAux_congr_iso _ ((subCompIso T U v C).trans eUniv) rfl
  simp only [optOptWinProb, optRandFirstWinProb, optRandSecondWinProb, randRandWinProb,
    evalGraph_eq]; exact ⟨h.1, h.2.1 true, h.2.1 false, h.2.2.2⟩

private lemma natCard_compl_singleton {V : Type*} [Fintype V] (v : V) :
    Nat.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_compl_set]
  have h1 : Fintype.card ↥({v} : Set V) = 1 := Fintype.card_unique; rw [h1]

private lemma sum_natCard_connectedComponent_compl {V : Type*} [Fintype V] (T : SimpleGraph V)
    (v : V) :
    1 + ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (Nat.card C : ℝ) =
      (Fintype.card V : ℝ) := by
  classical
  let H := T.induce ({v}ᶜ : Set V)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  have hsum := H.sum_connectedComponent_ncard_supp
  simp only [SimpleGraph.ConnectedComponent.ncard_supp] at hsum
  have _ := natCard_compl_singleton v; have _ : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact_mod_cast (by omega : 1 + ∑ C : H.ConnectedComponent, Nat.card C = Fintype.card V)

private lemma tsum_univDiff_eq_tsum_compl {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V)
    (F : ∀ {W : Type u_1}, SimpleGraph W → ℝ)
    (hIso : ∀ {W₁ W₂ : Type u_1} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
      (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : (T.induce (((Finset.univ : Finset V) : Set V) \ {v})).ConnectedComponent,
      (Nat.card C : ℝ) * F C.toSimpleGraph) =
    ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (Nat.card C : ℝ) * F C.toSimpleGraph := by
  let φ := univDiffIsoCompl T v
  rw [← Equiv.tsum_eq φ.connectedComponentEquiv (fun C ↦ (Nat.card C : ℝ) * F C.toSimpleGraph)]
  refine tsum_congr fun C ↦ ?_
  have hc : Nat.card ↥C = Nat.card ↥(φ.connectedComponentEquiv C) :=
    Nat.card_congr (C.isoEquivSupp φ)
  rw [hc, hIso (toSimpleGraphIso φ C)]

private lemma tsum_div_card_compl {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V)
    (f : (T.induce ({v}ᶜ : Set V)).ConnectedComponent → ℝ) :
    (∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (Nat.card C : ℝ) * f C) /
      (Fintype.card V : ℝ) = ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) / (Fintype.card V : ℝ) * f C := by
  classical
  let _ : Fintype (T.induce ({v}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC),
    tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC), Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma one_sub_weighted_tsum_compl {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V)
    (w : (T.induce ({v}ᶜ : Set V)).ConnectedComponent → ℝ) :
    1 / (Fintype.card V : ℝ) + ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      (Nat.card C : ℝ) / (Fintype.card V : ℝ) * (1 - w C) =
    1 - 1 / (Fintype.card V : ℝ) *
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (Nat.card C : ℝ) * w C := by
  classical
  let H := T.induce ({v}ᶜ : Set V)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  have _ : Nonempty V := ⟨v⟩
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum_card := sum_natCard_connectedComponent_compl T v
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)] at hsum_card
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC),
    tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  have hlin : ∑ C : H.ConnectedComponent, (Nat.card C : ℝ) / (Fintype.card V : ℝ) * (1 - w C) =
      (∑ C : H.ConnectedComponent, (Nat.card C : ℝ)) / (Fintype.card V : ℝ) -
        1 / (Fintype.card V : ℝ) * ∑ C : H.ConnectedComponent, (Nat.card C : ℝ) * w C := by
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]; field_simp [hn]; linarith

private lemma evalGraph_subsetMoveVal_eq {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V)
    (c : ℝ) (k : Finset V → ℝ) (F : ∀ {W : Type u_1}, SimpleGraph W → ℝ)
    (hsub : ∀ C : (T.induce (((Finset.univ : Finset V) : Set V) \ {v})).ConnectedComponent,
      k (subCompFinset T Finset.univ v C) = F C.toSimpleGraph)
    (hIso : ∀ {W₁ W₂ : Type u_1} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
      (G₁ ≃g G₂) → F G₁ = F G₂) :
    evalGraph (subsetMoveVal T · c k v) = c / (Fintype.card V : ℝ) +
      (∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * F C.toSimpleGraph) / (Fintype.card V : ℝ) := by
  classical
  rw [evalGraph_eq, subsetMoveVal_eq, Finset.card_univ,
    sum_candidates_const_eq_add_tsum_subComp T (Finset.mem_univ v) c k, add_div]
  congr 2; rw [tsum_congr (fun C ↦ by rw [hsub C]), tsum_univDiff_eq_tsum_compl T v F hIso]

/-- Bellman optimality equation for `optOptWinProb` on finite nonempty graphs. -/
theorem optOptWinProb_eq_sup' {V : Type*} [Fintype V] [Nonempty V] (T : SimpleGraph V) :
    optOptWinProb T = Finset.univ.sup' Finset.univ_nonempty (optOptMoveWinProb T) := by
  rw [optOptWinProb, evalGraph_eq, optOptSubsetAux_eq_sup' T Finset.univ_nonempty]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun v _ ↦
    (evalGraph_eq (subsetMoveVal T · 1 (1 - optOptSubsetAux T ·) v)).symm

/-- Bellman recurrence for `optOptMoveWinProb` over the connected components of `T \ {v}`. -/
theorem optOptMoveWinProb_eq {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    optOptMoveWinProb T v = 1 / (Fintype.card V : ℝ) +
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) / (Fintype.card V : ℝ) * (1 - optOptWinProb C.toSimpleGraph) := by
  rw [optOptMoveWinProb, evalGraph_subsetMoveVal_eq T v 1 _ (fun G ↦ 1 - optOptWinProb G)
    (fun C ↦ by rw [(subsetAux_eq_toSimpleGraph T Finset.univ v C).1])
    (fun e ↦ by rw [Iso.optOptWinProb_eq e]), tsum_div_card_compl]

/-- Equivalent `1 - ...` form of the Bellman recurrence for `optOptMoveWinProb`. -/
theorem optOptMoveWinProb_eq_one_sub {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    optOptMoveWinProb T v = 1 - 1 / (Fintype.card V : ℝ) *
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * optOptWinProb C.toSimpleGraph := by
  rw [optOptMoveWinProb_eq, one_sub_weighted_tsum_compl]

/-- Bellman optimality equation for `optRandFirstWinProb` on finite nonempty graphs. -/
theorem optRandFirstWinProb_eq_sup' {V : Type*} [Fintype V] [Nonempty V] (T : SimpleGraph V) :
    optRandFirstWinProb T = Finset.univ.sup' Finset.univ_nonempty (optRandFirstMoveWinProb T) := by
  rw [optRandFirstWinProb, evalGraph_eq, optRandSubsetAux_true_eq_sup' T Finset.univ_nonempty]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun v _ ↦
    (evalGraph_eq (subsetMoveVal T · 1 (optRandSubsetAux T · false) v)).symm

/-- Bellman recurrence for `optRandFirstMoveWinProb` over the connected components of `T \ {v}`. -/
theorem optRandFirstMoveWinProb_eq {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    optRandFirstMoveWinProb T v = 1 / (Fintype.card V : ℝ) + 1 / (Fintype.card V : ℝ) *
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * optRandSecondWinProb C.toSimpleGraph := by
  rw [optRandFirstMoveWinProb, evalGraph_subsetMoveVal_eq T v 1 _ optRandSecondWinProb
    (fun C ↦ (subsetAux_eq_toSimpleGraph T Finset.univ v C).2.2.1)
    (fun e ↦ Iso.optRandSecondWinProb_eq e), one_div_mul_eq_div]

/-- Bellman averaging equation for `optRandSecondWinProb`. -/
theorem optRandSecondWinProb_eq_avg {V : Type*} [Fintype V] (T : SimpleGraph V) :
    optRandSecondWinProb T = 1 / (Fintype.card V : ℝ) * ∑ v : V, optRandSecondMoveWinProb T v := by
  rw [optRandSecondWinProb, evalGraph_eq, optRandSubsetAux_false_eq_avg, Finset.card_univ,
    one_div_mul_eq_div]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦
    (evalGraph_eq (subsetMoveVal T · 0 (optRandSubsetAux T · true) v)).symm

/-- Bellman recurrence for `optRandSecondMoveWinProb` over the connected components of `T \ {v}`. -/
theorem optRandSecondMoveWinProb_eq {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    optRandSecondMoveWinProb T v = 1 / (Fintype.card V : ℝ) *
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph := by
  rw [optRandSecondMoveWinProb, evalGraph_subsetMoveVal_eq T v 0 _ optRandFirstWinProb
    (fun C ↦ (subsetAux_eq_toSimpleGraph T Finset.univ v C).2.1)
    (fun e ↦ Iso.optRandFirstWinProb_eq e), zero_div, zero_add, one_div_mul_eq_div]

/-- Combined double-sum Bellman identity for `optRandSecondWinProb`. -/
theorem optRandSecondWinProb_eq_double_sum {V : Type*} [Fintype V] (T : SimpleGraph V) :
    optRandSecondWinProb T = 1 / (Fintype.card V : ℝ) ^ 2 *
      ∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * optRandFirstWinProb C.toSimpleGraph := by
  rw [optRandSecondWinProb_eq_avg]; simp_rw [optRandSecondMoveWinProb_eq, ← Finset.mul_sum]; ring

/-- Bellman recurrence for `fixedTargetRandWinProb` on a finite graph. -/
theorem fixedTargetRandWinProb_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (t : V) :
    fixedTargetRandWinProb T t = 1 / (Fintype.card V : ℝ) *
      ∑ v : V, if hvt : v = t then 1
        else 1 - fixedTargetRandWinProb (T.induce (targetCompFinset T Finset.univ v t : Set V))
          ⟨t, self_mem_targetCompFinset T (Finset.mem_univ t) hvt⟩ := by
  rw [fixedTargetRandWinProb, evalGraph_eq, fixedTargetRandSubsetAux_of_mem T (Finset.mem_univ t),
    Finset.card_univ, one_div_mul_eq_div]; congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hvt
  · rfl
  · congr 1; let U' := targetCompFinset T Finset.univ v t
    let H := T.induce (U' : Set V); let _ : Fintype ↥(U' : Set V) := Fintype.ofFinite _
    let eH : H ≃g H.induce ((Finset.univ : Finset ↥(U' : Set V)) : Set ↥(U' : Set V)) :=
      ⟨⟨fun x ↦ ⟨x, Finset.mem_univ x⟩, fun y ↦ y.1, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    rw [fixedTargetRandWinProb, evalGraph_eq]
    exact (subsetAux_congr_iso _ eH rfl).2.2.1
      ⟨t, self_mem_targetCompFinset T (Finset.mem_univ t) hvt⟩

/-- For `v ≠ t`, `fixedTargetRandWinProb` on `T.induce (targetCompFinset T Finset.univ v t)` agrees
with `fixedTargetRandWinProb` on the connected component of `t` in `T.induce {v}ᶜ`. -/
theorem fixedTargetRandWinProb_induce_targetCompFinset_eq {V : Type*} [Fintype V]
    (T : SimpleGraph V) {v t : V} (hvt : v ≠ t) :
    fixedTargetRandWinProb (T.induce (targetCompFinset T Finset.univ v t : Set V))
        ⟨t, self_mem_targetCompFinset T (Finset.mem_univ t) hvt⟩ =
      fixedTargetRandWinProb
        ((T.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨t, hvt.symm⟩).toSimpleGraph
        ⟨⟨t, hvt.symm⟩, rfl⟩ :=
  Iso.fixedTargetRandWinProb_eq (targetCompUnivIsoToSimpleGraph T hvt)
    ⟨t, self_mem_targetCompFinset T (Finset.mem_univ t) hvt⟩

/-- Connected-component form of the Bellman recurrence for `fixedTargetRandWinProb`. -/
theorem fixedTargetRandWinProb_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (t : V) :
    fixedTargetRandWinProb T t = 1 / (Fintype.card V : ℝ) *
      ∑ v : V, if hvt : v = t then 1 else 1 - fixedTargetRandWinProb
        ((T.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨t, Ne.symm hvt⟩).toSimpleGraph
        ⟨⟨t, Ne.symm hvt⟩, rfl⟩ := by
  rw [fixedTargetRandWinProb_eq]; congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs with hvt; · rfl
  rw [fixedTargetRandWinProb_induce_targetCompFinset_eq T hvt]

/-- Bellman averaging equation for `randRandWinProb`. -/
theorem randRandWinProb_eq_avg {V : Type*} [Fintype V] (T : SimpleGraph V) :
    randRandWinProb T = 1 / (Fintype.card V : ℝ) * ∑ v : V, randRandMoveWinProb T v := by
  rw [randRandWinProb, evalGraph_eq, randRandSubsetAux_eq_avg, Finset.card_univ, one_div_mul_eq_div]
  congr 1; exact Finset.sum_congr rfl fun v _ ↦
    (evalGraph_eq (subsetMoveVal T · 1 (1 - randRandSubsetAux T ·) v)).symm

/-- Bellman recurrence for `randRandMoveWinProb` over the connected components of `T \ {v}`. -/
theorem randRandMoveWinProb_eq {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    randRandMoveWinProb T v = 1 / (Fintype.card V : ℝ) +
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) / (Fintype.card V : ℝ) * (1 - randRandWinProb C.toSimpleGraph) := by
  rw [randRandMoveWinProb, evalGraph_subsetMoveVal_eq T v 1 _ (fun G ↦ 1 - randRandWinProb G)
    (fun C ↦ by rw [(subsetAux_eq_toSimpleGraph T Finset.univ v C).2.2.2])
    (fun e ↦ by rw [Iso.randRandWinProb_eq e]), tsum_div_card_compl]

/-- Equivalent `1 - ...` form of the Bellman recurrence for `randRandMoveWinProb`. -/
theorem randRandMoveWinProb_eq_one_sub {V : Type*} [Fintype V] (T : SimpleGraph V) (v : V) :
    randRandMoveWinProb T v = 1 - 1 / (Fintype.card V : ℝ) *
      ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph := by
  rw [randRandMoveWinProb_eq, one_sub_weighted_tsum_compl]

/-- Combined double-sum Bellman identity for `randRandWinProb` on finite nonempty graphs. -/
theorem randRandWinProb_eq_double_sum {V : Type*} [Fintype V] [Nonempty V] (T : SimpleGraph V) :
    randRandWinProb T = 1 - 1 / (Fintype.card V : ℝ) ^ 2 *
      ∑ v : V, ∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
        (Nat.card C : ℝ) * randRandWinProb C.toSimpleGraph := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [randRandWinProb_eq_avg]
  simp_rw [randRandMoveWinProb_eq_one_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]; field_simp [hn]

private lemma avg_subset_bounds {V : Type*} (U : Finset V) (f : V → ℝ)
    (hf : ∀ x ∈ U, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (∑ x ∈ U, f x) / (U.card : ℝ) ∧ (∑ x ∈ U, f x) / (U.card : ℝ) ≤ 1 := by
  by_cases hU : U.Nonempty
  · have hpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
    exact ⟨div_nonneg (Finset.sum_nonneg fun x hx ↦ (hf x hx).1) hpos.le,
      (div_le_one hpos).mpr ((Finset.sum_le_sum fun x hx ↦ (hf x hx).2).trans_eq (by simp))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hU]; simp

private lemma sup'_or_empty_subset_bounds {V : Type*} (U : Finset V) {val : ℝ} {f : V → ℝ}
    (he : U = ∅ → val = 0) (hs : ∀ hU : U.Nonempty, val = U.sup' hU f)
    (hf : ∀ x ∈ U, 0 ≤ f x ∧ f x ≤ 1) : 0 ≤ val ∧ val ≤ 1 := by
  by_cases hU : U.Nonempty
  · obtain ⟨v, hv⟩ := hU; rw [hs ⟨v, hv⟩]
    exact ⟨(hf v hv).1.trans (Finset.le_sup' f hv), Finset.sup'_le _ _ fun x hx ↦ (hf x hx).2⟩
  · rw [he (Finset.not_nonempty_iff_eq_empty.mp hU)]; exact ⟨le_rfl, zero_le_one⟩

private lemma subsetMoveVal_bounds {V : Type*} (T : SimpleGraph V) {U : Finset V} {v : V}
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : Finset V → ℝ)
    (hk : ∀ t, v ≠ t → 0 ≤ k (targetCompFinset T U v t) ∧ k (targetCompFinset T U v t) ≤ 1) :
    0 ≤ subsetMoveVal T U c k v ∧ subsetMoveVal T U c k v ≤ 1 := by
  classical
  rw [subsetMoveVal_eq]; refine avg_subset_bounds U _ fun t _ ↦ ?_
  split_ifs with hvt; exacts [⟨hc0, hc1⟩, hk t hvt]

private lemma subsetAux_bounds :
    ∀ (n : ℕ) {V : Type*} (T : SimpleGraph V) (U : Finset V), U.card = n →
      ((0 ≤ optOptSubsetAux T U ∧ optOptSubsetAux T U ≤ 1) ∧
       (∀ b, 0 ≤ optRandSubsetAux T U b ∧ optRandSubsetAux T U b ≤ 1) ∧
       (∀ t, 0 ≤ fixedTargetRandSubsetAux T U t ∧ fixedTargetRandSubsetAux T U t ≤ 1) ∧
       (0 ≤ randRandSubsetAux T U ∧ randRandSubsetAux T U ≤ 1)) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V T U hcard; classical
    refine ⟨sup'_or_empty_subset_bounds U (fun h ↦ h ▸ optOptSubsetAux_empty T)
        (optOptSubsetAux_eq_sup' T) fun v hv ↦ subsetMoveVal_bounds T 1 zero_le_one le_rfl _
          fun t _ ↦ by
            have := (ih _ (hcard ▸ card_targetCompFinset_lt T hv t) T _ rfl).1
            exact ⟨by linarith, by linarith⟩,
      fun b ↦ ?_, fun t ↦ ?_, randRandSubsetAux_eq_avg T U ▸ avg_subset_bounds U _ fun v hv ↦
        subsetMoveVal_bounds T 1 zero_le_one le_rfl _ fun t _ ↦ by
          have := (ih _ (hcard ▸ card_targetCompFinset_lt T hv t) T _ rfl).2.2.2
          exact ⟨by linarith, by linarith⟩⟩
    · cases b
      · rw [optRandSubsetAux_false_eq_avg]
        exact avg_subset_bounds U _ fun v hv ↦ subsetMoveVal_bounds T 0 le_rfl zero_le_one _
          fun t _ ↦ (ih _ (hcard ▸ card_targetCompFinset_lt T hv t) T _ rfl).2.1 true
      · exact sup'_or_empty_subset_bounds U (fun h ↦ h ▸ optRandSubsetAux_empty T true)
          (optRandSubsetAux_true_eq_sup' T) fun v hv ↦ subsetMoveVal_bounds T 1 zero_le_one le_rfl _
            fun t _ ↦ (ih _ (hcard ▸ card_targetCompFinset_lt T hv t) T _ rfl).2.1 false
    · by_cases ht : t ∈ U
      · rw [fixedTargetRandSubsetAux_of_mem T ht]; refine avg_subset_bounds U _ fun v hv ↦ ?_
        split_ifs with hvt; · exact ⟨zero_le_one, le_rfl⟩
        have := (ih _ (hcard ▸ card_targetCompFinset_lt T hv t) T _ rfl).2.2.1 t
        exact ⟨by linarith, by linarith⟩
      · rw [fixedTargetRandSubsetAux_of_notMem T ht]; exact ⟨le_rfl, zero_le_one⟩

/-- `optOptWinProb T` lies in `[0, 1]`. -/
theorem optOptWinProb_bounds {V : Type*} (T : SimpleGraph V) :
    0 ≤ optOptWinProb T ∧ optOptWinProb T ≤ 1 :=
  evalGraph_bounds _ (subsetAux_bounds _ T Finset.univ rfl).1

/-- `optOptMoveWinProb T v` lies in `[0, 1]`. -/
theorem optOptMoveWinProb_bounds {V : Type*} (T : SimpleGraph V) (v : V) :
    0 ≤ optOptMoveWinProb T v ∧ optOptMoveWinProb T v ≤ 1 :=
  evalGraph_bounds _ (subsetMoveVal_bounds T 1 zero_le_one le_rfl _ fun t _ ↦ by
    have := (subsetAux_bounds _ T (targetCompFinset T Finset.univ v t) rfl).1
    exact ⟨by linarith, by linarith⟩)

/-- `optRandFirstWinProb T` lies in `[0, 1]`. -/
theorem optRandFirstWinProb_bounds {V : Type*} (T : SimpleGraph V) :
    0 ≤ optRandFirstWinProb T ∧ optRandFirstWinProb T ≤ 1 :=
  evalGraph_bounds _ ((subsetAux_bounds _ T Finset.univ rfl).2.1 true)

/-- `optRandSecondWinProb T` lies in `[0, 1]`. -/
theorem optRandSecondWinProb_bounds {V : Type*} (T : SimpleGraph V) :
    0 ≤ optRandSecondWinProb T ∧ optRandSecondWinProb T ≤ 1 :=
  evalGraph_bounds _ ((subsetAux_bounds _ T Finset.univ rfl).2.1 false)

/-- `optRandFirstMoveWinProb T v` lies in `[0, 1]`. -/
theorem optRandFirstMoveWinProb_bounds {V : Type*} (T : SimpleGraph V) (v : V) :
    0 ≤ optRandFirstMoveWinProb T v ∧ optRandFirstMoveWinProb T v ≤ 1 :=
  evalGraph_bounds _ (subsetMoveVal_bounds T 1 zero_le_one le_rfl _ fun t _ ↦
    (subsetAux_bounds _ T (targetCompFinset T Finset.univ v t) rfl).2.1 false)

/-- `optRandSecondMoveWinProb T v` lies in `[0, 1]`. -/
theorem optRandSecondMoveWinProb_bounds {V : Type*} (T : SimpleGraph V) (v : V) :
    0 ≤ optRandSecondMoveWinProb T v ∧ optRandSecondMoveWinProb T v ≤ 1 :=
  evalGraph_bounds _ (subsetMoveVal_bounds T 0 le_rfl zero_le_one _ fun t _ ↦
    (subsetAux_bounds _ T (targetCompFinset T Finset.univ v t) rfl).2.1 true)

/-- `fixedTargetRandWinProb T t` lies in `[0, 1]`. -/
theorem fixedTargetRandWinProb_bounds {V : Type*} (T : SimpleGraph V) (t : V) :
    0 ≤ fixedTargetRandWinProb T t ∧ fixedTargetRandWinProb T t ≤ 1 :=
  evalGraph_bounds _ ((subsetAux_bounds _ T Finset.univ rfl).2.2.1 t)

/-- `randRandWinProb T` lies in `[0, 1]`. -/
theorem randRandWinProb_bounds {V : Type*} (T : SimpleGraph V) :
    0 ≤ randRandWinProb T ∧ randRandWinProb T ≤ 1 :=
  evalGraph_bounds _ (subsetAux_bounds _ T Finset.univ rfl).2.2.2

/-- `randRandMoveWinProb T v` lies in `[0, 1]`. -/
theorem randRandMoveWinProb_bounds {V : Type*} (T : SimpleGraph V) (v : V) :
    0 ≤ randRandMoveWinProb T v ∧ randRandMoveWinProb T v ≤ 1 :=
  evalGraph_bounds _ (subsetMoveVal_bounds T 1 zero_le_one le_rfl _ fun t _ ↦ by
    have := (subsetAux_bounds _ T (targetCompFinset T Finset.univ v t) rfl).2.2.2
    exact ⟨by linarith, by linarith⟩)

private lemma isEmpty_connectedComponent_compl_of_card_eq_one {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hcard : Fintype.card V = 1) (v : V) :
    IsEmpty (T.induce ({v}ᶜ : Set V)).ConnectedComponent := by
  have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  exact SimpleGraph.isEmpty_connectedComponent_iff.mpr ⟨fun ⟨x, hx⟩ ↦ hx (Subsingleton.elim x v)⟩

/-- On a 1-vertex graph, the first player wins with probability `1` under optimal play. -/
theorem optOptWinProb_of_card_eq_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hcard : Fintype.card V = 1) : optOptWinProb T = 1 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [optOptWinProb_eq_sup', Finset.sup'_congr (g := fun _ ↦ (1 : ℝ)) Finset.univ_nonempty rfl
    fun v _ ↦ by
      have := isEmpty_connectedComponent_compl_of_card_eq_one T hcard v
      simp [optOptMoveWinProb_eq, hcard], Finset.sup'_const]

/-- On a 1-vertex graph, an optimal first player against a random opponent wins with prob `1`. -/
theorem optRandFirstWinProb_of_card_eq_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hcard : Fintype.card V = 1) : optRandFirstWinProb T = 1 := by
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [optRandFirstWinProb_eq_sup', Finset.sup'_congr (g := fun _ ↦ (1 : ℝ)) Finset.univ_nonempty rfl
    fun v _ ↦ by
      have := isEmpty_connectedComponent_compl_of_card_eq_one T hcard v
      simp [optRandFirstMoveWinProb_eq, hcard], Finset.sup'_const]

/-- On a 1-vertex graph, an optimal second player against a random player wins with prob `0`. -/
theorem optRandSecondWinProb_of_card_eq_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hcard : Fintype.card V = 1) : optRandSecondWinProb T = 0 := by
  have hm : ∀ v : V, optRandSecondMoveWinProb T v = 0 := fun v ↦ by
    have := isEmpty_connectedComponent_compl_of_card_eq_one T hcard v
    simp [optRandSecondMoveWinProb_eq]
  simp [optRandSecondWinProb_eq_avg, hm]

/-- On a 1-vertex graph, the first player wins with probability `1` in the all-random game. -/
theorem randRandWinProb_of_card_eq_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hcard : Fintype.card V = 1) : randRandWinProb T = 1 := by
  have hm : ∀ v : V, randRandMoveWinProb T v = 1 := fun v ↦ by
    have := isEmpty_connectedComponent_compl_of_card_eq_one T hcard v
    simp [randRandMoveWinProb_eq, hcard]
  simp [randRandWinProb_eq_avg, hm, hcard]

/-- On a 1-vertex graph, the fixed-target random game has first-player win probability `1`. -/
theorem fixedTargetRandWinProb_of_card_eq_one {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hcard : Fintype.card V = 1) (t : V) : fixedTargetRandWinProb T t = 1 := by
  classical
  have _ : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard.le
  rw [fixedTargetRandWinProb_eq, hcard, Finset.sum_congr rfl (fun v _ ↦ by
    simp [Subsingleton.elim v t] : ∀ v ∈ (Finset.univ : Finset V), _ = (1 : ℝ)),
    Finset.sum_const, Finset.card_univ, hcard]; norm_num

/-- Deleting a leaf `v` (`(T.neighborSet v).ncard = 1`) from a tree `T` yields a tree. -/
theorem isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} (hv : (T.neighborSet v).ncard = 1) :
    (T.induce ({v}ᶜ : Set V)).IsTree := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp hv
  have _ : Finite ↥(T.neighborSet v) := (hu ▸ Set.finite_singleton u).to_subtype
  let _ : Fintype ↥(T.neighborSet v) := Fintype.ofFinite _
  have hdeg : T.degree v = 1 := by rw [← T.ncard_neighborSet v, hv]
  exact ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,
    hT.isAcyclic.comap (SimpleGraph.Embedding.induce (G := T) ({v}ᶜ : Set V)).toHom
      (SimpleGraph.Embedding.induce (G := T) ({v}ᶜ : Set V)).injective⟩

/-- Every connected component of `T.induce {v}ᶜ` for a tree `T` is itself a tree. -/
theorem isTree_toSimpleGraph_connectedComponent_compl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) (C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent) :
    C.toSimpleGraph.IsTree :=
  (hT.isAcyclic.comap (SimpleGraph.Embedding.induce (G := T) ({v}ᶜ : Set V)).toHom
    (SimpleGraph.Embedding.induce (G := T) ({v}ᶜ : Set V)).injective).isTree_connectedComponent C

/-- For `v ≠ t` in a finite tree `T`, `T.induce (targetCompFinset T Finset.univ v t)` is a tree. -/
theorem isTree_induce_targetCompFinset_univ {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v t : V} (hvt : v ≠ t) :
    (T.induce (targetCompFinset T Finset.univ v t : Set V)).IsTree :=
  (targetCompUnivIsoToSimpleGraph T hvt).isTree_iff.mpr
    (isTree_toSimpleGraph_connectedComponent_compl hT v _)

private def connectedToSimpleGraphIso {W : Type*} {G : SimpleGraph W}
    (hG : G.Connected) (C : G.ConnectedComponent) : C.toSimpleGraph ≃g G := by
  have _ : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  exact ⟨⟨fun x ↦ x.1, fun w ↦ ⟨w, Subsingleton.elim (G.connectedComponentMk w) C⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma tsum_connected_compl_eq {V : Type*} [Fintype V] {T : SimpleGraph V}
    {v : V} (hconn : (T.induce ({v}ᶜ : Set V)).Connected) (F : ∀ {W : Type u_1}, SimpleGraph W → ℝ)
    (hIso : ∀ {W₁ W₂ : Type u_1} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂},
      (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, (Nat.card C : ℝ) * F C.toSimpleGraph) =
      ((Fintype.card V : ℝ) - 1) * F (T.induce ({v}ᶜ : Set V)) := by
  classical
  let H := T.induce ({v}ᶜ : Set V)
  have _ : Subsingleton H.ConnectedComponent := hconn.preconnected.subsingleton_connectedComponent
  obtain ⟨w₀⟩ := hconn.nonempty; let C₀ := H.connectedComponentMk w₀
  rw [tsum_eq_single C₀ (fun C hC ↦ absurd (Subsingleton.elim C C₀) hC),
    Nat.card_congr (connectedToSimpleGraphIso hconn C₀).toEquiv, natCard_compl_singleton,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨v⟩), Nat.cast_one,
    hIso (connectedToSimpleGraphIso hconn C₀)]

/-- Leaf-move reduction for `optRandFirstMoveWinProb` on a finite tree. -/
theorem optRandFirstMoveWinProb_of_ncard_neighborSet_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} (hv : (T.neighborSet v).ncard = 1) :
    optRandFirstMoveWinProb T v = 1 / (Fintype.card V : ℝ) +
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
        optRandSecondWinProb (T.induce ({v}ᶜ : Set V)) := by
  have hc := (isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hT hv).connected
  rw [optRandFirstMoveWinProb_eq,
    tsum_connected_compl_eq hc optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e)]; ring

/-- Leaf-move reduction for `optRandSecondMoveWinProb` on a finite tree. -/
theorem optRandSecondMoveWinProb_of_ncard_neighborSet_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} (hv : (T.neighborSet v).ncard = 1) :
    optRandSecondMoveWinProb T v = ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
      optRandFirstWinProb (T.induce ({v}ᶜ : Set V)) := by
  have hc := (isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hT hv).connected
  rw [optRandSecondMoveWinProb_eq,
    tsum_connected_compl_eq hc optRandFirstWinProb (fun e ↦ Iso.optRandFirstWinProb_eq e)]; ring

/-- Leaf-move reduction for `randRandMoveWinProb` on a finite tree. -/
theorem randRandMoveWinProb_of_ncard_neighborSet_eq_one {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) {v : V} (hv : (T.neighborSet v).ncard = 1) :
    randRandMoveWinProb T v = 1 - ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
      randRandWinProb (T.induce ({v}ᶜ : Set V)) := by
  have hc := (isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hT hv).connected
  rw [randRandMoveWinProb_eq_one_sub,
    tsum_connected_compl_eq hc randRandWinProb (fun e ↦ Iso.randRandWinProb_eq e)]; ring

/-- When a leaf `v ≠ t` of a tree `T` is guessed in the fixed-target random game, the connected
component of `t` in `T.induce {v}ᶜ` has the same `fixedTargetRandWinProb` as `T.induce {v}ᶜ`. -/
theorem fixedTargetRandWinProb_toSimpleGraph_of_ncard_neighborSet_eq_one {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {v t : V} (hv : (T.neighborSet v).ncard = 1) (hvt : v ≠ t) :
    fixedTargetRandWinProb
        ((T.induce ({v}ᶜ : Set V)).connectedComponentMk ⟨t, hvt.symm⟩).toSimpleGraph
        ⟨⟨t, hvt.symm⟩, rfl⟩ =
      fixedTargetRandWinProb (T.induce ({v}ᶜ : Set V)) ⟨t, hvt.symm⟩ :=
  Iso.fixedTargetRandWinProb_eq
    (connectedToSimpleGraphIso
      (isTree_induce_compl_singleton_of_ncard_neighborSet_eq_one hT hv).connected _)
    ⟨⟨t, hvt.symm⟩, rfl⟩

/-! ### 6. Extensive-Form Strategy Evaluations and Saddle-Point / Optimality Theorems -/

/-- Outcome of extensive-form play on `T` from history `hist` and candidate finset `U` when target
is `t`, current mover plays `σ₁`, and opponent plays `σ₂`. -/
noncomputable def strategyWins {V : Type*} (T : SimpleGraph V) (σ₁ σ₂ : Strategy V)
    (hist : List V) (U : Finset V) (t : V) : Bool := by
  classical exact if ht : t ∈ U then let v := σ₁ hist U ⟨t, ht⟩
    if v.1 = t then true else !strategyWins T σ₂ σ₁ (hist ++ [v.1]) (targetCompFinset T U v.1 t) t
  else false
termination_by U.card
decreasing_by exact card_targetCompFinset_lt T v.2 t

/-- When `t ∉ U`, `strategyWins` evaluates to `false`. -/
@[simp]
theorem strategyWins_of_notMem {V : Type*} (T : SimpleGraph V) (σ₁ σ₂ : Strategy V)
    (hist : List V) {U : Finset V} {t : V} (ht : t ∉ U) :
    strategyWins T σ₁ σ₂ hist U t = false := by rw [strategyWins]; simp [ht]

/-- One-step extensive-form unfolding of `strategyWins` as a `{0, 1}`-valued real payoff. -/
theorem strategyWins_of_mem {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    (σ₁ σ₂ : Strategy V) (hist : List V) {U : Finset V} (hU : U.Nonempty) {t : V} (ht : t ∈ U) :
    (if strategyWins T σ₁ σ₂ hist U t then (1 : ℝ) else 0) = if (σ₁ hist U hU).1 = t then 1
      else 1 - (if strategyWins T σ₂ σ₁ (hist ++ [(σ₁ hist U hU).1])
          (targetCompFinset T U (σ₁ hist U hU).1 t) t then 1 else 0) := by
  rw [strategyWins]; simp only [ht, ↓reduceDIte]
  have hv : σ₁ hist U ⟨t, ht⟩ = σ₁ hist U hU := rfl; rw [hv]
  by_cases hvt : (σ₁ hist U hU).1 = t
  · simp [hvt]
  · simp only [hvt, ↓reduceIte]
    cases strategyWins T σ₂ σ₁ (hist ++ [(σ₁ hist U hU).1])
      (targetCompFinset T U (σ₁ hist U hU).1 t) t <;> norm_num

/-- Fraction of target vertices `t : V` on which deterministic strategy `σ₁` beats `σ₂`. -/
noncomputable def optOptStrategyWinProb {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ₁ σ₂ : Strategy V) : ℝ :=
  (∑ t : V, if strategyWins T σ₁ σ₂ [] Finset.univ t then (1 : ℝ) else 0) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `optOptStrategyWinProb`. -/
theorem optOptStrategyWinProb_def {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ₁ σ₂ : Strategy V) : optOptStrategyWinProb T σ₁ σ₂ =
      (∑ t : V, if strategyWins T σ₁ σ₂ [] Finset.univ t then (1 : ℝ) else 0) /
        (Fintype.card V : ℝ) := by rfl

/-- Conditional win probability of deterministic strategy `σ` against a uniform-random opponent on
`T` from history `hist` and finset `U` for target `t` (`turn = true` when `σ` moves next). -/
noncomputable def optRandStrategyTargetProb {V : Type*} (T : SimpleGraph V)
    (σ : Strategy V) (turn : Bool) (hist : List V) (U : Finset V) (t : V) : ℝ := by
  classical exact if ht : t ∈ U then match turn with
    | true => let v := σ hist U ⟨t, ht⟩
      if v.1 = t then 1
      else optRandStrategyTargetProb T σ false (hist ++ [v.1]) (targetCompFinset T U v.1 t) t
    | false => (∑ v ∈ U.attach, if v.1 = t then (0 : ℝ)
        else optRandStrategyTargetProb T σ true (hist ++ [v.1])
          (targetCompFinset T U v.1 t) t) / (U.card : ℝ)
  else 0
termination_by U.card
decreasing_by
  · exact card_targetCompFinset_lt T v.2 t
  · exact card_targetCompFinset_lt T v.2 t

/-- When `t ∉ U`, `optRandStrategyTargetProb` evaluates to `0`. -/
@[simp]
theorem optRandStrategyTargetProb_of_notMem {V : Type*} (T : SimpleGraph V) (σ : Strategy V)
    (turn : Bool) (hist : List V) {U : Finset V} {t : V} (ht : t ∉ U) :
    optRandStrategyTargetProb T σ turn hist U t = 0 := by rw [optRandStrategyTargetProb]; simp [ht]

/-- Unfolding of `optRandStrategyTargetProb` on `σ`'s turn (`turn = true`) when `t ∈ U`. -/
theorem optRandStrategyTargetProb_true_of_mem {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (σ : Strategy V) (hist : List V) {U : Finset V} (hU : U.Nonempty)
    {t : V} (ht : t ∈ U) :
    optRandStrategyTargetProb T σ true hist U t = if (σ hist U hU).1 = t then 1
      else optRandStrategyTargetProb T σ false (hist ++ [(σ hist U hU).1])
        (targetCompFinset T U (σ hist U hU).1 t) t := by
  rw [optRandStrategyTargetProb]; simp only [ht, ↓reduceDIte]; split_ifs <;> rfl

/-- Unfolding of `optRandStrategyTargetProb` on the random opponent's turn (`turn = false`). -/
theorem optRandStrategyTargetProb_false_of_mem {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) (σ : Strategy V) (hist : List V) {U : Finset V} {t : V} (ht : t ∈ U) :
    optRandStrategyTargetProb T σ false hist U t = (∑ v ∈ U, if v = t then (0 : ℝ)
      else optRandStrategyTargetProb T σ true (hist ++ [v]) (targetCompFinset T U v t) t) /
        (U.card : ℝ) := by
  rw [optRandStrategyTargetProb]; simp only [ht, ↓reduceDIte]; congr 1
  rw [← Finset.sum_attach U (fun v ↦ if v = t then (0 : ℝ)
    else optRandStrategyTargetProb T σ true (hist ++ [v]) (targetCompFinset T U v t) t)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> rfl

/-- Win probability of deterministic strategy `σ` playing first on `T` against a random player. -/
noncomputable def optRandFirstStrategyWinProb {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ : Strategy V) : ℝ :=
  (∑ t : V, optRandStrategyTargetProb T σ true [] Finset.univ t) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `optRandFirstStrategyWinProb`. -/
theorem optRandFirstStrategyWinProb_def {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ : Strategy V) : optRandFirstStrategyWinProb T σ =
      (∑ t : V, optRandStrategyTargetProb T σ true [] Finset.univ t) /
        (Fintype.card V : ℝ) := by rfl

/-- Win probability of deterministic strategy `σ` playing second on `T` against a random player. -/
noncomputable def optRandSecondStrategyWinProb {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ : Strategy V) : ℝ :=
  (∑ t : V, optRandStrategyTargetProb T σ false [] Finset.univ t) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `optRandSecondStrategyWinProb`. -/
theorem optRandSecondStrategyWinProb_def {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ : Strategy V) : optRandSecondStrategyWinProb T σ =
      (∑ t : V, optRandStrategyTargetProb T σ false [] Finset.univ t) /
        (Fintype.card V : ℝ) := by rfl

private noncomputable def greedyOptOptStrategy {V : Type*} (T : SimpleGraph V) : Strategy V :=
  fun _ U hU ↦
    let hex := Finset.exists_mem_eq_sup' hU (subsetMoveVal T U 1 (1 - optOptSubsetAux T ·))
    ⟨hex.choose, hex.choose_spec.1⟩

private lemma greedyOptOptStrategy_spec {V : Type*} (T : SimpleGraph V) (hist : List V)
    {U : Finset V} (hU : U.Nonempty) :
    subsetMoveVal T U 1 (1 - optOptSubsetAux T ·) (greedyOptOptStrategy T hist U hU).1 =
      optOptSubsetAux T U :=
  (optOptSubsetAux_eq_sup' T hU).trans
    (Finset.exists_mem_eq_sup' hU (subsetMoveVal T U 1 (1 - optOptSubsetAux T ·))).choose_spec.2
    |>.symm

private lemma tsum_subComp_le {V : Type*} (T : SimpleGraph V) (U : Finset V) (v : V)
    (f g : (T.induce ((U : Set V) \ {v})).ConnectedComponent → ℝ) (h : ∀ C, f C ≤ g C) :
    ∑' C, f C ≤ ∑' C, g C := by
  classical
  have _ : Finite ↥((U : Set V) \ {v}) := (U.finite_toSet.sdiff).to_subtype
  let _ : Fintype (T.induce ((U : Set V) \ {v})).ConnectedComponent := Fintype.ofFinite _
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC),
    tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  exact Finset.sum_le_sum fun C _ ↦ h C

private lemma sum_strategyWins_eq {V : Type*} (T : SimpleGraph V) (σ₁ σ₂ : Strategy V)
    (hist : List V) {U : Finset V} (hU : U.Nonempty) :
    (∑ t ∈ U, if strategyWins T σ₁ σ₂ hist U t then (1 : ℝ) else 0) =
      1 + ∑' C : (T.induce ((U : Set V) \ {(σ₁ hist U hU).1})).ConnectedComponent,
        (((subCompFinset T U (σ₁ hist U hU).1 C).card : ℝ) -
          ∑ t ∈ subCompFinset T U (σ₁ hist U hU).1 C,
            if strategyWins T σ₂ σ₁ (hist ++ [(σ₁ hist U hU).1])
              (subCompFinset T U (σ₁ hist U hU).1 C) t then (1 : ℝ) else 0) := by
  classical
  rw [Finset.sum_congr rfl (fun t ht ↦ strategyWins_of_mem T σ₁ σ₂ hist hU ht),
    sum_candidates_eq_add_tsum_subComp T (σ₁ hist U hU).2 1
      (fun W t ↦ 1 - if strategyWins T σ₂ σ₁ (hist ++ [(σ₁ hist U hU).1]) W t then 1 else 0)]
  congr 1; exact tsum_congr fun C ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma saddlePoint_subset_ind :
    ∀ (n : ℕ) {V : Type*} (T : SimpleGraph V) (U : Finset V), U.card = n → U.Nonempty →
      ∀ (hist : List V),
        (∀ τ₂ : Strategy V, optOptSubsetAux T U ≤
          (∑ t ∈ U, if strategyWins T (greedyOptOptStrategy T) τ₂ hist U t
            then (1 : ℝ) else 0) / (U.card : ℝ)) ∧
        (∀ τ₁ : Strategy V,
          (∑ t ∈ U, if strategyWins T τ₁ (greedyOptOptStrategy T) hist U t
            then (1 : ℝ) else 0) / (U.card : ℝ) ≤ optOptSubsetAux T U) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V T U hcard hU hist; classical
    have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
    refine ⟨fun τ₂ ↦ ?_, fun τ₁ ↦ ?_⟩
    · let vStar := greedyOptOptStrategy T hist U hU
      rw [← greedyOptOptStrategy_spec T hist hU, subsetMoveVal_eq,
        div_le_div_iff_of_pos_right hUpos,
        sum_candidates_const_eq_add_tsum_subComp T vStar.2 1 (fun W ↦ 1 - optOptSubsetAux T W),
        sum_strategyWins_eq T (greedyOptOptStrategy T) τ₂ hist hU]
      gcongr 1 + ?_; refine tsum_subComp_le T U vStar.1 _ _ fun C ↦ ?_
      have hle := mul_le_mul_of_nonneg_left
        ((ih _ (hcard ▸ card_subCompFinset_lt T vStar.2 C) T _ rfl
          (subCompFinset_nonempty T U vStar.1 C) (hist ++ [vStar.1])).2 τ₂)
        (Nat.cast_nonneg (Nat.card C))
      have hc : (Nat.card C : ℝ) = (subCompFinset T U vStar.1 C).card := by
        exact_mod_cast (card_subCompFinset_eq_natCard T U vStar.1 C).symm
      rw [natCard_mul_div_subComp, hc] at hle; rw [hc, mul_sub, mul_one]; linarith
    · let v := τ₁ hist U hU
      refine le_trans ?_ ((optOptSubsetAux_eq_sup' T hU).symm ▸
        Finset.le_sup' (subsetMoveVal T U 1 (1 - optOptSubsetAux T ·)) v.2)
      rw [subsetMoveVal_eq, div_le_div_iff_of_pos_right hUpos,
        sum_candidates_const_eq_add_tsum_subComp T v.2 1 (fun W ↦ 1 - optOptSubsetAux T W),
        sum_strategyWins_eq T τ₁ (greedyOptOptStrategy T) hist hU]
      gcongr 1 + ?_; refine tsum_subComp_le T U v.1 _ _ fun C ↦ ?_
      have hge := mul_le_mul_of_nonneg_left
        ((ih _ (hcard ▸ card_subCompFinset_lt T v.2 C) T _ rfl
          (subCompFinset_nonempty T U v.1 C) (hist ++ [v.1])).1 τ₁) (Nat.cast_nonneg (Nat.card C))
      have hc : (Nat.card C : ℝ) = (subCompFinset T U v.1 C).card := by
        exact_mod_cast (card_subCompFinset_eq_natCard T U v.1 C).symm
      rw [natCard_mul_div_subComp, hc] at hge; rw [hc, mul_sub, mul_one]; linarith

/-- Pure-strategy Saddle-Point / Nash Equilibrium theorem for the optimal-versus-optimal game. -/
theorem exists_saddlePoint_optOpt {V : Type*} [Fintype V] (T : SimpleGraph V) :
    ∃ σ₁ σ₂ : Strategy V,
      (∀ τ₂ : Strategy V, optOptWinProb T ≤ optOptStrategyWinProb T σ₁ τ₂) ∧
      (∀ τ₁ : Strategy V, optOptStrategyWinProb T τ₁ σ₂ ≤ optOptWinProb T) := by
  by_cases hV : Nonempty V
  · have hs := saddlePoint_subset_ind _ T Finset.univ rfl Finset.univ_nonempty []
    refine ⟨greedyOptOptStrategy T, greedyOptOptStrategy T, fun τ₂ ↦ ?_, fun τ₁ ↦ ?_⟩ <;>
      rw [optOptWinProb, evalGraph_eq, optOptStrategyWinProb, ← Finset.card_univ]
    · exact hs.1 τ₂
    · exact hs.2 τ₁
  · rw [not_nonempty_iff] at hV
    refine ⟨greedyOptOptStrategy T, greedyOptOptStrategy T, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      simp [optOptWinProb, evalGraph_eq, optOptSubsetAux_empty, optOptStrategyWinProb]

private noncomputable def greedyOptRandStrategy {V : Type*} (T : SimpleGraph V) : Strategy V :=
  fun _ U hU ↦
    let hex := Finset.exists_mem_eq_sup' hU (subsetMoveVal T U 1 (optRandSubsetAux T · false))
    ⟨hex.choose, hex.choose_spec.1⟩

private lemma greedyOptRandStrategy_spec {V : Type*} (T : SimpleGraph V) (hist : List V)
    {U : Finset V} (hU : U.Nonempty) :
    subsetMoveVal T U 1 (optRandSubsetAux T · false) (greedyOptRandStrategy T hist U hU).1 =
      optRandSubsetAux T U true :=
  (optRandSubsetAux_true_eq_sup' T hU).trans
    (Finset.exists_mem_eq_sup' hU (subsetMoveVal T U 1 (optRandSubsetAux T · false))).choose_spec.2
    |>.symm

private lemma optRand_strategy_subset_ind :
    ∀ (n : ℕ) {V : Type*} (T : SimpleGraph V) (U : Finset V), U.card = n → U.Nonempty →
      ∀ (hist : List V),
        (∀ σ : Strategy V,
          (∑ t ∈ U, optRandStrategyTargetProb T σ true hist U t) / (U.card : ℝ) ≤
            optRandSubsetAux T U true ∧
          (∑ t ∈ U, optRandStrategyTargetProb T σ false hist U t) / (U.card : ℝ) ≤
            optRandSubsetAux T U false) ∧
        ((∑ t ∈ U, optRandStrategyTargetProb T (greedyOptRandStrategy T) true hist U t) /
            (U.card : ℝ) = optRandSubsetAux T U true ∧
         (∑ t ∈ U, optRandStrategyTargetProb T (greedyOptRandStrategy T) false hist U t) /
            (U.card : ℝ) = optRandSubsetAux T U false) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V T U hcard hU hist; classical
    have hUpos : (0 : ℝ) < U.card := Nat.cast_pos.mpr hU.card_pos
    have htrue_sum : ∀ σ : Strategy V, (∑ t ∈ U, optRandStrategyTargetProb T σ true hist U t) =
        1 + ∑' C : (T.induce ((U : Set V) \ {(σ hist U hU).1})).ConnectedComponent,
          ∑ t ∈ subCompFinset T U (σ hist U hU).1 C,
            optRandStrategyTargetProb T σ false (hist ++ [(σ hist U hU).1])
              (subCompFinset T U (σ hist U hU).1 C) t := fun σ ↦ by
      rw [Finset.sum_congr rfl (fun t ht ↦ optRandStrategyTargetProb_true_of_mem T σ hist hU ht),
        sum_candidates_eq_add_tsum_subComp T (σ hist U hU).2 1
          (fun W t ↦ optRandStrategyTargetProb T σ false (hist ++ [(σ hist U hU).1]) W t)]
    have hfalse_sum : ∀ σ : Strategy V, (∑ t ∈ U, optRandStrategyTargetProb T σ false hist U t) =
        ∑ v ∈ U, (0 + ∑' C : (T.induce ((U : Set V) \ {v})).ConnectedComponent,
          ∑ t ∈ subCompFinset T U v C,
            optRandStrategyTargetProb T σ true (hist ++ [v]) (subCompFinset T U v C) t) /
          (U.card : ℝ) := fun σ ↦ by
      rw [Finset.sum_congr rfl (fun t ht ↦ optRandStrategyTargetProb_false_of_mem T σ hist ht),
        ← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
      exact Finset.sum_congr rfl fun v hv ↦ congrArg (· / (U.card : ℝ))
        (sum_candidates_eq_add_tsum_subComp T hv 0
          (fun W t ↦ optRandStrategyTargetProb T σ true (hist ++ [v]) W t))
    refine ⟨fun σ ↦ ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · let v := σ hist U hU
      refine le_trans ?_ ((optRandSubsetAux_true_eq_sup' T hU).symm ▸
        Finset.le_sup' (subsetMoveVal T U 1 (optRandSubsetAux T · false)) v.2)
      rw [subsetMoveVal_eq, div_le_div_iff_of_pos_right hUpos, htrue_sum σ,
        sum_candidates_const_eq_add_tsum_subComp T v.2 1 (optRandSubsetAux T · false)]
      gcongr 1 + ?_; refine tsum_subComp_le T U v.1 _ _ fun C ↦ ?_
      have hle := mul_le_mul_of_nonneg_left (((ih _ (hcard ▸ card_subCompFinset_lt T v.2 C) T _ rfl
        (subCompFinset_nonempty T U v.1 C) (hist ++ [v.1])).1 σ).2) (Nat.cast_nonneg (Nat.card C))
      rwa [natCard_mul_div_subComp] at hle
    · rw [hfalse_sum σ, optRandSubsetAux_false_eq_avg, div_le_div_iff_of_pos_right hUpos]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      rw [subsetMoveVal_eq, div_le_div_iff_of_pos_right hUpos,
        sum_candidates_const_eq_add_tsum_subComp T hv 0 (optRandSubsetAux T · true)]
      gcongr 0 + ?_; refine tsum_subComp_le T U v _ _ fun C ↦ ?_
      have hle := mul_le_mul_of_nonneg_left (((ih _ (hcard ▸ card_subCompFinset_lt T hv C)
        T _ rfl (subCompFinset_nonempty T U v C) (hist ++ [v])).1 σ).1)
        (Nat.cast_nonneg (Nat.card C))
      rwa [natCard_mul_div_subComp] at hle
    · let σStar := greedyOptRandStrategy T; let vStar := σStar hist U hU
      rw [← greedyOptRandStrategy_spec T hist hU, subsetMoveVal_eq, htrue_sum σStar,
        sum_candidates_const_eq_add_tsum_subComp T vStar.2 1 (optRandSubsetAux T · false)]
      congr 2; refine tsum_congr fun C ↦ ?_
      rw [← (ih _ (hcard ▸ card_subCompFinset_lt T vStar.2 C) T _ rfl
        (subCompFinset_nonempty T U vStar.1 C) (hist ++ [vStar.1])).2.2, natCard_mul_div_subComp]
    · let σStar := greedyOptRandStrategy T
      rw [hfalse_sum σStar, optRandSubsetAux_false_eq_avg]; congr 1
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [subsetMoveVal_eq,
        sum_candidates_const_eq_add_tsum_subComp T hv 0 (optRandSubsetAux T · true)]
      congr 2; refine tsum_congr fun C ↦ ?_
      rw [← (ih _ (hcard ▸ card_subCompFinset_lt T hv C) T _ rfl
        (subCompFinset_nonempty T U v C) (hist ++ [v])).2.1, natCard_mul_div_subComp]

/-- Optimal Strategy Theorem for the optimal-versus-random game: `optRandFirstWinProb T` and
`optRandSecondWinProb T` upper-bound every deterministic strategy `σ`, and a single deterministic
strategy `σ*` simultaneously attains both values. -/
theorem exists_optimalStrategy_optRand {V : Type*} [Fintype V] (T : SimpleGraph V) :
    (∀ σ : Strategy V, optRandFirstStrategyWinProb T σ ≤ optRandFirstWinProb T) ∧
    (∀ σ : Strategy V, optRandSecondStrategyWinProb T σ ≤ optRandSecondWinProb T) ∧
    ∃ σ : Strategy V,
      optRandFirstStrategyWinProb T σ = optRandFirstWinProb T ∧
      optRandSecondStrategyWinProb T σ = optRandSecondWinProb T := by
  by_cases hV : Nonempty V
  · have hind := optRand_strategy_subset_ind _ T Finset.univ rfl Finset.univ_nonempty []
    refine ⟨fun σ ↦ ?_, fun σ ↦ ?_, greedyOptRandStrategy T, ?_, ?_⟩
    · rw [optRandFirstWinProb, evalGraph_eq, optRandFirstStrategyWinProb, ← Finset.card_univ]
      exact (hind.1 σ).1
    · rw [optRandSecondWinProb, evalGraph_eq, optRandSecondStrategyWinProb, ← Finset.card_univ]
      exact (hind.1 σ).2
    · rw [optRandFirstWinProb, evalGraph_eq, optRandFirstStrategyWinProb, ← Finset.card_univ]
      exact hind.2.1
    · rw [optRandSecondWinProb, evalGraph_eq, optRandSecondStrategyWinProb, ← Finset.card_univ]
      exact hind.2.2
  · rw [not_nonempty_iff] at hV
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, greedyOptRandStrategy T, ?_, ?_⟩ <;>
      simp [optRandFirstWinProb, optRandSecondWinProb, evalGraph_eq,
        optRandSubsetAux_empty, optRandFirstStrategyWinProb, optRandSecondStrategyWinProb]

private lemma randRandSubsetAux_eq_avg_fixedTarget_ind :
    ∀ (n : ℕ) {V : Type*} (T : SimpleGraph V) (U : Finset V), U.card = n →
      randRandSubsetAux T U = (∑ t ∈ U, fixedTargetRandSubsetAux T U t) / (U.card : ℝ) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V T U hcard; classical
    by_cases hU : U.Nonempty
    · rw [randRandSubsetAux_eq_avg, Finset.sum_congr rfl (fun t ht ↦
        fixedTargetRandSubsetAux_of_mem T ht)]
      refine congrArg (· / (U.card : ℝ)) ?_
      rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [subsetMoveVal_eq]; refine congrArg (· / (U.card : ℝ)) ?_
      rw [sum_candidates_const_eq_add_tsum_subComp T hv 1 (fun W ↦ 1 - randRandSubsetAux T W),
        sum_candidates_eq_add_tsum_subComp T hv 1 (fun W t ↦ 1 - fixedTargetRandSubsetAux T W t)]
      congr 1; refine tsum_congr fun C ↦ ?_
      have hih := ih _ (hcard ▸ card_subCompFinset_lt T hv C) T _ rfl
      have hc : (Nat.card C : ℝ) = (subCompFinset T U v C).card := by
        exact_mod_cast (card_subCompFinset_eq_natCard T U v C).symm
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hih, mul_sub, mul_one,
        natCard_mul_div_subComp, hc]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU, randRandSubsetAux_eq_avg]; simp

/-- Uniform-target averaging identity: the win probability in the all-random game equals the
average of `fixedTargetRandWinProb T t` over all target vertices `t : V`. -/
theorem randRandWinProb_eq_avg_fixedTarget {V : Type*} [Fintype V] (T : SimpleGraph V) :
    randRandWinProb T = (∑ t : V, fixedTargetRandWinProb T t) / (Fintype.card V : ℝ) := by
  rw [randRandWinProb, evalGraph_eq, randRandSubsetAux_eq_avg_fixedTarget_ind _ T Finset.univ rfl,
    Finset.card_univ]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ (evalGraph_eq (fixedTargetRandSubsetAux T · t)).symm

end Papers.arxiv_2008_11543
