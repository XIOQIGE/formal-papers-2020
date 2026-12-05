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

public import Papers.arxiv_2008_11543.SemiRandomStarsPaths
public import Papers.arxiv_2008_11543.SmallTrees

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spider $[m, 1, 1]$ Evaluations and Suboptimality of All Leaves in the Semi-Random Game

This module formalizes, under standard Lean axioms, exact semi-random win probabilities on the
spider family $S_{m, 1, 1}$ for $m \in \{2, 3, 4, 5\}$ together with the nine-vertex tree
constructed from the five-vertex path by attaching two leaves to each endpoint, for which every
leaf is a strictly suboptimal initial move against a uniform-random opponent.

## Main declarations

- `Papers.arxiv_2008_11543.optRandFirstWinProb_spiderGraph_two_one_one`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_spiderGraph_two_one_one`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_spiderGraph_three_one_one`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_spiderGraph_three_one_one`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_spiderGraph_four_one_one`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_spiderGraph_four_one_one`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_spiderGraph_five_one_one`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_spiderGraph_five_one_one`:
  exact first- and second-player win probabilities on $S_{m, 1, 1}$ for $2 \le m \le 5$.
- `Papers.arxiv_2008_11543.fig5Tree`, `Papers.arxiv_2008_11543.fig5Tree_def`,
  `Papers.arxiv_2008_11543.fig5Tree_adj`, `Papers.arxiv_2008_11543.isTree_fig5Tree`,
  `Papers.arxiv_2008_11543.isLeafVertex_fig5Tree_iff`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_fig5Tree_center`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_fig5Tree_of_isLeafVertex`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_lt_of_isLeafVertex_fig5Tree`,
  `Papers.arxiv_2008_11543.exists_isTree_forall_isLeafVertex_suboptimal`:
  construction and analysis of the nine-vertex tree whose leaves are all strictly suboptimal initial
  moves in the semi-random game.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Section 4.3 Remark and Figure 6 (, lines 955–992):
  `fig5Tree`, `isTree_fig5Tree`, `isLeafVertex_fig5Tree_iff`,
  `optRandFirstMoveWinProb_fig5Tree_center`, `optRandSecondWinProb_spiderGraph_five_one_one`,
  `optRandFirstMoveWinProb_fig5Tree_of_isLeafVertex`,
  `optRandFirstMoveWinProb_lt_of_isLeafVertex_fig5Tree`, and
  `exists_isTree_forall_isLeafVertex_suboptimal`.
- Five-vertex spider evaluation used in small-order verification of Conjecture 4.9:
  `optRandFirstWinProb_spiderGraph_two_one_one` and `optRandSecondWinProb_spiderGraph_two_one_one`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Disjoint-Sum Component Helpers and the `[m, 1, 1]` Spider Family -/

section SumAndSpiderM11Helpers

private lemma sum_map_cc_eq_of_adj {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u v : V₁ ⊕ V₂} (h : (G₁ ⊕g G₂).Adj u v) :
    Sum.map G₁.connectedComponentMk G₂.connectedComponentMk u =
      Sum.map G₁.connectedComponentMk G₂.connectedComponentMk v := by
  cases u <;> cases v
  · exact congrArg Sum.inl (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (by simpa using h)))
  · simp at h
  · simp at h
  · exact congrArg Sum.inr (SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable (by simpa using h)))

private lemma sum_map_cc_eq_of_reachable {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u v : V₁ ⊕ V₂}
    (h : (G₁ ⊕g G₂).Reachable u v) :
    Sum.map G₁.connectedComponentMk G₂.connectedComponentMk u =
      Sum.map G₁.connectedComponentMk G₂.connectedComponentMk v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (sum_map_cc_eq_of_adj hadj).trans ih

private def ccSumEquiv {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.ConnectedComponent ⊕ G₂.ConnectedComponent ≃ (G₁ ⊕g G₂).ConnectedComponent where
  toFun
    | .inl C₁ => C₁.map SimpleGraph.Embedding.sumInl.toHom
    | .inr C₂ => C₂.map SimpleGraph.Embedding.sumInr.toHom
  invFun := SimpleGraph.ConnectedComponent.lift
    (Sum.map G₁.connectedComponentMk G₂.connectedComponentMk)
    fun _ _ p _ ↦ sum_map_cc_eq_of_reachable ⟨p⟩
  left_inv := fun | .inl C₁ => C₁.ind fun _ ↦ rfl | .inr C₂ => C₂.ind fun _ ↦ rfl
  right_inv C := C.ind fun x ↦ by cases x <;> rfl

private lemma not_inr_mem_ccSumInl {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₁ : G₁.ConnectedComponent) (b : V₂) :
    (G₁ ⊕g G₂).connectedComponentMk (.inr b) ≠ ccSumEquiv G₁ G₂ (.inl C₁) := by
  intro h
  have h1 := congrArg (ccSumEquiv G₁ G₂).symm h
  rw [Equiv.symm_apply_apply] at h1
  change Sum.inr (G₂.connectedComponentMk b) = Sum.inl C₁ at h1
  nomatch h1

private lemma not_inl_mem_ccSumInr {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₂ : G₂.ConnectedComponent) (a : V₁) :
    (G₁ ⊕g G₂).connectedComponentMk (.inl a) ≠ ccSumEquiv G₁ G₂ (.inr C₂) := by
  intro h
  have h1 := congrArg (ccSumEquiv G₁ G₂).symm h
  rw [Equiv.symm_apply_apply] at h1
  change Sum.inl (G₁.connectedComponentMk a) = Sum.inr C₂ at h1
  nomatch h1

private def ccSumInlIso {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₁ : G₁.ConnectedComponent) :
    C₁.toSimpleGraph ≃g (ccSumEquiv G₁ G₂ (.inl C₁)).toSimpleGraph where
  toEquiv :=
    { toFun := fun x ↦ ⟨.inl x.1,
        congrArg (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInl.toHom) x.2⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl a, ha => ⟨a, Sum.inl.inj <| by
            have h1 := congrArg (ccSumEquiv G₁ G₂).symm ha
            rwa [Equiv.symm_apply_apply] at h1⟩
        | .inr b, hb => False.elim (not_inr_mem_ccSumInl G₁ G₂ C₁ b hb)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl _, _ => rfl
        | .inr b, hb => False.elim (not_inr_mem_ccSumInl G₁ G₂ C₁ b hb) }
  map_rel_iff' := Iff.rfl

private def ccSumInrIso {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₂ : G₂.ConnectedComponent) :
    C₂.toSimpleGraph ≃g (ccSumEquiv G₁ G₂ (.inr C₂)).toSimpleGraph where
  toEquiv :=
    { toFun := fun y ↦ ⟨.inr y.1,
        congrArg (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInr.toHom) y.2⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inr b, hb => ⟨b, Sum.inr.inj <| by
            have h1 := congrArg (ccSumEquiv G₁ G₂).symm hb
            rwa [Equiv.symm_apply_apply] at h1⟩
        | .inl a, ha => False.elim (not_inl_mem_ccSumInr G₁ G₂ C₂ a ha)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inr _, _ => rfl
        | .inl a, ha => False.elim (not_inl_mem_ccSumInr G₁ G₂ C₂ a ha) }
  map_rel_iff' := Iff.rfl

private def ccCongrIso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) (C : G₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph :=
  ⟨C.isoEquivSupp φ, φ.map_rel_iff⟩

private def ccOfConnectedIso {W : Type*} {G : SimpleGraph W}
    (hG : G.Connected) (C : G.ConnectedComponent) : C.toSimpleGraph ≃g G := by
  have _ : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  exact ⟨⟨fun x ↦ x.1, fun w ↦ ⟨w, Subsingleton.elim (G.connectedComponentMk w) C⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma tsum_cc_of_connected {W : Type} [Fintype W] {G : SimpleGraph W}
    (hG : G.Connected) (F : ∀ {U : Type}, SimpleGraph U → ℝ)
    (hIso : ∀ {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]
      {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}, (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : G.ConnectedComponent, (Nat.card C : ℝ) * F C.toSimpleGraph) =
      (Fintype.card W : ℝ) * F G := by
  classical
  have _ : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  obtain ⟨w₀⟩ := hG.nonempty
  let C₀ := G.connectedComponentMk w₀
  let _ : Fintype C₀ := Fintype.ofFinite C₀
  let e₀ := ccOfConnectedIso hG C₀
  rw [tsum_eq_single C₀ (fun C hC ↦ absurd (Subsingleton.elim C C₀) hC),
    Nat.card_congr e₀.toEquiv, Nat.card_eq_fintype_card, hIso e₀]

private lemma tsum_cc_sum {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (F : ∀ {U : Type}, SimpleGraph U → ℝ)
    (hIso : ∀ {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]
      {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}, (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : (G₁ ⊕g G₂).ConnectedComponent, (Nat.card C : ℝ) * F C.toSimpleGraph) =
      (∑' C₁ : G₁.ConnectedComponent, (Nat.card C₁ : ℝ) * F C₁.toSimpleGraph) +
      (∑' C₂ : G₂.ConnectedComponent, (Nat.card C₂ : ℝ) * F C₂.toSimpleGraph) := by
  classical
  let ψ := ccSumEquiv G₁ G₂
  rw [← Equiv.tsum_eq ψ (fun D ↦ (Nat.card D : ℝ) * F D.toSimpleGraph)]
  let _ : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
  rw [tsum_fintype, Fintype.sum_sum_type, tsum_fintype, tsum_fintype]
  congr 1
  · refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
    let _ : Fintype C₁ := Fintype.ofFinite C₁
    let e₁ := ccSumInlIso G₁ G₂ C₁
    let _ : Fintype (ψ (.inl C₁)) := Fintype.ofEquiv C₁ e₁.toEquiv
    rw [← Nat.card_congr e₁.toEquiv, ← hIso e₁]
  · refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
    let _ : Fintype C₂ := Fintype.ofFinite C₂
    let e₂ := ccSumInrIso G₁ G₂ C₂
    let _ : Fintype (ψ (.inr C₂)) := Fintype.ofEquiv C₂ e₂.toEquiv
    rw [← Nat.card_congr e₂.toEquiv, ← hIso e₂]

private lemma tsum_cc_congr_iso {V₁ V₂ : Type} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    (F : ∀ {U : Type}, SimpleGraph U → ℝ)
    (hIso : ∀ {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]
      {H₁ : SimpleGraph U₁} {H₂ : SimpleGraph U₂}, (H₁ ≃g H₂) → F H₁ = F H₂) :
    (∑' C : G₁.ConnectedComponent, (Nat.card C : ℝ) * F C.toSimpleGraph) =
      ∑' D : G₂.ConnectedComponent, (Nat.card D : ℝ) * F D.toSimpleGraph := by
  classical
  rw [← Equiv.tsum_eq φ.connectedComponentEquiv (fun D ↦ (Nat.card D : ℝ) * F D.toSimpleGraph)]
  refine tsum_congr fun C ↦ ?_
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (φ.connectedComponentEquiv C) := Fintype.ofFinite _
  rw [Nat.card_congr (ccCongrIso φ C).toEquiv, hIso (ccCongrIso φ C)]

private lemma tsum_cc_pathGraph (m : ℕ) (F : ∀ {U : Type}, SimpleGraph U → ℝ)
    (hIso : ∀ {U₁ U₂ : Type} [Fintype U₁] [Fintype U₂]
      {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}, (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : (SimpleGraph.pathGraph m).ConnectedComponent,
        (Nat.card C : ℝ) * F C.toSimpleGraph) =
      (m : ℝ) * F (SimpleGraph.pathGraph m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have _ : IsEmpty (SimpleGraph.pathGraph 0).ConnectedComponent :=
      SimpleGraph.isEmpty_connectedComponent_iff.mpr inferInstance
    simp
  · rw [tsum_cc_of_connected (SimpleGraph.connected_pathGraph.mpr hm0) F hIso, Fintype.card_fin]

@[reducible] private def spiderM11Idx0 (m : ℕ) : Fin [m, 1, 1].length := ⟨0, Nat.zero_lt_succ 2⟩

@[reducible] private def spiderM11Idx1 (m : ℕ) : Fin [m, 1, 1].length :=
  ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩

@[reducible] private def spiderM11Idx2 (m : ℕ) : Fin [m, 1, 1].length :=
  ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

@[reducible] private def spiderM11Leg0 (m : ℕ) (j : Fin m) : SpiderVert [m, 1, 1] :=
  some ⟨spiderM11Idx0 m, j⟩

@[reducible] private def spiderM11Leaf1 (m : ℕ) : SpiderVert [m, 1, 1] :=
  some ⟨spiderM11Idx1 m, ⟨0, Nat.zero_lt_one⟩⟩

@[reducible] private def spiderM11Leaf2 (m : ℕ) : SpiderVert [m, 1, 1] :=
  some ⟨spiderM11Idx2 m, ⟨0, Nat.zero_lt_one⟩⟩

private def spiderM11ComplNoneToSum (m : ℕ) :
    ↥({(none : SpiderVert [m, 1, 1])}ᶜ : Set (SpiderVert [m, 1, 1])) →
      Fin m ⊕ (Fin 1 ⊕ Fin 1)
  | ⟨none, h⟩ => absurd rfl h
  | ⟨some ⟨⟨0, _⟩, j⟩, _⟩ => .inl j
  | ⟨some ⟨⟨1, _⟩, j⟩, _⟩ => .inr (.inl j)
  | ⟨some ⟨⟨2, _⟩, j⟩, _⟩ => .inr (.inr j)

private def spiderM11ComplNoneFromSum (m : ℕ) :
    Fin m ⊕ (Fin 1 ⊕ Fin 1) →
      ↥({(none : SpiderVert [m, 1, 1])}ᶜ : Set (SpiderVert [m, 1, 1]))
  | .inl j => ⟨spiderM11Leg0 m j, by simp⟩
  | .inr (.inl j) => ⟨some ⟨spiderM11Idx1 m, j⟩, by simp⟩
  | .inr (.inr j) => ⟨some ⟨spiderM11Idx2 m, j⟩, by simp⟩

private def spiderM11InduceComplNoneIso (m : ℕ) :
    (spiderGraph [m, 1, 1]).induce ({none}ᶜ : Set (SpiderVert [m, 1, 1])) ≃g
      SimpleGraph.pathGraph m ⊕g (SimpleGraph.pathGraph 1 ⊕g SimpleGraph.pathGraph 1) where
  toEquiv :=
    { toFun := spiderM11ComplNoneToSum m
      invFun := spiderM11ComplNoneFromSum m
      left_inv := by
        rintro ⟨(_ | ⟨i, j⟩), h⟩
        · exact absurd rfl h
        · fin_cases i <;> rfl
      right_inv := by
        rintro (j | (j | j)) <;> rfl }
  map_rel_iff' := by
    intro x y
    have hsymm : ∀ u v : Fin m ⊕ (Fin 1 ⊕ Fin 1),
        (SimpleGraph.pathGraph m ⊕g (SimpleGraph.pathGraph 1 ⊕g SimpleGraph.pathGraph 1)).Adj u v ↔
          (spiderGraph [m, 1, 1]).Adj (spiderM11ComplNoneFromSum m u).1
            (spiderM11ComplNoneFromSum m v).1 := by
      rintro (u | (u | u)) (v | (v | v))
      · simp [spiderM11ComplNoneFromSum, SimpleGraph.pathGraph_adj, spiderGraph_def]
      · simp [spiderM11ComplNoneFromSum, spiderGraph_def]
      · simp [spiderM11ComplNoneFromSum, spiderGraph_def]
      · simp [spiderM11ComplNoneFromSum, spiderGraph_def]
      · fin_cases u; fin_cases v
        simp [spiderM11ComplNoneFromSum]
      · simp [spiderM11ComplNoneFromSum, spiderGraph_def]
      · simp [spiderM11ComplNoneFromSum, spiderGraph_def]
      · simp [spiderM11ComplNoneFromSum, spiderGraph_def]
      · fin_cases u; fin_cases v
        simp [spiderM11ComplNoneFromSum]
    change _ ↔ (spiderGraph [m, 1, 1]).Adj x.1 y.1
    rw [hsymm]
    have hx : spiderM11ComplNoneFromSum m (spiderM11ComplNoneToSum m x) = x := by
      rcases x with ⟨_ | ⟨i, j⟩, h⟩
      · exact absurd rfl h
      · fin_cases i <;> rfl
    have hy : spiderM11ComplNoneFromSum m (spiderM11ComplNoneToSum m y) = y := by
      rcases y with ⟨_ | ⟨i, j⟩, h⟩
      · exact absurd rfl h
      · fin_cases i <;> rfl
    dsimp only [Equiv.coe_fn_mk]
    rw [hx, hy]

private def spiderM11ComplLeg0ToSum {m : ℕ} (j : Fin m) :
    ↥({spiderM11Leg0 m j}ᶜ : Set (SpiderVert [m, 1, 1])) →
      SpiderVert [(j : ℕ), 1, 1] ⊕ Fin (m - 1 - (j : ℕ))
  | ⟨none, _⟩ => .inl none
  | ⟨some ⟨⟨0, _⟩, q⟩, hq⟩ =>
      if hlt : (q : ℕ) < (j : ℕ) then .inl (spiderM11Leg0 (j : ℕ) ⟨(q : ℕ), hlt⟩)
      else .inr ⟨(q : ℕ) - ((j : ℕ) + 1), by
        have hq' : (q : ℕ) < m := q.isLt
        have hne : (q : ℕ) ≠ (j : ℕ) := fun h ↦
          hq (Set.mem_singleton_iff.mpr (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h)))))
        omega⟩
  | ⟨some ⟨⟨1, _⟩, q⟩, _⟩ => .inl (some ⟨spiderM11Idx1 (j : ℕ), q⟩)
  | ⟨some ⟨⟨2, _⟩, q⟩, _⟩ => .inl (some ⟨spiderM11Idx2 (j : ℕ), q⟩)

private def spiderM11ComplLeg0FromSum {m : ℕ} (j : Fin m) :
    SpiderVert [(j : ℕ), 1, 1] ⊕ Fin (m - 1 - (j : ℕ)) →
      ↥({spiderM11Leg0 m j}ᶜ : Set (SpiderVert [m, 1, 1]))
  | .inl none => ⟨none, by simp⟩
  | .inl (some ⟨⟨0, _⟩, q⟩) =>
      ⟨spiderM11Leg0 m ⟨(q : ℕ), lt_trans (show (q : ℕ) < (j : ℕ) from q.isLt) j.isLt⟩, fun h ↦ by
        have hq : (q : ℕ) = (j : ℕ) :=
          congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)
        have hlt : (q : ℕ) < (j : ℕ) := q.isLt
        omega⟩
  | .inl (some ⟨⟨1, _⟩, q⟩) => ⟨some ⟨spiderM11Idx1 m, q⟩, by simp⟩
  | .inl (some ⟨⟨2, _⟩, q⟩) => ⟨some ⟨spiderM11Idx2 m, q⟩, by simp⟩
  | .inr q =>
      ⟨spiderM11Leg0 m ⟨(j : ℕ) + 1 + (q : ℕ), by have := q.isLt; have := j.isLt; omega⟩,
        fun h ↦ by
          have hq : (j : ℕ) + 1 + (q : ℕ) = (j : ℕ) :=
            congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2)
          omega⟩

private lemma spiderM11ComplLeg0_left_inv {m : ℕ} (j : Fin m)
    (x : ↥({spiderM11Leg0 m j}ᶜ : Set (SpiderVert [m, 1, 1]))) :
    spiderM11ComplLeg0FromSum j (spiderM11ComplLeg0ToSum j x) = x := by
  rcases x with ⟨_ | ⟨i, q⟩, hx⟩
  · rfl
  · fin_cases i
    · dsimp only [spiderM11ComplLeg0ToSum]
      split_ifs with hlt
      · rfl
      · have hne : (q : ℕ) ≠ (j : ℕ) := fun h ↦
          hx (Set.mem_singleton_iff.mpr (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext h)))))
        refine Subtype.ext (congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
        dsimp [spiderM11ComplLeg0FromSum]
        omega
    · rfl
    · rfl

private lemma spiderM11ComplLeg0_right_inv {m : ℕ} (j : Fin m)
    (u : SpiderVert [(j : ℕ), 1, 1] ⊕ Fin (m - 1 - (j : ℕ))) :
    spiderM11ComplLeg0ToSum j (spiderM11ComplLeg0FromSum j u) = u := by
  rcases u with (_ | ⟨i, q⟩) | q
  · rfl
  · fin_cases i
    · dsimp only [spiderM11ComplLeg0FromSum, spiderM11ComplLeg0ToSum]
      have hq : (q : ℕ) < (j : ℕ) := q.isLt
      split_ifs with hlt
      · rcases q with ⟨qv, hqv⟩; rfl
      · exact (hlt hq).elim
    · rfl
    · rfl
  · dsimp only [spiderM11ComplLeg0FromSum, spiderM11ComplLeg0ToSum]
    split_ifs with hlt
    · omega
    · exact congrArg Sum.inr (Fin.ext (by simp))

private def spiderM11InduceComplLeg0Iso {m : ℕ} (j : Fin m) :
    (spiderGraph [m, 1, 1]).induce
        ({spiderM11Leg0 m j}ᶜ : Set (SpiderVert [m, 1, 1])) ≃g
      spiderGraph [(j : ℕ), 1, 1] ⊕g SimpleGraph.pathGraph (m - 1 - (j : ℕ)) where
  toEquiv :=
    { toFun := spiderM11ComplLeg0ToSum j
      invFun := spiderM11ComplLeg0FromSum j
      left_inv := spiderM11ComplLeg0_left_inv j
      right_inv := spiderM11ComplLeg0_right_inv j }
  map_rel_iff' := by
    intro x y
    have hsymm : ∀ u v : SpiderVert [(j : ℕ), 1, 1] ⊕ Fin (m - 1 - (j : ℕ)),
        (spiderGraph [(j : ℕ), 1, 1] ⊕g SimpleGraph.pathGraph (m - 1 - (j : ℕ))).Adj u v ↔
          (spiderGraph [m, 1, 1]).Adj
            (spiderM11ComplLeg0FromSum j u).1 (spiderM11ComplLeg0FromSum j v).1 := by
      rintro ((_ | ⟨i₁, q₁⟩) | q₁) ((_ | ⟨i₂, q₂⟩) | q₂)
      · simp [spiderM11ComplLeg0FromSum]
      · fin_cases i₂ <;> simp [spiderM11ComplLeg0FromSum, spiderGraph_def]
      · simp only [SimpleGraph.sum_adj, spiderM11ComplLeg0FromSum, spiderGraph_def, false_iff]
        omega
      · fin_cases i₁ <;> simp [spiderM11ComplLeg0FromSum, spiderGraph_def]
      · fin_cases i₁ <;> fin_cases i₂ <;>
          simp [spiderM11ComplLeg0FromSum, spiderGraph_def, Fin.ext_iff]
      · fin_cases i₁
        · simp only [SimpleGraph.sum_adj, spiderM11ComplLeg0FromSum, spiderGraph_def,
            true_and, false_iff]
          have hq₁ : (q₁ : ℕ) < (j : ℕ) := q₁.isLt
          omega
        · simp [spiderM11ComplLeg0FromSum, spiderGraph_def]
        · simp [spiderM11ComplLeg0FromSum, spiderGraph_def]
      · simp only [SimpleGraph.sum_adj, spiderM11ComplLeg0FromSum, spiderGraph_def, false_iff]
        omega
      · fin_cases i₂
        · simp only [SimpleGraph.sum_adj, spiderM11ComplLeg0FromSum, spiderGraph_def,
            true_and, false_iff]
          have hq₂ : (q₂ : ℕ) < (j : ℕ) := q₂.isLt
          omega
        · simp [spiderM11ComplLeg0FromSum, spiderGraph_def]
        · simp [spiderM11ComplLeg0FromSum, spiderGraph_def]
      · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.pathGraph_adj,
          spiderM11ComplLeg0FromSum, spiderGraph_def, true_and]
        omega
    change _ ↔ (spiderGraph [m, 1, 1]).Adj x.1 y.1
    rw [hsymm]
    dsimp only [Equiv.coe_fn_mk]
    rw [spiderM11ComplLeg0_left_inv j x, spiderM11ComplLeg0_left_inv j y]

private def spiderM11Leaf1ToPath (m : ℕ) :
    ↥({spiderM11Leaf1 m}ᶜ : Set (SpiderVert [m, 1, 1])) → Fin (m + 2)
  | ⟨none, _⟩ => ⟨1, by omega⟩
  | ⟨some ⟨⟨0, _⟩, q⟩, _⟩ => ⟨(q : ℕ) + 2, by have hq : (q : ℕ) < m := q.isLt; omega⟩
  | ⟨some ⟨⟨1, _⟩, ⟨0, _⟩⟩, h⟩ => absurd rfl h
  | ⟨some ⟨⟨2, _⟩, _⟩, _⟩ => ⟨0, by omega⟩

private def spiderM11Leaf1FromPath (m : ℕ) (k : Fin (m + 2)) :
    ↥({spiderM11Leaf1 m}ᶜ : Set (SpiderVert [m, 1, 1])) :=
  if _ : (k : ℕ) = 0 then ⟨spiderM11Leaf2 m, by simp [Fin.ext_iff]⟩
  else if _ : (k : ℕ) = 1 then ⟨none, by simp⟩
  else ⟨spiderM11Leg0 m ⟨(k : ℕ) - 2, by have := k.isLt; omega⟩, by simp⟩

private lemma spiderM11Leaf1_left_inv (m : ℕ)
    (x : ↥({spiderM11Leaf1 m}ᶜ : Set (SpiderVert [m, 1, 1]))) :
    spiderM11Leaf1FromPath m (spiderM11Leaf1ToPath m x) = x := by
  rcases x with ⟨_ | ⟨i, q⟩, h⟩
  · rfl
  · fin_cases i
    · simp [spiderM11Leaf1ToPath, spiderM11Leaf1FromPath]
    · have hq0 : (q : ℕ) = 0 := by have hlt : (q : ℕ) < 1 := q.isLt; omega
      rcases q with ⟨qv, hqv⟩; subst hq0; exact absurd rfl h
    · have hq0 : (q : ℕ) = 0 := by have hlt : (q : ℕ) < 1 := q.isLt; omega
      rcases q with ⟨qv, hqv⟩; subst hq0; rfl

private def spiderM11InduceComplLeaf1Iso (m : ℕ) :
    (spiderGraph [m, 1, 1]).induce
        ({spiderM11Leaf1 m}ᶜ : Set (SpiderVert [m, 1, 1])) ≃g SimpleGraph.pathGraph (m + 2) where
  toEquiv :=
    { toFun := spiderM11Leaf1ToPath m
      invFun := spiderM11Leaf1FromPath m
      left_inv := spiderM11Leaf1_left_inv m
      right_inv := by
        intro k
        dsimp only [spiderM11Leaf1FromPath]
        split_ifs with h0 h1
        · exact Fin.ext h0.symm
        · exact Fin.ext h1.symm
        · exact Fin.ext (by simp [spiderM11Leaf1ToPath]; omega) }
  map_rel_iff' := by
    intro x y
    have hsymm : ∀ a b : Fin (m + 2),
        (SimpleGraph.pathGraph (m + 2)).Adj a b ↔
          (spiderGraph [m, 1, 1]).Adj
            (spiderM11Leaf1FromPath m a).1 (spiderM11Leaf1FromPath m b).1 := by
      intro a b
      have ha_lt : (a : ℕ) < m + 2 := a.isLt
      have hb_lt : (b : ℕ) < m + 2 := b.isLt
      rw [SimpleGraph.pathGraph_adj, spiderGraph_def]
      dsimp only [spiderM11Leaf1FromPath]
      by_cases ha0 : (a : ℕ) = 0 <;> by_cases ha1 : (a : ℕ) = 1 <;>
        by_cases hb0 : (b : ℕ) = 0 <;> by_cases hb1 : (b : ℕ) = 1 <;>
        simp only [ha0, ha1, hb0, hb1, ↓reduceDIte]
      all_goals
        try (exact (by omega : False).elim)
      · simp
      · simp
      · simp only [Fin.ext_iff]; omega
      · simp
      · simp
      · dsimp; omega
      · simp only [Fin.ext_iff]; omega
      · dsimp; omega
      · simp only [true_and]; omega
    change _ ↔ (spiderGraph [m, 1, 1]).Adj x.1 y.1
    rw [hsymm]
    dsimp only [Equiv.coe_fn_mk]
    rw [spiderM11Leaf1_left_inv m x, spiderM11Leaf1_left_inv m y]

private lemma spiderM11_compl_leaf2_iso_path (m : ℕ) :
    Nonempty ((spiderGraph [m, 1, 1]).induce
        ({spiderM11Leaf2 m}ᶜ : Set (SpiderVert [m, 1, 1])) ≃g SimpleGraph.pathGraph (m + 2)) := by
  let φ : spiderGraph [m, 1, 1] ≃g spiderGraph [m, 1, 1] :=
    { toEquiv :=
        { toFun := fun
            | none => none
            | some ⟨⟨0, _⟩, q⟩ => spiderM11Leg0 m q
            | some ⟨⟨1, _⟩, q⟩ => some ⟨spiderM11Idx2 m, q⟩
            | some ⟨⟨2, _⟩, q⟩ => some ⟨spiderM11Idx1 m, q⟩
          invFun := fun
            | none => none
            | some ⟨⟨0, _⟩, q⟩ => spiderM11Leg0 m q
            | some ⟨⟨1, _⟩, q⟩ => some ⟨spiderM11Idx2 m, q⟩
            | some ⟨⟨2, _⟩, q⟩ => some ⟨spiderM11Idx1 m, q⟩
          left_inv := fun | none => rfl | some ⟨i, q⟩ => by fin_cases i <;> rfl
          right_inv := fun | none => rfl | some ⟨i, q⟩ => by fin_cases i <;> rfl }
      map_rel_iff' := by
        rintro (_ | ⟨i₁, q₁⟩) (_ | ⟨i₂, q₂⟩)
        · simp
        · fin_cases i₂ <;> simp [spiderGraph_def]
        · fin_cases i₁ <;> simp [spiderGraph_def]
        · fin_cases i₁ <;> fin_cases i₂ <;> simp [spiderGraph_def, Fin.ext_iff] }
  let ψ : (spiderGraph [m, 1, 1]).induce ({spiderM11Leaf2 m}ᶜ : Set (SpiderVert [m, 1, 1])) ≃g
      (spiderGraph [m, 1, 1]).induce ({spiderM11Leaf1 m}ᶜ : Set (SpiderVert [m, 1, 1])) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨φ x.1, fun h ↦ x.2 (φ.injective (h.trans rfl))⟩
          invFun := fun y ↦ ⟨φ.symm y.1, fun h ↦ y.2 (φ.symm.injective (h.trans rfl))⟩
          left_inv := fun x ↦ Subtype.ext (φ.left_inv x.1)
          right_inv := fun y ↦ Subtype.ext (φ.right_inv y.1) }
      map_rel_iff' := φ.map_rel_iff }
  exact ⟨ψ.trans (spiderM11InduceComplLeaf1Iso m)⟩

private lemma ncard_neighborSet_spiderM11_leaf1 (m : ℕ) :
    ((spiderGraph [m, 1, 1]).neighborSet (spiderM11Leaf1 m)).ncard = 1 := by
  have hset : (spiderGraph [m, 1, 1]).neighborSet (spiderM11Leaf1 m) = {none} := by
    ext (_ | ⟨i, q⟩)
    · simp [spiderGraph_def]
    · fin_cases i
      · simp [spiderGraph_def]
      · have hq0 : (q : ℕ) = 0 := by have hq : (q : ℕ) < 1 := q.isLt; omega
        rcases q with ⟨qv, hqv⟩; subst hq0
        simp [spiderGraph_def]
      · simp [spiderGraph_def, Fin.ext_iff]
  rw [hset, Set.ncard_singleton]

private lemma ncard_neighborSet_spiderM11_leaf2 (m : ℕ) :
    ((spiderGraph [m, 1, 1]).neighborSet (spiderM11Leaf2 m)).ncard = 1 := by
  have hset : (spiderGraph [m, 1, 1]).neighborSet (spiderM11Leaf2 m) = {none} := by
    ext (_ | ⟨i, q⟩)
    · simp [spiderGraph_def]
    · fin_cases i
      · simp [spiderGraph_def]
      · simp [spiderGraph_def, Fin.ext_iff]
      · have hq0 : (q : ℕ) = 0 := by have hq : (q : ℕ) < 1 := q.isLt; omega
        rcases q with ⟨qv, hqv⟩; subst hq0
        simp [spiderGraph_def]
  rw [hset, Set.ncard_singleton]

private lemma optRandFirstMoveWinProb_spiderM11_none (m : ℕ) :
    optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) none =
      1 / ((m : ℝ) + 3) +
        (m : ℝ) / ((m : ℝ) + 3) * optRandSecondWinProb (SimpleGraph.pathGraph m) := by
  rw [optRandFirstMoveWinProb_eq, card_spiderVert,
    tsum_cc_congr_iso (spiderM11InduceComplNoneIso m) optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_sum _ _ optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_sum _ _ optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_pathGraph m optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_pathGraph 1 optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e),
    optRandSecondWinProb_of_card_eq_one (SimpleGraph.pathGraph 1) (Fintype.card_fin 1)]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma optRandSecondMoveWinProb_spiderM11_none (m : ℕ) :
    optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) none =
      (m : ℝ) / ((m : ℝ) + 3) * optRandFirstWinProb (SimpleGraph.pathGraph m) +
        2 / ((m : ℝ) + 3) := by
  rw [optRandSecondMoveWinProb_eq, card_spiderVert,
    tsum_cc_congr_iso (spiderM11InduceComplNoneIso m) optRandFirstWinProb
      (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_sum _ _ optRandFirstWinProb (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_sum _ _ optRandFirstWinProb (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_pathGraph m optRandFirstWinProb (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_pathGraph 1 optRandFirstWinProb (fun e ↦ Iso.optRandFirstWinProb_eq e),
    optRandFirstWinProb_of_card_eq_one (SimpleGraph.pathGraph 1) (Fintype.card_fin 1)]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma optRandFirstMoveWinProb_spiderM11_leg0 {m : ℕ} (j : Fin m) :
    optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leg0 m j) =
      1 / ((m : ℝ) + 3) +
        ((j : ℝ) + 3) / ((m : ℝ) + 3) * optRandSecondWinProb (spiderGraph [(j : ℕ), 1, 1]) +
        ((m : ℝ) - 1 - (j : ℝ)) / ((m : ℝ) + 3) *
          optRandSecondWinProb (SimpleGraph.pathGraph (m - 1 - (j : ℕ))) := by
  rw [optRandFirstMoveWinProb_eq, card_spiderVert,
    tsum_cc_congr_iso (spiderM11InduceComplLeg0Iso j) optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_sum _ _ optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_of_connected (isTree_spiderGraph [(j : ℕ), 1, 1]).connected optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_pathGraph (m - 1 - (j : ℕ)) optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    card_spiderVert]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  have hsumj : 1 + [(j : ℕ), 1, 1].sum = (j : ℕ) + 3 := by simp; omega
  have hj1 : (j : ℕ) ≤ m - 1 := Nat.le_pred_of_lt j.isLt
  have hm1 : 1 ≤ m := by have := j.isLt; omega
  rw [hsum, hsumj, Nat.cast_sub hj1, Nat.cast_sub hm1, Nat.cast_one]
  push_cast
  ring

private lemma optRandSecondMoveWinProb_spiderM11_leg0 {m : ℕ} (j : Fin m) :
    optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leg0 m j) =
      ((j : ℝ) + 3) / ((m : ℝ) + 3) * optRandFirstWinProb (spiderGraph [(j : ℕ), 1, 1]) +
        ((m : ℝ) - 1 - (j : ℝ)) / ((m : ℝ) + 3) *
          optRandFirstWinProb (SimpleGraph.pathGraph (m - 1 - (j : ℕ))) := by
  rw [optRandSecondMoveWinProb_eq, card_spiderVert,
    tsum_cc_congr_iso (spiderM11InduceComplLeg0Iso j) optRandFirstWinProb
      (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_sum _ _ optRandFirstWinProb (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_of_connected (isTree_spiderGraph [(j : ℕ), 1, 1]).connected optRandFirstWinProb
      (fun e ↦ Iso.optRandFirstWinProb_eq e),
    tsum_cc_pathGraph (m - 1 - (j : ℕ)) optRandFirstWinProb
      (fun e ↦ Iso.optRandFirstWinProb_eq e),
    card_spiderVert]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  have hsumj : 1 + [(j : ℕ), 1, 1].sum = (j : ℕ) + 3 := by simp; omega
  have hj1 : (j : ℕ) ≤ m - 1 := Nat.le_pred_of_lt j.isLt
  have hm1 : 1 ≤ m := by have := j.isLt; omega
  rw [hsum, hsumj, Nat.cast_sub hj1, Nat.cast_sub hm1, Nat.cast_one]
  push_cast
  ring

private lemma optRandFirstMoveWinProb_spiderM11_leaf1 (m : ℕ) :
    optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf1 m) =
      1 / ((m : ℝ) + 3) +
        ((m : ℝ) + 2) / ((m : ℝ) + 3) *
          optRandSecondWinProb (SimpleGraph.pathGraph (m + 2)) := by
  rw [optRandFirstMoveWinProb_of_ncard_neighborSet_eq_one (isTree_spiderGraph _)
      (ncard_neighborSet_spiderM11_leaf1 m),
    card_spiderVert, Iso.optRandSecondWinProb_eq (spiderM11InduceComplLeaf1Iso m)]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma optRandFirstMoveWinProb_spiderM11_leaf2 (m : ℕ) :
    optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf2 m) =
      1 / ((m : ℝ) + 3) +
        ((m : ℝ) + 2) / ((m : ℝ) + 3) *
          optRandSecondWinProb (SimpleGraph.pathGraph (m + 2)) := by
  obtain ⟨e⟩ := spiderM11_compl_leaf2_iso_path m
  rw [optRandFirstMoveWinProb_of_ncard_neighborSet_eq_one (isTree_spiderGraph _)
      (ncard_neighborSet_spiderM11_leaf2 m),
    card_spiderVert, Iso.optRandSecondWinProb_eq e]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma optRandSecondMoveWinProb_spiderM11_leaf1 (m : ℕ) :
    optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf1 m) =
      ((m : ℝ) + 2) / ((m : ℝ) + 3) *
        optRandFirstWinProb (SimpleGraph.pathGraph (m + 2)) := by
  rw [optRandSecondMoveWinProb_of_ncard_neighborSet_eq_one (isTree_spiderGraph _)
      (ncard_neighborSet_spiderM11_leaf1 m),
    card_spiderVert, Iso.optRandFirstWinProb_eq (spiderM11InduceComplLeaf1Iso m)]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma optRandSecondMoveWinProb_spiderM11_leaf2 (m : ℕ) :
    optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf2 m) =
      ((m : ℝ) + 2) / ((m : ℝ) + 3) *
        optRandFirstWinProb (SimpleGraph.pathGraph (m + 2)) := by
  obtain ⟨e⟩ := spiderM11_compl_leaf2_iso_path m
  rw [optRandSecondMoveWinProb_of_ncard_neighborSet_eq_one (isTree_spiderGraph _)
      (ncard_neighborSet_spiderM11_leaf2 m),
    card_spiderVert, Iso.optRandFirstWinProb_eq e]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma sum_spiderVert_m11 (m : ℕ) (f : SpiderVert [m, 1, 1] → ℝ) :
    (∑ v : SpiderVert [m, 1, 1], f v) =
      f none + (∑ j : Fin m, f (spiderM11Leg0 m j)) +
        f (spiderM11Leaf1 m) + f (spiderM11Leaf2 m) := by
  rw [Fintype.sum_option, Fintype.sum_sigma]
  change f none + (∑ i : Fin 3, ∑ j : Fin ([m, 1, 1].get i), f (some ⟨i, j⟩)) = _
  rw [Fin.sum_univ_three]
  change f none + (((∑ j : Fin m, f (spiderM11Leg0 m j)) +
    (∑ j : Fin 1, f (some ⟨spiderM11Idx1 m, j⟩))) +
      (∑ j : Fin 1, f (some ⟨spiderM11Idx2 m, j⟩))) = _
  simp only [Fin.sum_univ_one]
  change f none + (((∑ j : Fin m, f (spiderM11Leg0 m j)) +
    f (spiderM11Leaf1 m)) + f (spiderM11Leaf2 m)) = _
  ring

private lemma optRandFirstWinProb_spiderM11_eq_sup {m : ℕ} (hm : 0 < m) :
    optRandFirstWinProb (spiderGraph [m, 1, 1]) =
      max (max (optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) none)
          (optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf1 m)))
        (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm))
          fun j : Fin m ↦ optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leg0 m j)) := by
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [optRandFirstWinProb_eq_sup']
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun v _ ↦ ?_
    rcases v with _ | ⟨i, j⟩
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · fin_cases i
      · exact le_trans (Finset.le_sup' (fun k : Fin m ↦
          optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leg0 m k)) (Finset.mem_univ j))
          (le_max_right _ _)
      · have hj0 : (j : ℕ) = 0 := by have hlt : (j : ℕ) < 1 := j.isLt; omega
        rcases j with ⟨jv, hjv⟩
        subst hj0
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · have hj0 : (j : ℕ) = 0 := by have hlt : (j : ℕ) < 1 := j.isLt; omega
        rcases j with ⟨jv, hjv⟩
        subst hj0
        have heq : optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf2 m) =
            optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf1 m) := by
          rw [optRandFirstMoveWinProb_spiderM11_leaf2, optRandFirstMoveWinProb_spiderM11_leaf1]
        change optRandFirstMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf2 m) ≤ _
        rw [heq]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
  · refine max_le (max_le (Finset.le_sup' _ (Finset.mem_univ _))
        (Finset.le_sup' _ (Finset.mem_univ _))) ?_
    exact Finset.sup'_le _ _ fun _ _ ↦ Finset.le_sup' _ (Finset.mem_univ _)

private lemma sup'_univ_fin_one (h : (Finset.univ : Finset (Fin 1)).Nonempty)
    (f : Fin 1 → ℝ) : Finset.univ.sup' h f = f 0 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; exact le_rfl)
    (Finset.le_sup' f (Finset.mem_univ 0))

private lemma sup'_univ_fin_succ {n : ℕ} (hn : 0 < n)
    (h : (Finset.univ : Finset (Fin (n + 1))).Nonempty) (f : Fin (n + 1) → ℝ) :
    Finset.univ.sup' h f =
      max (f 0) (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun i : Fin n ↦ f i.succ) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    refine Fin.cases (le_max_left _ _) (fun k ↦ le_trans ?_ (le_max_right _ _)) i
    exact Finset.le_sup' (fun j : Fin n ↦ f j.succ) (Finset.mem_univ k)
  · refine max_le (Finset.le_sup' f (Finset.mem_univ 0)) ?_
    exact Finset.sup'_le _ _ fun k _ ↦ Finset.le_sup' f (Finset.mem_univ k.succ)

private lemma optRandSecondWinProb_spiderM11_eq_avg (m : ℕ) :
    optRandSecondWinProb (spiderGraph [m, 1, 1]) =
      1 / ((m : ℝ) + 3) *
        (optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) none +
          (∑ j : Fin m, optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leg0 m j)) +
          2 * optRandSecondMoveWinProb (spiderGraph [m, 1, 1]) (spiderM11Leaf1 m)) := by
  rw [optRandSecondWinProb_eq_avg, card_spiderVert, sum_spiderVert_m11,
    optRandSecondMoveWinProb_spiderM11_leaf2, ← optRandSecondMoveWinProb_spiderM11_leaf1]
  have hsum : 1 + [m, 1, 1].sum = m + 3 := by simp; omega
  rw [hsum]
  push_cast
  ring

private lemma optRandFirstWinProb_pathGraph_succ (k : ℕ) :
    optRandFirstWinProb (SimpleGraph.pathGraph (k + 1)) = pathOptFirstSeq (k + 1) :=
  optRandFirstWinProb_pathGraph (Nat.succ_pos k)

private lemma optRandSecondWinProb_pathGraph_succ (k : ℕ) :
    optRandSecondWinProb (SimpleGraph.pathGraph (k + 1)) = pathOptSecondSeq (k + 1) :=
  optRandSecondWinProb_pathGraph (Nat.succ_pos k)

private lemma optRandWinProb_spiderGraph_zero_one_one :
    optRandFirstWinProb (spiderGraph [0, 1, 1]) = 2 / 3 ∧
    optRandSecondWinProb (spiderGraph [0, 1, 1]) = 4 / 9 := by
  have hcard : Fintype.card (SpiderVert [0, 1, 1]) = 3 := by rw [card_spiderVert]; decide
  obtain ⟨e⟩ := nonempty_iso_pathGraph_of_card_le_three (isTree_spiderGraph [0, 1, 1]) (by omega)
  rw [hcard] at e
  exact ⟨(optRandFirstWinProb_of_iso_pathGraph e (by decide)).trans
      (by simp [pathOptFirstSeq_three]),
    (optRandSecondWinProb_of_iso_pathGraph e (by decide)).trans
      (by simp [pathOptSecondSeq_three])⟩

private lemma optRandWinProb_spiderGraph_one_one_one :
    optRandFirstWinProb (spiderGraph [1, 1, 1]) = 7 / 12 ∧
    optRandSecondWinProb (spiderGraph [1, 1, 1]) = 9 / 16 := by
  have hcard : Fintype.card (SpiderVert [1, 1, 1]) = 4 := by rw [card_spiderVert]; decide
  have hℓ : limbNumber (spiderGraph [1, 1, 1]) 1 = 3 := by
    rw [limbNumber_spiderGraph (by decide) (by decide)]; decide
  obtain ⟨e⟩ := nonempty_iso_starTree_of_limbNumber_one_eq_sub_one
    (isTree_spiderGraph [1, 1, 1]) (by omega)
  rw [hcard] at e
  exact ⟨(Iso.optRandFirstWinProb_eq e).trans optRandFirstWinProb_starTree_four,
    (Iso.optRandSecondWinProb_eq e).trans optRandSecondWinProb_starTree_four⟩

/-- Exact first-player win probability on `spiderGraph [2, 1, 1]` against a random opponent:
`13 / 20`. -/
theorem optRandFirstWinProb_spiderGraph_two_one_one :
    optRandFirstWinProb (spiderGraph [2, 1, 1]) = 13 / 20 := by
  rw [optRandFirstWinProb_spiderM11_eq_sup (by decide),
    optRandFirstMoveWinProb_spiderM11_none, optRandFirstMoveWinProb_spiderM11_leaf1,
    sup'_univ_fin_succ (by decide), sup'_univ_fin_one]
  simp only [Fin.val_zero, Fin.val_succ, optRandFirstMoveWinProb_spiderM11_leg0]
  norm_num [optRandSecondWinProb_pathGraph_succ, pathOptSecondSeq_one, pathOptSecondSeq_two,
    pathOptSecondSeq_four, optRandWinProb_spiderGraph_zero_one_one.2,
    optRandWinProb_spiderGraph_one_one_one.2]

/-- Exact second-player win probability on `spiderGraph [2, 1, 1]` against a random opponent:
`13 / 25`. -/
theorem optRandSecondWinProb_spiderGraph_two_one_one :
    optRandSecondWinProb (spiderGraph [2, 1, 1]) = 13 / 25 := by
  rw [optRandSecondWinProb_spiderM11_eq_avg, optRandSecondMoveWinProb_spiderM11_none,
    optRandSecondMoveWinProb_spiderM11_leaf1, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, optRandSecondMoveWinProb_spiderM11_leg0]
  norm_num [optRandFirstWinProb_pathGraph_succ, pathOptFirstSeq_one, pathOptFirstSeq_two,
    pathOptFirstSeq_four, optRandWinProb_spiderGraph_zero_one_one.1,
    optRandWinProb_spiderGraph_one_one_one.1]

/-- Exact first-player win probability on `spiderGraph [3, 1, 1]` against a random opponent:
`3 / 5`. -/
theorem optRandFirstWinProb_spiderGraph_three_one_one :
    optRandFirstWinProb (spiderGraph [3, 1, 1]) = 3 / 5 := by
  rw [optRandFirstWinProb_spiderM11_eq_sup (by decide),
    optRandFirstMoveWinProb_spiderM11_none, optRandFirstMoveWinProb_spiderM11_leaf1,
    sup'_univ_fin_succ (by decide), sup'_univ_fin_succ (by decide), sup'_univ_fin_one]
  simp only [optRandFirstMoveWinProb_spiderM11_leg0, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
  norm_num [optRandSecondWinProb_pathGraph_succ, pathOptSecondSeq_one, pathOptSecondSeq_two,
    pathOptSecondSeq_three, pathOptSecondSeq_five, optRandWinProb_spiderGraph_zero_one_one.2,
    optRandWinProb_spiderGraph_one_one_one.2, optRandSecondWinProb_spiderGraph_two_one_one]

/-- Exact second-player win probability on `spiderGraph [3, 1, 1]` against a random opponent:
`235 / 432`. -/
theorem optRandSecondWinProb_spiderGraph_three_one_one :
    optRandSecondWinProb (spiderGraph [3, 1, 1]) = 235 / 432 := by
  rw [optRandSecondWinProb_spiderM11_eq_avg, optRandSecondMoveWinProb_spiderM11_none,
    optRandSecondMoveWinProb_spiderM11_leaf1, Fin.sum_univ_three]
  simp only [optRandSecondMoveWinProb_spiderM11_leg0, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [optRandFirstWinProb_pathGraph_succ, pathOptFirstSeq_one, pathOptFirstSeq_two,
    pathOptFirstSeq_three, pathOptFirstSeq_five, optRandWinProb_spiderGraph_zero_one_one.1,
    optRandWinProb_spiderGraph_one_one_one.1, optRandFirstWinProb_spiderGraph_two_one_one]

/-- Exact first-player win probability on `spiderGraph [4, 1, 1]` against a random opponent:
`307 / 504`. -/
theorem optRandFirstWinProb_spiderGraph_four_one_one :
    optRandFirstWinProb (spiderGraph [4, 1, 1]) = 307 / 504 := by
  rw [optRandFirstWinProb_spiderM11_eq_sup (by decide),
    optRandFirstMoveWinProb_spiderM11_none, optRandFirstMoveWinProb_spiderM11_leaf1,
    sup'_univ_fin_succ (by decide), sup'_univ_fin_succ (by decide),
    sup'_univ_fin_succ (by decide), sup'_univ_fin_one]
  simp only [optRandFirstMoveWinProb_spiderM11_leg0, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
  norm_num [optRandSecondWinProb_pathGraph_succ, pathOptSecondSeq_one, pathOptSecondSeq_two,
    pathOptSecondSeq_three, pathOptSecondSeq_four, pathOptSecondSeq_six,
    optRandWinProb_spiderGraph_zero_one_one.2, optRandWinProb_spiderGraph_one_one_one.2,
    optRandSecondWinProb_spiderGraph_two_one_one, optRandSecondWinProb_spiderGraph_three_one_one]

/-- Exact second-player win probability on `spiderGraph [4, 1, 1]` against a random opponent:
`319 / 588`. -/
theorem optRandSecondWinProb_spiderGraph_four_one_one :
    optRandSecondWinProb (spiderGraph [4, 1, 1]) = 319 / 588 := by
  rw [optRandSecondWinProb_spiderM11_eq_avg, optRandSecondMoveWinProb_spiderM11_none,
    optRandSecondMoveWinProb_spiderM11_leaf1, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [optRandSecondMoveWinProb_spiderM11_leg0, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
  norm_num [optRandFirstWinProb_pathGraph_succ, pathOptFirstSeq_one, pathOptFirstSeq_two,
    pathOptFirstSeq_three, pathOptFirstSeq_four, pathOptFirstSeq_six,
    optRandWinProb_spiderGraph_zero_one_one.1, optRandWinProb_spiderGraph_one_one_one.1,
    optRandFirstWinProb_spiderGraph_two_one_one, optRandFirstWinProb_spiderGraph_three_one_one]

/-- Exact first-player win probability on `spiderGraph [5, 1, 1]` against a random opponent:
`403 / 672`. -/
theorem optRandFirstWinProb_spiderGraph_five_one_one :
    optRandFirstWinProb (spiderGraph [5, 1, 1]) = 403 / 672 := by
  rw [optRandFirstWinProb_spiderM11_eq_sup (by decide),
    optRandFirstMoveWinProb_spiderM11_none, optRandFirstMoveWinProb_spiderM11_leaf1,
    sup'_univ_fin_succ (by decide), sup'_univ_fin_succ (by decide),
    sup'_univ_fin_succ (by decide), sup'_univ_fin_succ (by decide), sup'_univ_fin_one]
  simp only [optRandFirstMoveWinProb_spiderM11_leg0, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
  norm_num [optRandSecondWinProb_pathGraph_succ, pathOptSecondSeq_one, pathOptSecondSeq_two,
    pathOptSecondSeq_three, pathOptSecondSeq_four, pathOptSecondSeq_five, pathOptSecondSeq_seven,
    optRandWinProb_spiderGraph_zero_one_one.2, optRandWinProb_spiderGraph_one_one_one.2,
    optRandSecondWinProb_spiderGraph_two_one_one, optRandSecondWinProb_spiderGraph_three_one_one,
    optRandSecondWinProb_spiderGraph_four_one_one]

/-- Exact second-player win probability on `spiderGraph [5, 1, 1]` against a random opponent:
`12601 / 23040`. -/
theorem optRandSecondWinProb_spiderGraph_five_one_one :
    optRandSecondWinProb (spiderGraph [5, 1, 1]) = 12601 / 23040 := by
  rw [optRandSecondWinProb_spiderM11_eq_avg, optRandSecondMoveWinProb_spiderM11_none,
    optRandSecondMoveWinProb_spiderM11_leaf1, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [optRandSecondMoveWinProb_spiderM11_leg0, Fin.val_zero, Fin.val_succ, Nat.reduceAdd]
  norm_num [optRandFirstWinProb_pathGraph_succ, pathOptFirstSeq_one, pathOptFirstSeq_two,
    pathOptFirstSeq_three, pathOptFirstSeq_four, pathOptFirstSeq_five, pathOptFirstSeq_seven,
    optRandWinProb_spiderGraph_zero_one_one.1, optRandWinProb_spiderGraph_one_one_one.1,
    optRandFirstWinProb_spiderGraph_two_one_one, optRandFirstWinProb_spiderGraph_three_one_one,
    optRandFirstWinProb_spiderGraph_four_one_one]

/-! ### 2. The Nine-Vertex Tree Whose Leaves Are All Strictly Suboptimal -/

/-- The nine-vertex tree formed from the path `2 - 3 - 4 - 5 - 6` (with central vertex `4`) by
attaching two leaves `0, 1` to `2` and two leaves `7, 8` to `6`. -/
@[expose] def fig5Tree : SimpleGraph (Fin 9) :=
  SimpleGraph.fromRel fun u v : Fin 9 ↦
    ((u = 0 ∨ u = 1) ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ (v = 7 ∨ v = 8))

/-- Definitional unfolding of `fig5Tree`. -/
theorem fig5Tree_def :
    fig5Tree = SimpleGraph.fromRel fun u v : Fin 9 ↦
      ((u = 0 ∨ u = 1) ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ (v = 7 ∨ v = 8)) :=
  rfl

/-- Explicit adjacency characterization for `fig5Tree`. -/
@[simp, grind =]
theorem fig5Tree_adj {u v : Fin 9} :
    fig5Tree.Adj u v ↔
      u ≠ v ∧ ((((u = 0 ∨ u = 1) ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ (v = 7 ∨ v = 8))) ∨
      (((v = 0 ∨ v = 1) ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 4) ∨
        (v = 4 ∧ u = 5) ∨ (v = 5 ∧ u = 6) ∨ (v = 6 ∧ (u = 7 ∨ u = 8)))) := by
  simp [fig5Tree, SimpleGraph.fromRel]

/-- Decidability of adjacency in `fig5Tree`. -/
instance instDecidableRelFig5TreeAdj : DecidableRel fig5Tree.Adj :=
  fun _ _ ↦ decidable_of_iff' _ fig5Tree_adj

/-- `fig5Tree` is a tree on `Fin 9`. -/
theorem isTree_fig5Tree : fig5Tree.IsTree :=
  isTree_of_parent_depth (G := fig5Tree) 4 ![2, 2, 3, 4, 4, 4, 5, 6, 6]
    ![3, 3, 2, 1, 0, 1, 2, 3, 3] (by decide) (by decide) (by decide)

/-- The leaves of `fig5Tree` are precisely vertices `0`, `1`, `7`, and `8`. -/
theorem isLeafVertex_fig5Tree_iff (v : Fin 9) :
    IsLeafVertex fig5Tree v ↔ v = 0 ∨ v = 1 ∨ v = 7 ∨ v = 8 := by
  rw [isLeafVertex_iff_degree_eq_one]
  revert v
  decide

private def fig5ComplCenterToSum :
    ↥({(4 : Fin 9)}ᶜ : Set (Fin 9)) → Fin 4 ⊕ Fin 4
  | ⟨0, _⟩ => .inl 1
  | ⟨1, _⟩ => .inl 2
  | ⟨2, _⟩ => .inl 0
  | ⟨3, _⟩ => .inl 3
  | ⟨4, h⟩ => absurd rfl h
  | ⟨5, _⟩ => .inr 1
  | ⟨6, _⟩ => .inr 0
  | ⟨7, _⟩ => .inr 2
  | ⟨8, _⟩ => .inr 3

private def fig5ComplCenterFromSum :
    Fin 4 ⊕ Fin 4 → ↥({(4 : Fin 9)}ᶜ : Set (Fin 9))
  | .inl 0 => ⟨2, by decide⟩
  | .inl 1 => ⟨0, by decide⟩
  | .inl 2 => ⟨1, by decide⟩
  | .inl 3 => ⟨3, by decide⟩
  | .inr 0 => ⟨6, by decide⟩
  | .inr 1 => ⟨5, by decide⟩
  | .inr 2 => ⟨7, by decide⟩
  | .inr 3 => ⟨8, by decide⟩

private def fig5TreeInduceComplCenterIso :
    fig5Tree.induce ({(4 : Fin 9)}ᶜ : Set (Fin 9)) ≃g starTree 4 ⊕g starTree 4 where
  toEquiv :=
    { toFun := fig5ComplCenterToSum
      invFun := fig5ComplCenterFromSum
      left_inv := by decide
      right_inv := by decide }
  map_rel_iff' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    dsimp only [Equiv.coe_fn_mk]
    fin_cases a <;> fin_cases b <;>
      first
      | exact (ha rfl).elim
      | exact (hb rfl).elim
      | (simp only [fig5ComplCenterToSum, SimpleGraph.sum_adj, SimpleGraph.induce_adj]; decide)

/-- Choosing the central vertex `4` of `fig5Tree` first against a random opponent wins with
probability `1 / 9 + 8 / 9 * (9 / 16) = 11 / 18`. -/
theorem optRandFirstMoveWinProb_fig5Tree_center :
    optRandFirstMoveWinProb fig5Tree 4 = 1 / 9 + 8 / 9 * (9 / 16) := by
  rw [optRandFirstMoveWinProb_eq, Fintype.card_fin,
    tsum_cc_congr_iso fig5TreeInduceComplCenterIso optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_sum _ _ optRandSecondWinProb (fun e ↦ Iso.optRandSecondWinProb_eq e),
    tsum_cc_of_connected (isTree_starTree (by decide : 0 < 4)).connected optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    Fintype.card_fin, optRandSecondWinProb_starTree_four]
  norm_num

private def fig5ComplZeroToSpider :
    ↥({(0 : Fin 9)}ᶜ : Set (Fin 9)) → SpiderVert [5, 1, 1]
  | ⟨0, h⟩ => absurd rfl h
  | ⟨1, _⟩ => spiderM11Leg0 5 ⟨4, by decide⟩
  | ⟨2, _⟩ => spiderM11Leg0 5 ⟨3, by decide⟩
  | ⟨3, _⟩ => spiderM11Leg0 5 ⟨2, by decide⟩
  | ⟨4, _⟩ => spiderM11Leg0 5 ⟨1, by decide⟩
  | ⟨5, _⟩ => spiderM11Leg0 5 ⟨0, by decide⟩
  | ⟨6, _⟩ => none
  | ⟨7, _⟩ => spiderM11Leaf1 5
  | ⟨8, _⟩ => spiderM11Leaf2 5

private def fig5ComplZeroFromSpider :
    SpiderVert [5, 1, 1] → ↥({(0 : Fin 9)}ᶜ : Set (Fin 9))
  | none => ⟨6, by decide⟩
  | some ⟨⟨0, _⟩, ⟨0, _⟩⟩ => ⟨5, by decide⟩
  | some ⟨⟨0, _⟩, ⟨1, _⟩⟩ => ⟨4, by decide⟩
  | some ⟨⟨0, _⟩, ⟨2, _⟩⟩ => ⟨3, by decide⟩
  | some ⟨⟨0, _⟩, ⟨3, _⟩⟩ => ⟨2, by decide⟩
  | some ⟨⟨0, _⟩, ⟨4, _⟩⟩ => ⟨1, by decide⟩
  | some ⟨⟨1, _⟩, _⟩ => ⟨7, by decide⟩
  | some ⟨⟨2, _⟩, _⟩ => ⟨8, by decide⟩

private def fig5TreeInduceComplZeroIso :
    fig5Tree.induce ({(0 : Fin 9)}ᶜ : Set (Fin 9)) ≃g spiderGraph [5, 1, 1] where
  toEquiv :=
    { toFun := fig5ComplZeroToSpider
      invFun := fig5ComplZeroFromSpider
      left_inv := by decide
      right_inv := by decide }
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.induce_adj]
    revert a b
    decide

private def fig5SwapLeftIso : fig5Tree ≃g fig5Tree where
  toEquiv :=
    { toFun := fun v ↦ if v = 0 then 1 else if v = 1 then 0 else v
      invFun := fun v ↦ if v = 0 then 1 else if v = 1 then 0 else v
      left_inv := by decide
      right_inv := by decide }
  map_rel_iff' := by
    intro a b
    revert a b
    decide

private def fig5RevIso : fig5Tree ≃g fig5Tree where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    revert a b
    decide

private lemma optRandFirstMoveWinProb_fig5Tree_zero :
    optRandFirstMoveWinProb fig5Tree 0 = 1 / 9 + 8 / 9 * (12601 / 23040) := by
  have hv0 : (fig5Tree.neighborSet 0).ncard = 1 :=
    (SimpleGraph.ncard_neighborSet fig5Tree 0).trans (by decide)
  rw [optRandFirstMoveWinProb_of_ncard_neighborSet_eq_one isTree_fig5Tree hv0,
    Fintype.card_fin, Iso.optRandSecondWinProb_eq fig5TreeInduceComplZeroIso,
    optRandSecondWinProb_spiderGraph_five_one_one]
  norm_num

/-- Choosing any leaf `v` of `fig5Tree` first against a random opponent wins with probability
`1 / 9 + 8 / 9 * (12601 / 23040) = 15481 / 25920`. -/
theorem optRandFirstMoveWinProb_fig5Tree_of_isLeafVertex {v : Fin 9}
    (hv : IsLeafVertex fig5Tree v) :
    optRandFirstMoveWinProb fig5Tree v = 1 / 9 + 8 / 9 * (12601 / 23040) := by
  rcases (isLeafVertex_fig5Tree_iff v).mp hv with rfl | rfl | rfl | rfl
  · exact optRandFirstMoveWinProb_fig5Tree_zero
  · rw [Iso.optRandFirstMoveWinProb_eq fig5SwapLeftIso 1]
    exact optRandFirstMoveWinProb_fig5Tree_zero
  · rw [Iso.optRandFirstMoveWinProb_eq fig5RevIso 7]
    change optRandFirstMoveWinProb fig5Tree 1 = _
    rw [Iso.optRandFirstMoveWinProb_eq fig5SwapLeftIso 1]
    exact optRandFirstMoveWinProb_fig5Tree_zero
  · rw [Iso.optRandFirstMoveWinProb_eq fig5RevIso 8]
    exact optRandFirstMoveWinProb_fig5Tree_zero

/-- On `fig5Tree`, every leaf `v` achieves strictly smaller first-move win probability than the
central vertex `4`, and hence is strictly suboptimal (`< optRandFirstWinProb fig5Tree`). -/
theorem optRandFirstMoveWinProb_lt_of_isLeafVertex_fig5Tree {v : Fin 9}
    (hv : IsLeafVertex fig5Tree v) :
    optRandFirstMoveWinProb fig5Tree v < optRandFirstMoveWinProb fig5Tree 4 ∧
      optRandFirstMoveWinProb fig5Tree v < optRandFirstWinProb fig5Tree := by
  have hlt : optRandFirstMoveWinProb fig5Tree v < optRandFirstMoveWinProb fig5Tree 4 := by
    rw [optRandFirstMoveWinProb_fig5Tree_of_isLeafVertex hv,
      optRandFirstMoveWinProb_fig5Tree_center]
    norm_num
  refine ⟨hlt, hlt.trans_le ?_⟩
  rw [optRandFirstWinProb_eq_sup']
  exact Finset.le_sup' (optRandFirstMoveWinProb fig5Tree) (Finset.mem_univ (4 : Fin 9))

/-- Existence of a finite tree (`fig5Tree` on `Fin 9`) on which no leaf is an optimal initial move
in the semi-random tree search game. -/
theorem exists_isTree_forall_isLeafVertex_suboptimal :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)),
      T.IsTree ∧ ∀ v : Fin n, IsLeafVertex T v →
        optRandFirstMoveWinProb T v < optRandFirstWinProb T :=
  ⟨9, fig5Tree, isTree_fig5Tree, fun _ hv ↦
    (optRandFirstMoveWinProb_lt_of_isLeafVertex_fig5Tree hv).2⟩

end SumAndSpiderM11Helpers

end Papers.arxiv_2008_11543
