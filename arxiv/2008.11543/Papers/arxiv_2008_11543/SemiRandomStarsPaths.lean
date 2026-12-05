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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2008_11543.GameDefs
public import Papers.arxiv_2008_11543.Limbs
public import Papers.arxiv_2008_11543.PathSequences

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-Random Tree Search Game on Star Graphs and Path Graphs

This module formalizes, under standard Lean axioms, the exact analysis of the two-player tree
search game when one player plays optimally and the other chooses vertices uniformly at random on
star graphs $S_n$ and path graphs $P_n$, together with reusable vertex-deletion component
decompositions and superadditivity / central-binomial bounds used for general tree bounds.

## Main declarations

- `Papers.arxiv_2008_11543.starTreeInduceComplLeafIso`,
  `Papers.arxiv_2008_11543.natCard_connectedComponent_starTree_compl_center`,
  `Papers.arxiv_2008_11543.tsum_connectedComponent_starTree_compl_center`,
  `Papers.arxiv_2008_11543.pathGraphInduceComplIso`,
  `Papers.arxiv_2008_11543.tsum_connectedComponent_pathGraph_compl`: vertex-deletion component
  isomorphisms and weighted component-sum formulas for `starTree n` and `SimpleGraph.pathGraph n`.
- `Papers.arxiv_2008_11543.optRandFirstWinProb_starTree_one`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_starTree_one`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_starTree_two`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_starTree_two`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_starTree_three_center`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_starTree_three_leaf`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_starTree_three`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_starTree_three`: small-order evaluations.
- `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_starTree_center`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_starTree_leaf`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_starTree_center_lt_leaf`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_starTree_leaf_eq`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_starTree_rec`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_starTree_rec`: star move and Bellman recurrences.
- `Papers.arxiv_2008_11543.optRandFirstWinProb_starTree`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_starTree`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_starGraph`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_starGraph`,
  `Papers.arxiv_2008_11543.tendsto_optRandFirstWinProb_starTree`,
  `Papers.arxiv_2008_11543.tendsto_optRandSecondWinProb_starTree`: closed-form star limits.
- `Papers.arxiv_2008_11543.starOddCentralBinom`,
  `Papers.arxiv_2008_11543.mul_optRandFirstWinProb_starTree_eq`,
  `Papers.arxiv_2008_11543.starOddCentralBinom_le_half`,
  `Papers.arxiv_2008_11543.starOddCentralBinom_add_le`,
  `Papers.arxiv_2008_11543.sub_one_mul_starOddCentralBinom`,
  `Papers.arxiv_2008_11543.superadditive_mul_optRandSecondWinProb_starTree`: the odd-index
  normalized central binomial sequence $C(m)$, its linear/subadditive/shift identities, and
  superadditivity of $n \mapsto n \mathcal{Q}(S_n)$.
- `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_pathGraph`,
  `Papers.arxiv_2008_11543.optRandSecondMoveWinProb_pathGraph`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_pathGraph`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_pathGraph`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_pathGraph_zero`,
  `Papers.arxiv_2008_11543.optRandFirstMoveWinProb_pathGraph_last`,
  `Papers.arxiv_2008_11543.optRandFirstWinProb_of_iso_pathGraph`,
  `Papers.arxiv_2008_11543.optRandSecondWinProb_of_iso_pathGraph`,
  `Papers.arxiv_2008_11543.tendsto_optRandFirstWinProb_pathGraph`,
  `Papers.arxiv_2008_11543.tendsto_optRandSecondWinProb_pathGraph`: exact path win probabilities
  $\mathcal{P}(P_n) = p_n$ and $\mathcal{Q}(P_n) = q_n$, endpoint move optimality, isomorphic-path
  transfer, and convergence to $(1 + e^{-2}) / 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2008.11543`):
- Section 4 introductory small-tree evaluations (lines 595–603):
  `optRandFirstWinProb_starTree_one`, `optRandSecondWinProb_starTree_one`,
  `optRandFirstWinProb_starTree_two`, `optRandSecondWinProb_starTree_two`,
  `optRandFirstMoveWinProb_starTree_three_center`, `optRandFirstMoveWinProb_starTree_three_leaf`,
  `optRandFirstWinProb_starTree_three`, `optRandSecondWinProb_starTree_three`.
- Section 4.1, Theorem 4.1 (, lines 648–681):
  `optRandFirstMoveWinProb_starTree_center`, `optRandFirstMoveWinProb_starTree_leaf`,
  `optRandFirstMoveWinProb_starTree_center_lt_leaf`, `optRandFirstMoveWinProb_starTree_leaf_eq`,
  `optRandFirstWinProb_starTree_rec`, `optRandSecondWinProb_starTree_rec`,
  `optRandFirstWinProb_starTree`, `optRandSecondWinProb_starTree`,
  `optRandFirstWinProb_starGraph`, `optRandSecondWinProb_starGraph`.
- Section 4.1, Corollary 4.2 (lines 685–690):
  `tendsto_optRandFirstWinProb_starTree`, `tendsto_optRandSecondWinProb_starTree`.
- Section 4.2, Theorem 4.8 and asymptotic/endpoint consequences (lines 705–714, 900–925):
  `optRandFirstMoveWinProb_pathGraph`, `optRandSecondMoveWinProb_pathGraph`,
  `optRandFirstWinProb_pathGraph`, `optRandSecondWinProb_pathGraph`,
  `optRandFirstMoveWinProb_pathGraph_zero`, `optRandFirstMoveWinProb_pathGraph_last`,
  `optRandFirstWinProb_of_iso_pathGraph`, `optRandSecondWinProb_of_iso_pathGraph`,
  `tendsto_optRandFirstWinProb_pathGraph`, `tendsto_optRandSecondWinProb_pathGraph`.
- Section 4.3, Lemma 4.11 (, lines 1002–1032) and normalized
  central-binomial identities for $C(m)$ in the proof of Theorem 4.10 (lines 1080–1130):
  `starOddCentralBinom`, `mul_optRandFirstWinProb_starTree_eq`, `starOddCentralBinom_le_half`,
  `starOddCentralBinom_add_le`, `sub_one_mul_starOddCentralBinom`,
  `superadditive_mul_optRandSecondWinProb_starTree`.
-/

public section

namespace Papers.arxiv_2008_11543

/-! ### 1. Disjoint-Sum Components and Vertex-Deletion Structure on Stars and Paths -/

section VertexDeletionStructure

private lemma sum_map_connectedComponentMk_eq_of_adj {V₁ V₂ : Type*}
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

private lemma sum_map_connectedComponentMk_eq_of_reachable {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {u v : V₁ ⊕ V₂}
    (h : (G₁ ⊕g G₂).Reachable u v) :
    Sum.map G₁.connectedComponentMk G₂.connectedComponentMk u =
      Sum.map G₁.connectedComponentMk G₂.connectedComponentMk v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (sum_map_connectedComponentMk_eq_of_adj hadj).trans ih

private def connectedComponentSumInv {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁ ⊕g G₂).ConnectedComponent → G₁.ConnectedComponent ⊕ G₂.ConnectedComponent :=
  SimpleGraph.ConnectedComponent.lift (Sum.map G₁.connectedComponentMk G₂.connectedComponentMk)
    fun _ _ p _ ↦ sum_map_connectedComponentMk_eq_of_reachable ⟨p⟩

private def connectedComponentSumEquiv {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    G₁.ConnectedComponent ⊕ G₂.ConnectedComponent ≃ (G₁ ⊕g G₂).ConnectedComponent where
  toFun
    | .inl C₁ => C₁.map SimpleGraph.Embedding.sumInl.toHom
    | .inr C₂ => C₂.map SimpleGraph.Embedding.sumInr.toHom
  invFun := connectedComponentSumInv G₁ G₂
  left_inv := fun | .inl C₁ => C₁.ind fun _ ↦ rfl | .inr C₂ => C₂.ind fun _ ↦ rfl
  right_inv C := C.ind fun x ↦ by cases x <;> rfl

private lemma not_inr_mem_sumInl {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₁ : G₁.ConnectedComponent) (b : V₂) :
    (G₁ ⊕g G₂).connectedComponentMk (.inr b) ≠ connectedComponentSumEquiv G₁ G₂ (.inl C₁) := by
  intro h
  have h1 := congrArg (connectedComponentSumEquiv G₁ G₂).symm h
  rw [Equiv.symm_apply_apply] at h1
  change Sum.inr (G₂.connectedComponentMk b) = Sum.inl C₁ at h1; nomatch h1

private lemma not_inl_mem_sumInr {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₂ : G₂.ConnectedComponent) (a : V₁) :
    (G₁ ⊕g G₂).connectedComponentMk (.inl a) ≠ connectedComponentSumEquiv G₁ G₂ (.inr C₂) := by
  intro h
  have h1 := congrArg (connectedComponentSumEquiv G₁ G₂).symm h
  rw [Equiv.symm_apply_apply] at h1
  change Sum.inl (G₁.connectedComponentMk a) = Sum.inr C₂ at h1; nomatch h1

private def sumInlToSimpleGraphIso {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₁ : G₁.ConnectedComponent) :
    C₁.toSimpleGraph ≃g (connectedComponentSumEquiv G₁ G₂ (.inl C₁)).toSimpleGraph where
  toEquiv :=
    { toFun := fun x ↦ ⟨.inl x.1,
        congrArg (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInl.toHom) x.2⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl a, ha => ⟨a, Sum.inl.inj <| by
            have h1 := congrArg (connectedComponentSumEquiv G₁ G₂).symm ha
            rwa [Equiv.symm_apply_apply] at h1⟩
        | .inr b, hb => False.elim (not_inr_mem_sumInl G₁ G₂ C₁ b hb)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl _, _ => rfl
        | .inr b, hb => False.elim (not_inr_mem_sumInl G₁ G₂ C₁ b hb) }
  map_rel_iff' := Iff.rfl

private def sumInrToSimpleGraphIso {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (C₂ : G₂.ConnectedComponent) :
    C₂.toSimpleGraph ≃g (connectedComponentSumEquiv G₁ G₂ (.inr C₂)).toSimpleGraph where
  toEquiv :=
    { toFun := fun y ↦ ⟨.inr y.1,
        congrArg (SimpleGraph.ConnectedComponent.map SimpleGraph.Embedding.sumInr.toHom) y.2⟩
      invFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inr b, hb => ⟨b, Sum.inr.inj <| by
            have h1 := congrArg (connectedComponentSumEquiv G₁ G₂).symm hb
            rwa [Equiv.symm_apply_apply] at h1⟩
        | .inl a, ha => False.elim (not_inl_mem_sumInr G₁ G₂ C₂ a ha)
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inr _, _ => rfl
        | .inl a, ha => False.elim (not_inl_mem_sumInr G₁ G₂ C₂ a ha) }
  map_rel_iff' := Iff.rfl

private def toSimpleGraphCongrIso {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) (C : G₁.ConnectedComponent) :
    C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph :=
  ⟨C.isoEquivSupp φ, φ.map_rel_iff⟩

private def connectedComponentToSimpleGraphIso {W : Type*} {G : SimpleGraph W}
    (hG : G.Connected) (C : G.ConnectedComponent) : C.toSimpleGraph ≃g G := by
  have _ : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  exact ⟨⟨fun x ↦ x.1, fun w ↦ ⟨w, Subsingleton.elim (G.connectedComponentMk w) C⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

private lemma tsum_connectedComponent_pathGraph_single (m : ℕ)
    (F : ∀ {W : Type}, SimpleGraph W → ℝ)
    (hIso : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
      {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}, (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : (SimpleGraph.pathGraph m).ConnectedComponent, (Nat.card C : ℝ) * F C.toSimpleGraph) =
      (m : ℝ) * F (SimpleGraph.pathGraph m) := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · have _ : IsEmpty (SimpleGraph.pathGraph 0).ConnectedComponent :=
      SimpleGraph.isEmpty_connectedComponent_iff.mpr inferInstance
    simp
  · have hconn : (SimpleGraph.pathGraph m).Connected := SimpleGraph.connected_pathGraph.mpr hm0
    have _ : Subsingleton (SimpleGraph.pathGraph m).ConnectedComponent :=
      hconn.preconnected.subsingleton_connectedComponent
    let C₀ := (SimpleGraph.pathGraph m).connectedComponentMk ⟨0, Nat.pos_of_ne_zero hm0⟩
    let _ : Fintype C₀ := Fintype.ofFinite C₀
    let e₀ := connectedComponentToSimpleGraphIso hconn C₀
    rw [tsum_eq_single C₀ (fun C hC ↦ absurd (Subsingleton.elim C C₀) hC),
      Nat.card_congr e₀.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin, hIso e₀]

/-- Every nonzero vertex `i : Fin n` (`(i : ℕ) ≠ 0`) of `starTree n` has unique neighbor `0`, so
its neighbor set has cardinality `1`. -/
theorem ncard_neighborSet_starTree_leaf {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    ((starTree n).neighborSet i).ncard = 1 := by
  have hn : 0 < n := by have := i.isLt; omega
  have hset : (starTree n).neighborSet i = {⟨0, hn⟩} := by
    ext j
    simp only [SimpleGraph.mem_neighborSet, starTree_adj, Set.mem_singleton_iff, hi, false_or]
    exact ⟨fun ⟨_, hj⟩ ↦ Fin.ext hj,
      fun hj ↦ ⟨fun h ↦ hi (h ▸ congrArg Fin.val hj), congrArg Fin.val hj⟩⟩
  rw [hset, Set.ncard_singleton]

/-- Every nonzero vertex `i : Fin n` (`(i : ℕ) ≠ 0`) is a leaf of `starTree n`. -/
theorem isLeafVertex_starTree_of_ne_zero {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    IsLeafVertex (starTree n) i :=
  (isLeafVertex_def _ _).mpr (ncard_neighborSet_starTree_leaf hi)

private def starLeafToFin {n : ℕ} (i : Fin n) (x : ({i}ᶜ : Set (Fin n))) : Fin (n - 1) :=
  if hlt : (x.1 : ℕ) < (i : ℕ) then ⟨(x.1 : ℕ), by have := i.isLt; omega⟩
  else ⟨(x.1 : ℕ) - 1, by have := x.1.isLt; have := Fin.val_ne_of_ne x.2; omega⟩

private def starLeafFromFin {n : ℕ} (i : Fin n) (j : Fin (n - 1)) : ({i}ᶜ : Set (Fin n)) :=
  if hj : (j : ℕ) < (i : ℕ) then
    ⟨⟨(j : ℕ), lt_trans hj i.isLt⟩, fun h ↦ by
      have hval : (j : ℕ) = (i : ℕ) := congrArg Fin.val (Set.mem_singleton_iff.mp h); omega⟩
  else
    ⟨⟨(j : ℕ) + 1, by have := j.isLt; have := i.isLt; omega⟩, fun h ↦ by
      have hval : (j : ℕ) + 1 = (i : ℕ) := congrArg Fin.val (Set.mem_singleton_iff.mp h); omega⟩

private lemma starLeafEquiv_left_inv {n : ℕ} (i : Fin n) (x : ({i}ᶜ : Set (Fin n))) :
    starLeafFromFin i (starLeafToFin i x) = x := by
  have hne : (x.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne x.2
  by_cases hlt : (x.1 : ℕ) < (i : ℕ)
  · simp only [starLeafToFin, hlt, ↓reduceDIte, starLeafFromFin]
  · have hnot : ¬(x.1 : ℕ) - 1 < (i : ℕ) := by omega
    simp only [starLeafToFin, hlt, ↓reduceDIte, starLeafFromFin, hnot]
    exact Subtype.ext (Fin.ext (by simp; omega))

private lemma starLeafEquiv_right_inv {n : ℕ} (i : Fin n) (j : Fin (n - 1)) :
    starLeafToFin i (starLeafFromFin i j) = j := by
  by_cases hj : (j : ℕ) < (i : ℕ)
  · simp only [starLeafFromFin, hj, ↓reduceDIte, starLeafToFin]
  · have hnot : ¬(j : ℕ) + 1 < (i : ℕ) := by omega
    simp only [starLeafFromFin, hj, ↓reduceDIte, starLeafToFin, hnot]; exact Fin.ext (by simp)

private lemma starLeafToFin_val_eq_zero_iff {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0)
    (x : ({i}ᶜ : Set (Fin n))) : (starLeafToFin i x : ℕ) = 0 ↔ (x.1 : ℕ) = 0 := by
  have hne : (x.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne x.2
  dsimp only [starLeafToFin]; split_ifs with hlt
  · simp
  · simp; omega

/-- Deleting a leaf `i : Fin n` (`(i : ℕ) ≠ 0`) from `starTree n` yields an induced subgraph
isomorphic to `starTree (n - 1)`, preserving the center at index `0`. -/
def starTreeInduceComplLeafIso {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    (starTree n).induce ({i}ᶜ : Set (Fin n)) ≃g starTree (n - 1) where
  toEquiv := ⟨starLeafToFin i, starLeafFromFin i, starLeafEquiv_left_inv i,
    starLeafEquiv_right_inv i⟩
  map_rel_iff' := by
    intro x y
    let e : ({i}ᶜ : Set (Fin n)) ≃ Fin (n - 1) :=
      ⟨starLeafToFin i, starLeafFromFin i, starLeafEquiv_left_inv i, starLeafEquiv_right_inv i⟩
    change (starTree (n - 1)).Adj (e x) (e y) ↔ (starTree n).Adj x.1 y.1
    rw [starTree_adj, starTree_adj, e.injective.ne_iff]
    exact and_congr (not_congr Subtype.ext_iff)
      (or_congr (starLeafToFin_val_eq_zero_iff hi x) (starLeafToFin_val_eq_zero_iff hi y))

/-- Deleting the center `⟨0, hn⟩` from `starTree n` leaves the edgeless graph `⊥`. -/
theorem starTree_induce_compl_center_eq_bot {n : ℕ} (hn : 0 < n) :
    (starTree n).induce ({⟨0, hn⟩}ᶜ : Set (Fin n)) = ⊥ := by
  ext x y; change (starTree n).Adj x.1 y.1 ↔ False; rw [starTree_adj]
  simp [show (x.1 : ℕ) ≠ 0 from fun h ↦ x.2 (Fin.ext h),
    show (y.1 : ℕ) ≠ 0 from fun h ↦ y.2 (Fin.ext h)]

private lemma eq_of_reachable_bot {W : Type*} {u v : W}
    (h : (⊥ : SimpleGraph W).Reachable u v) : u = v := by
  obtain ⟨p⟩ := h
  cases p with | nil => rfl | cons hadj _ => exact False.elim hadj

/-- Every connected component of `(starTree n).induce {⟨0, hn⟩}ᶜ` has cardinality `1`. -/
theorem natCard_connectedComponent_starTree_compl_center {n : ℕ} (hn : 0 < n)
    (C : ((starTree n).induce ({⟨0, hn⟩}ᶜ : Set (Fin n))).ConnectedComponent) :
    Nat.card C = 1 := by
  refine C.ind fun x ↦ ?_
  have hbot := starTree_induce_compl_center_eq_bot hn
  let _ : Unique (((starTree n).induce ({⟨0, hn⟩}ᶜ : Set (Fin n))).connectedComponentMk x) :=
    { default := ⟨x, rfl⟩
      uniq := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        have hr := SimpleGraph.ConnectedComponent.eq.mp hy
        rw [hbot] at hr; exact eq_of_reachable_bot hr }
  exact Nat.card_unique

/-- Weighted component sum at the center `⟨0, hn⟩` of `starTree n` for any graph invariant `F`
taking a constant value `c` on 1-vertex graphs. -/
theorem tsum_connectedComponent_starTree_compl_center {n : ℕ} (hn : 0 < n)
    (F : ∀ {W : Type}, SimpleGraph W → ℝ) (c : ℝ)
    (hOne : ∀ {W : Type} [Fintype W] (G : SimpleGraph W), Fintype.card W = 1 → F G = c) :
    (∑' C : ((starTree n).induce ({⟨0, hn⟩}ᶜ : Set (Fin n))).ConnectedComponent,
      (Nat.card C : ℝ) * F C.toSimpleGraph) = ((n - 1 : ℕ) : ℝ) * c := by
  classical
  let H := (starTree n).induce ({⟨0, hn⟩}ᶜ : Set (Fin n))
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hnat := tsum_card_connectedComponent_compl (starTree n) ⟨0, hn⟩
  rw [Fintype.card_fin,
    tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)] at hnat
  rw [tsum_eq_sum (s := Finset.univ) (fun C hC ↦ absurd (Finset.mem_univ C) hC)]
  have hcongr : ∀ C ∈ (Finset.univ : Finset H.ConnectedComponent),
      (Nat.card C : ℝ) * F C.toSimpleGraph = (Nat.card C : ℝ) * c := fun C _ ↦ by
    let _ : Fintype C := Fintype.ofFinite C
    have hf1 : Fintype.card C = 1 :=
      Nat.card_eq_fintype_card.symm.trans (natCard_connectedComponent_starTree_compl_center hn C)
    rw [hOne C.toSimpleGraph hf1]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul]
  have hcast : (∑ C : H.ConnectedComponent, (Nat.card C : ℝ)) = ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [hcast]

private def pathComplToSum {n : ℕ} (i : Fin n) (x : ({i}ᶜ : Set (Fin n))) :
    Fin (i : ℕ) ⊕ Fin (n - 1 - (i : ℕ)) :=
  if hlt : (x.1 : ℕ) < (i : ℕ) then .inl ⟨(x.1 : ℕ), hlt⟩
  else .inr ⟨(x.1 : ℕ) - ((i : ℕ) + 1), by have := x.1.isLt; have := Fin.val_ne_of_ne x.2; omega⟩

private def pathComplFromSum {n : ℕ} (i : Fin n) :
    Fin (i : ℕ) ⊕ Fin (n - 1 - (i : ℕ)) → ({i}ᶜ : Set (Fin n))
  | .inl a => ⟨⟨(a : ℕ), lt_trans a.isLt i.isLt⟩, fun h ↦ by
      have hval : (a : ℕ) = (i : ℕ) := congrArg Fin.val (Set.mem_singleton_iff.mp h)
      have := a.isLt; omega⟩
  | .inr b => ⟨⟨(i : ℕ) + 1 + (b : ℕ), by have := i.isLt; have := b.isLt; omega⟩, fun h ↦ by
      have hval : (i : ℕ) + 1 + (b : ℕ) = (i : ℕ) :=
        congrArg Fin.val (Set.mem_singleton_iff.mp h)
      omega⟩

private lemma pathComplEquiv_left_inv {n : ℕ} (i : Fin n) (x : ({i}ᶜ : Set (Fin n))) :
    pathComplFromSum i (pathComplToSum i x) = x := by
  have hne : (x.1 : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne x.2
  dsimp only [pathComplToSum]; split_ifs with hlt
  · exact Subtype.ext (Fin.ext rfl)
  · exact Subtype.ext (Fin.ext (by dsimp only [pathComplFromSum]; omega))

private lemma pathComplEquiv_right_inv {n : ℕ} (i : Fin n) :
    ∀ u : Fin (i : ℕ) ⊕ Fin (n - 1 - (i : ℕ)), pathComplToSum i (pathComplFromSum i u) = u
  | .inl a => by
      dsimp only [pathComplFromSum, pathComplToSum]; split_ifs with hlt
      · rfl
      · exact absurd a.isLt hlt
  | .inr b => by
      dsimp only [pathComplFromSum, pathComplToSum]; split_ifs with hlt
      · omega
      · exact congrArg Sum.inr (Fin.ext (by simp))

/-- Deleting vertex `i : Fin n` from `SimpleGraph.pathGraph n` decomposes the remaining graph as
the disjoint sum `SimpleGraph.pathGraph (i : ℕ) ⊕g SimpleGraph.pathGraph (n - 1 - (i : ℕ))`. -/
def pathGraphInduceComplIso {n : ℕ} (i : Fin n) :
    (SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n)) ≃g
      SimpleGraph.pathGraph (i : ℕ) ⊕g SimpleGraph.pathGraph (n - 1 - (i : ℕ)) where
  toEquiv := ⟨pathComplToSum i, pathComplFromSum i, pathComplEquiv_left_inv i,
    pathComplEquiv_right_inv i⟩
  map_rel_iff' := by
    intro x y
    have hsymm : ∀ u v : Fin (i : ℕ) ⊕ Fin (n - 1 - (i : ℕ)),
        (SimpleGraph.pathGraph (i : ℕ) ⊕g SimpleGraph.pathGraph (n - 1 - (i : ℕ))).Adj u v ↔
          (SimpleGraph.pathGraph n).Adj (pathComplFromSum i u).1 (pathComplFromSum i v).1 := by
      rintro (a₁ | b₁) (a₂ | b₂)
      · simp only [SimpleGraph.sum_adj_inl, SimpleGraph.pathGraph_adj, pathComplFromSum]
      · simp only [SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj, pathComplFromSum, false_iff]
        have := a₁.isLt; omega
      · simp only [SimpleGraph.sum_adj, SimpleGraph.pathGraph_adj, pathComplFromSum, false_iff]
        have := a₂.isLt; omega
      · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.pathGraph_adj, pathComplFromSum]; omega
    change _ ↔ (SimpleGraph.pathGraph n).Adj x.1 y.1
    rw [hsymm]; dsimp only [Equiv.coe_fn_mk]
    rw [pathComplEquiv_left_inv i x, pathComplEquiv_left_inv i y]

/-- Weighted connected-component sum after deleting any vertex `i : Fin n` from
`SimpleGraph.pathGraph n`, valid uniformly for all `i : Fin n` (including both endpoints). -/
theorem tsum_connectedComponent_pathGraph_compl {n : ℕ} (i : Fin n)
    (F : ∀ {W : Type}, SimpleGraph W → ℝ)
    (hIso : ∀ {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
      {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}, (G₁ ≃g G₂) → F G₁ = F G₂) :
    (∑' C : ((SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))).ConnectedComponent,
      (Nat.card C : ℝ) * F C.toSimpleGraph) =
    ((i : ℕ) : ℝ) * F (SimpleGraph.pathGraph (i : ℕ)) +
      ((n - 1 - (i : ℕ) : ℕ) : ℝ) * F (SimpleGraph.pathGraph (n - 1 - (i : ℕ))) := by
  classical
  let G₁ := SimpleGraph.pathGraph (i : ℕ); let G₂ := SimpleGraph.pathGraph (n - 1 - (i : ℕ))
  let φ := pathGraphInduceComplIso i; let ψ := connectedComponentSumEquiv G₁ G₂
  have hcongr : ∀ C : ((SimpleGraph.pathGraph n).induce ({i}ᶜ : Set (Fin n))).ConnectedComponent,
      (Nat.card C : ℝ) * F C.toSimpleGraph =
        (Nat.card (φ.connectedComponentEquiv C) : ℝ) *
          F (φ.connectedComponentEquiv C).toSimpleGraph := fun C ↦ by
    let _ : Fintype C := Fintype.ofFinite C
    let _ : Fintype (φ.connectedComponentEquiv C) := Fintype.ofFinite _
    rw [Nat.card_congr (toSimpleGraphCongrIso φ C).toEquiv, hIso (toSimpleGraphCongrIso φ C)]
  rw [tsum_congr hcongr,
    Equiv.tsum_eq φ.connectedComponentEquiv (fun D ↦ (Nat.card D : ℝ) * F D.toSimpleGraph),
    ← Equiv.tsum_eq ψ (fun D ↦ (Nat.card D : ℝ) * F D.toSimpleGraph)]
  let _ : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
  rw [tsum_eq_sum (s := Finset.univ) (fun x hx ↦ absurd (Finset.mem_univ x) hx),
    Fintype.sum_sum_type]
  have hleft : (∑ C₁ : G₁.ConnectedComponent, (Nat.card (ψ (.inl C₁)) : ℝ) *
      F (ψ (.inl C₁)).toSimpleGraph) =
      ∑' C₁ : G₁.ConnectedComponent, (Nat.card C₁ : ℝ) * F C₁.toSimpleGraph := by
    rw [tsum_eq_sum (s := Finset.univ) (fun C₁ hC₁ ↦ absurd (Finset.mem_univ C₁) hC₁)]
    refine Finset.sum_congr rfl fun C₁ _ ↦ ?_
    let _ : Fintype C₁ := Fintype.ofFinite C₁
    let _ : Fintype (ψ (.inl C₁)) := Fintype.ofFinite _
    let e₁ := sumInlToSimpleGraphIso G₁ G₂ C₁
    rw [← Nat.card_congr e₁.toEquiv, ← hIso e₁]
  have hright : (∑ C₂ : G₂.ConnectedComponent, (Nat.card (ψ (.inr C₂)) : ℝ) *
      F (ψ (.inr C₂)).toSimpleGraph) =
      ∑' C₂ : G₂.ConnectedComponent, (Nat.card C₂ : ℝ) * F C₂.toSimpleGraph := by
    rw [tsum_eq_sum (s := Finset.univ) (fun C₂ hC₂ ↦ absurd (Finset.mem_univ C₂) hC₂)]
    refine Finset.sum_congr rfl fun C₂ _ ↦ ?_
    let _ : Fintype C₂ := Fintype.ofFinite C₂
    let _ : Fintype (ψ (.inr C₂)) := Fintype.ofFinite _
    let e₂ := sumInrToSimpleGraphIso G₁ G₂ C₂
    rw [← Nat.card_congr e₂.toEquiv, ← hIso e₂]
  rw [hleft, hright, tsum_connectedComponent_pathGraph_single (i : ℕ) F hIso,
    tsum_connectedComponent_pathGraph_single (n - 1 - (i : ℕ)) F hIso]

end VertexDeletionStructure

/-! ### 2. Move Evaluations, Bellman Recurrences, and Small Base Cases on Stars -/

section StarMovesAndBaseCases

/-- Choosing the center `⟨0, hn⟩` of `starTree n` on the first move yields win probability
`1 / n` against a uniform-random opponent. -/
theorem optRandFirstMoveWinProb_starTree_center {n : ℕ} (hn : 0 < n) :
    optRandFirstMoveWinProb (starTree n) ⟨0, hn⟩ = 1 / (n : ℝ) := by
  rw [optRandFirstMoveWinProb_eq, Fintype.card_fin,
    tsum_connectedComponent_starTree_compl_center hn optRandSecondWinProb 0
      (fun G hG ↦ optRandSecondWinProb_of_card_eq_one G hG)]
  ring

/-- Choosing any leaf `i : Fin n` (`(i : ℕ) ≠ 0`) of `starTree n` on the first move yields win
probability $\frac{1}{n} + \frac{n - 1}{n} \mathcal{Q}(S_{n - 1})$. -/
theorem optRandFirstMoveWinProb_starTree_leaf {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    optRandFirstMoveWinProb (starTree n) i =
      1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * optRandSecondWinProb (starTree (n - 1)) := by
  have hn : 0 < n := by have := i.isLt; omega
  rw [optRandFirstMoveWinProb_of_ncard_neighborSet_eq_one (isTree_starTree hn)
      (ncard_neighborSet_starTree_leaf hi), Fintype.card_fin,
    Iso.optRandSecondWinProb_eq (starTreeInduceComplLeafIso hi)]

/-- Conditional win probability of an optimal second player on `starTree n` after the random first
player guesses the center `⟨0, hn⟩`. -/
theorem optRandSecondMoveWinProb_starTree_center {n : ℕ} (hn : 0 < n) :
    optRandSecondMoveWinProb (starTree n) ⟨0, hn⟩ = ((n : ℝ) - 1) / (n : ℝ) := by
  have hn1 : 1 ≤ n := hn
  rw [optRandSecondMoveWinProb_eq, Fintype.card_fin,
    tsum_connectedComponent_starTree_compl_center hn optRandFirstWinProb 1
      (fun G hG ↦ optRandFirstWinProb_of_card_eq_one G hG),
    Nat.cast_sub hn1, Nat.cast_one]
  ring

/-- Conditional win probability of an optimal second player on `starTree n` after the random first
player guesses a leaf `i : Fin n` (`(i : ℕ) ≠ 0`). -/
theorem optRandSecondMoveWinProb_starTree_leaf {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    optRandSecondMoveWinProb (starTree n) i =
      ((n : ℝ) - 1) / (n : ℝ) * optRandFirstWinProb (starTree (n - 1)) := by
  have hn : 0 < n := by have := i.isLt; omega
  rw [optRandSecondMoveWinProb_of_ncard_neighborSet_eq_one (isTree_starTree hn)
      (ncard_neighborSet_starTree_leaf hi), Fintype.card_fin,
    Iso.optRandFirstWinProb_eq (starTreeInduceComplLeafIso hi)]

/-- Bellman recurrence for the optimal second-player win probability on `starTree n`:
$\mathcal{Q}(S_n) = \frac{n - 1}{n^2} + \frac{(n - 1)^2}{n^2} \mathcal{P}(S_{n - 1})$. -/
theorem optRandSecondWinProb_starTree_rec {n : ℕ} (hn : 0 < n) :
    optRandSecondWinProb (starTree n) =
      ((n : ℝ) - 1) / (n : ℝ) ^ 2 +
        ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 * optRandFirstWinProb (starTree (n - 1)) := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [optRandSecondWinProb_eq_avg, Fintype.card_fin,
    ← Finset.add_sum_erase Finset.univ (optRandSecondMoveWinProb (starTree n))
      (Finset.mem_univ ⟨0, hn⟩),
    optRandSecondMoveWinProb_starTree_center hn]
  have hleaves : ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
      optRandSecondMoveWinProb (starTree n) i =
      (((n - 1 : ℕ) : ℝ)) *
        (((n : ℝ) - 1) / (n : ℝ) * optRandFirstWinProb (starTree (n - 1))) := by
    have hcongr : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        optRandSecondMoveWinProb (starTree n) i =
          ((n : ℝ) - 1) / (n : ℝ) * optRandFirstWinProb (starTree (n - 1)) := fun i hi ↦
      optRandSecondMoveWinProb_starTree_leaf (Fin.val_ne_of_ne (Finset.mem_erase.mp hi).1)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hleaves, Nat.cast_sub hn, Nat.cast_one]
  field_simp [hn_ne]

/-- For every `n ≥ 2`, the optimal second-player win probability on `starTree n` is strictly
positive. -/
theorem optRandSecondWinProb_starTree_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < optRandSecondWinProb (starTree n) := by
  rw [optRandSecondWinProb_starTree_rec (by omega)]
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hterm1 : 0 < ((n : ℝ) - 1) / (n : ℝ) ^ 2 := div_pos (by linarith) (by positivity)
  have hterm2 : 0 ≤ ((n : ℝ) - 1) ^ 2 / (n : ℝ) ^ 2 * optRandFirstWinProb (starTree (n - 1)) :=
    mul_nonneg (by positivity) (optRandFirstWinProb_bounds _).1
  linarith

/-- On `starTree n` (`n ≥ 2`), choosing a leaf is at least as good for the first player as
choosing the center. -/
theorem optRandFirstMoveWinProb_starTree_center_le_leaf {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    optRandFirstMoveWinProb (starTree n) ⟨0, by have := i.isLt; omega⟩ ≤
      optRandFirstMoveWinProb (starTree n) i := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by have := i.isLt; omega)
  rw [optRandFirstMoveWinProb_starTree_center (by have := i.isLt; omega),
    optRandFirstMoveWinProb_starTree_leaf hi]
  linarith [mul_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1) (by positivity))
    (optRandSecondWinProb_bounds (starTree (n - 1))).1]

/-- On `starTree n` for `n ≥ 3`, choosing any leaf `i` (`(i : ℕ) ≠ 0`) gives a strictly higher
first-player win probability than choosing the center `0`. -/
theorem optRandFirstMoveWinProb_starTree_center_lt_leaf {n : ℕ} (hn : 3 ≤ n) {i : Fin n}
    (hi : (i : ℕ) ≠ 0) :
    optRandFirstMoveWinProb (starTree n) ⟨0, by omega⟩ <
      optRandFirstMoveWinProb (starTree n) i := by
  rw [optRandFirstMoveWinProb_starTree_center (by omega), optRandFirstMoveWinProb_starTree_leaf hi]
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [mul_pos (div_pos (by linarith : (0 : ℝ) < (n : ℝ) - 1) (by positivity))
    (optRandSecondWinProb_starTree_pos (n := n - 1) (by omega))]

/-- Every leaf `i : Fin n` (`(i : ℕ) ≠ 0`) is an optimal initial guess on `starTree n`. -/
theorem optRandFirstMoveWinProb_starTree_leaf_eq {n : ℕ} {i : Fin n} (hi : (i : ℕ) ≠ 0) :
    optRandFirstMoveWinProb (starTree n) i = optRandFirstWinProb (starTree n) := by
  have hn : 0 < n := by have := i.isLt; omega
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [optRandFirstWinProb_eq_sup']
  refine le_antisymm (Finset.le_sup' (optRandFirstMoveWinProb (starTree n)) (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun j _ ↦ ?_)
  by_cases hj : (j : ℕ) = 0
  · rw [(Fin.ext hj : j = ⟨0, hn⟩)]; exact optRandFirstMoveWinProb_starTree_center_le_leaf hi
  · rw [optRandFirstMoveWinProb_starTree_leaf hj, optRandFirstMoveWinProb_starTree_leaf hi]

/-- Bellman recurrence for the optimal first-player win probability on `starTree n`:
$\mathcal{P}(S_n) = \frac{1}{n} + \frac{n - 1}{n} \mathcal{Q}(S_{n - 1})$. -/
theorem optRandFirstWinProb_starTree_rec {n : ℕ} (hn : 0 < n) :
    optRandFirstWinProb (starTree n) =
      1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * optRandSecondWinProb (starTree (n - 1)) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
  · rw [optRandFirstWinProb_of_card_eq_one (starTree 1) (Fintype.card_fin 1)]; norm_num
  · let i : Fin n := ⟨1, hn2⟩
    rw [← optRandFirstMoveWinProb_starTree_leaf_eq (i := i) one_ne_zero,
      optRandFirstMoveWinProb_starTree_leaf (i := i) one_ne_zero]

/-- On the 1-vertex star `starTree 1`, the optimal first player wins with probability `1`. -/
@[simp, grind =]
theorem optRandFirstWinProb_starTree_one : optRandFirstWinProb (starTree 1) = 1 :=
  optRandFirstWinProb_of_card_eq_one (starTree 1) (Fintype.card_fin 1)

/-- On the 1-vertex star `starTree 1`, the optimal second player wins with probability `0`. -/
@[simp, grind =]
theorem optRandSecondWinProb_starTree_one : optRandSecondWinProb (starTree 1) = 0 :=
  optRandSecondWinProb_of_card_eq_one (starTree 1) (Fintype.card_fin 1)

/-- On the 2-vertex star `starTree 2`, the optimal first player wins with probability `1 / 2`. -/
@[simp, grind =]
theorem optRandFirstWinProb_starTree_two : optRandFirstWinProb (starTree 2) = 1 / 2 := by
  rw [optRandFirstWinProb_starTree_rec (by decide), optRandSecondWinProb_starTree_one]; norm_num

/-- On the 2-vertex star `starTree 2`, the optimal second player wins with probability `1 / 2`. -/
@[simp, grind =]
theorem optRandSecondWinProb_starTree_two : optRandSecondWinProb (starTree 2) = 1 / 2 := by
  rw [optRandSecondWinProb_starTree_rec (by decide), optRandFirstWinProb_starTree_one]; norm_num

/-- On `starTree 3`, guessing the center vertex `0` gives first-player win probability `1 / 3`. -/
@[simp, grind =]
theorem optRandFirstMoveWinProb_starTree_three_center :
    optRandFirstMoveWinProb (starTree 3) 0 = 1 / 3 := by
  simpa using optRandFirstMoveWinProb_starTree_center (n := 3) (by decide)

/-- On `starTree 3`, guessing any leaf `i` (`(i : ℕ) ≠ 0`) gives first-player win probability
`2 / 3`. -/
theorem optRandFirstMoveWinProb_starTree_three_leaf {i : Fin 3} (hi : (i : ℕ) ≠ 0) :
    optRandFirstMoveWinProb (starTree 3) i = 2 / 3 := by
  rw [optRandFirstMoveWinProb_starTree_leaf hi, optRandSecondWinProb_starTree_two]; norm_num

/-- On the 3-vertex star `starTree 3`, the optimal first player wins with probability `2 / 3`. -/
@[simp, grind =]
theorem optRandFirstWinProb_starTree_three : optRandFirstWinProb (starTree 3) = 2 / 3 := by
  rw [optRandFirstWinProb_starTree_rec (by decide), optRandSecondWinProb_starTree_two]; norm_num

/-- On the 3-vertex star `starTree 3`, the optimal second player wins with probability `4 / 9`. -/
@[simp, grind =]
theorem optRandSecondWinProb_starTree_three : optRandSecondWinProb (starTree 3) = 4 / 9 := by
  rw [optRandSecondWinProb_starTree_rec (by decide), optRandFirstWinProb_starTree_two]; norm_num

/-- On the 4-vertex star `starTree 4`, the optimal first player wins with probability `7 / 12`. -/
@[simp, grind =]
theorem optRandFirstWinProb_starTree_four : optRandFirstWinProb (starTree 4) = 7 / 12 := by
  rw [optRandFirstWinProb_starTree_rec (by decide), optRandSecondWinProb_starTree_three]; norm_num

/-- On the 4-vertex star `starTree 4`, the optimal second player wins with probability `9 / 16`. -/
@[simp, grind =]
theorem optRandSecondWinProb_starTree_four : optRandSecondWinProb (starTree 4) = 9 / 16 := by
  rw [optRandSecondWinProb_starTree_rec (by decide), optRandFirstWinProb_starTree_three]; norm_num

end StarMovesAndBaseCases

/-! ### 3. Normalized Central Binomials, Closed-Form Star Probabilities, and Superadditivity -/

section StarClosedFormAndSuperadditivity

/-- The odd-index normalized central binomial coefficient
$C(m) = \binom{m - 1}{(m - 1) / 2} / 2^{m - 1}$ when $m$ is odd, and $0$ when $m$ is even. -/
noncomputable def starOddCentralBinom (m : ℕ) : ℝ :=
  if Odd m then (Nat.choose (m - 1) ((m - 1) / 2) : ℝ) / (2 : ℝ) ^ (m - 1) else 0

/-- Definitional unfolding of `starOddCentralBinom`. -/
theorem starOddCentralBinom_def (m : ℕ) :
    starOddCentralBinom m =
      if Odd m then (Nat.choose (m - 1) ((m - 1) / 2) : ℝ) / (2 : ℝ) ^ (m - 1) else 0 := by
  rfl

/-- Evaluation of `starOddCentralBinom` on odd integers. -/
theorem starOddCentralBinom_of_odd {m : ℕ} (hm : Odd m) :
    starOddCentralBinom m = (Nat.choose (m - 1) ((m - 1) / 2) : ℝ) / (2 : ℝ) ^ (m - 1) := by
  rw [starOddCentralBinom_def, ite_eq_left_iff.mpr fun h ↦ absurd hm h]

/-- Evaluation of `starOddCentralBinom` on even integers. -/
theorem starOddCentralBinom_of_even {m : ℕ} (hm : Even m) : starOddCentralBinom m = 0 := by
  have hnot : ¬Odd m := by rintro ⟨a, rfl⟩; rcases hm with ⟨b, hb⟩; omega
  rw [starOddCentralBinom_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- At `m = 0`, `starOddCentralBinom 0 = 0`. -/
@[simp, grind =]
theorem starOddCentralBinom_zero : starOddCentralBinom 0 = 0 :=
  starOddCentralBinom_of_even ⟨0, rfl⟩

/-- At `m = 1`, `starOddCentralBinom 1 = 1`. -/
@[simp, grind =]
theorem starOddCentralBinom_one : starOddCentralBinom 1 = 1 := by
  rw [starOddCentralBinom_of_odd (by decide)]; norm_num

/-- At `m = 2`, `starOddCentralBinom 2 = 0`. -/
@[simp, grind =]
theorem starOddCentralBinom_two : starOddCentralBinom 2 = 0 :=
  starOddCentralBinom_of_even ⟨1, rfl⟩

/-- At `m = 3`, `starOddCentralBinom 3 = 1 / 2`. -/
@[simp, grind =]
theorem starOddCentralBinom_three : starOddCentralBinom 3 = 1 / 2 := by
  rw [starOddCentralBinom_of_odd (by decide)]; norm_num [Nat.choose]

private lemma mul_centralBinom_succ (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by
  have h1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ' (2 * k + 1) k,
      Nat.choose_symm_half k]; omega
  rw [h1]
  calc
    (k + 1) * (2 * Nat.choose (2 * k + 1) (k + 1)) =
        2 * (Nat.choose (2 * k + 1) (k + 1) * (k + 1)) := by ring
    _ = 2 * ((2 * k + 1) * Nat.choose (2 * k) k) := by rw [← Nat.add_one_mul_choose_eq (2 * k) k]

private lemma centralBinomRatio_succ (k : ℕ) :
    (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (2 : ℝ) ^ (2 * (k + 1)) =
      (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2) *
        ((Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k)) := by
  have hnat : ((k + 1 : ℕ) : ℝ) * (Nat.choose (2 * k + 2) (k + 1) : ℝ) =
      2 * ((2 * (k : ℝ) + 1) * (Nat.choose (2 * k) k : ℝ)) := by
    exact_mod_cast mul_centralBinom_succ k
  have hk1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  have hpow : ((2 : ℝ) ^ (2 * k)) ≠ 0 := by positivity
  rw [show 2 * (k + 1) = 2 * k + 2 by omega,
    show (2 : ℝ) ^ (2 * k + 2) = 4 * (2 : ℝ) ^ (2 * k) by rw [pow_add]; norm_num; ring]
  field_simp [hk1, hpow]; push_cast at hnat; linarith

private lemma centralBinomRatio_le_half_of_pos {k : ℕ} (hk : 1 ≤ k) :
    (Nat.choose (2 * k) k : ℝ) / (2 : ℝ) ^ (2 * k) ≤ 1 / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ m _ ih =>
    rw [centralBinomRatio_succ m]
    have hratio : (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    have hnonneg : 0 ≤ (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) := by positivity
    nlinarith

/-- Every `starOddCentralBinom m` is nonnegative. -/
theorem starOddCentralBinom_nonneg (m : ℕ) : 0 ≤ starOddCentralBinom m := by
  rw [starOddCentralBinom_def]; split_ifs
  · positivity
  · exact le_rfl

/-- For every `m ≥ 2`, the normalized odd central binomial satisfies $C(m) \le 1 / 2$. -/
theorem starOddCentralBinom_le_half {m : ℕ} (hm : 2 ≤ m) : starOddCentralBinom m ≤ 1 / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [starOddCentralBinom_of_even ⟨k, by omega⟩]; norm_num
  · rw [starOddCentralBinom_of_odd ⟨k, rfl⟩,
      show 2 * k + 1 - 1 = 2 * k by omega, show (2 * k) / 2 = k by omega]
    exact centralBinomRatio_le_half_of_pos (by omega)

/-- Every `starOddCentralBinom m` is at most `1`. -/
theorem starOddCentralBinom_le_one (m : ℕ) : starOddCentralBinom m ≤ 1 := by
  rcases m with _ | _ | k
  · rw [starOddCentralBinom_zero]; norm_num
  · rw [starOddCentralBinom_one]
  · linarith [starOddCentralBinom_le_half (m := k + 2) (by omega)]

/-- Subadditivity-with-offset bound $C(a) + C(b) \le 1 + C(a + b - 1)$ for all positive integers
$a, b$. -/
theorem starOddCentralBinom_add_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    starOddCentralBinom a + starOddCentralBinom b ≤ 1 + starOddCentralBinom (a + b - 1) := by
  by_cases ha1 : a = 1
  · subst ha1; rw [starOddCentralBinom_one, Nat.add_sub_cancel_left]
  · by_cases hb1 : b = 1
    · subst hb1; rw [starOddCentralBinom_one, Nat.add_sub_cancel]; linarith
    · linarith [starOddCentralBinom_le_half (show 2 ≤ a by omega),
        starOddCentralBinom_le_half (show 2 ≤ b by omega), starOddCentralBinom_nonneg (a + b - 1)]

/-- Shift identity $(n - 1) C(n - 1) = n C(n + 1)$ for every positive integer $n$. -/
theorem sub_one_mul_starOddCentralBinom {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 1) * starOddCentralBinom (n - 1) = (n : ℝ) * starOddCentralBinom (n + 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [starOddCentralBinom_of_odd ⟨j, by omega⟩, starOddCentralBinom_of_odd ⟨j + 1, by omega⟩,
        show 2 * (j + 1) - 1 - 1 = 2 * j by omega, show (2 * j) / 2 = j by omega,
        show 2 * (j + 1) + 1 - 1 = 2 * (j + 1) by omega,
        show (2 * (j + 1)) / 2 = j + 1 by omega, centralBinomRatio_succ j]
      have hj1 : (2 * (j : ℝ) + 2) ≠ 0 := by positivity
      push_cast; field_simp [hj1]; ring
    · rw [starOddCentralBinom_of_even ⟨k, by omega⟩, starOddCentralBinom_of_even ⟨k + 1, by omega⟩]
      ring

private lemma even_binom_ite_eq_starOddCentralBinom (n : ℕ) :
    (if Even n then 2 / (3 * (n : ℝ)) * (Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n else 0) =
      2 / (3 * (n : ℝ)) * starOddCentralBinom (n + 1) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hev : Even (2 * k) := ⟨k, by omega⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h, starOddCentralBinom_of_odd ⟨k, rfl⟩,
      Nat.add_sub_cancel]; ring
  · have hnev : ¬Even (2 * k + 1) := by rintro ⟨j, hj⟩; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnev,
      starOddCentralBinom_of_even ⟨k + 1, by omega⟩, mul_zero]

private lemma odd_binom_ite_eq_starOddCentralBinom (n : ℕ) :
    (if Odd n then
        2 / (3 * (n : ℝ)) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1)
      else 0) = 2 / (3 * (n : ℝ)) * starOddCentralBinom n := by
  rw [starOddCentralBinom_def]; split_ifs <;> ring

private lemma starTree_winProb_closed_form_aux :
    ∀ n : ℕ, 0 < n →
      optRandFirstWinProb (starTree n) =
        2 / 3 - 1 / (3 * (n : ℝ)) + 2 / (3 * (n : ℝ)) * starOddCentralBinom n ∧
      optRandSecondWinProb (starTree n) =
        2 / 3 - 2 / (3 * (n : ℝ)) + 2 / (3 * (n : ℝ)) * starOddCentralBinom (n + 1) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [optRandFirstWinProb_starTree_one, optRandSecondWinProb_starTree_one,
        starOddCentralBinom_one, starOddCentralBinom_two]
      constructor <;> norm_num
    · rcases ih (Nat.pos_of_ne_zero hm0) with ⟨ihP, ihQ⟩
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hshift := sub_one_mul_starOddCentralBinom (n := m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hshift
      constructor
      · rw [optRandFirstWinProb_starTree_rec (by omega : 0 < m + 1), Nat.add_sub_cancel, ihQ]
        field_simp [hm_ne, hm1_ne]; push_cast; ring
      · rw [optRandSecondWinProb_starTree_rec (by omega : 0 < m + 1), Nat.add_sub_cancel, ihP]
        field_simp [hm_ne, hm1_ne]; push_cast at hshift ⊢
        have hmul := congrArg (2 * (m : ℝ) * ·) hshift
        linarith [show (m : ℝ) + 1 - 1 = (m : ℝ) by ring,
          show (2 * (m : ℝ) * ·) (((m : ℝ) + 1 - 1) * starOddCentralBinom m) =
            2 * (m : ℝ) ^ 2 * starOddCentralBinom m by ring,
          show (2 * (m : ℝ) * ·) (((m : ℝ) + 1) * starOddCentralBinom (m + 1 + 1)) =
            2 * (m : ℝ) * ((m : ℝ) + 1) * starOddCentralBinom (m + 1 + 1) by ring]

/-- Exact optimal first-player win probability on `starTree n` against a uniform-random opponent
for every `n > 0`:
$$\mathcal{P}(S_n) = \frac{2}{3} - \frac{1}{3n}
  + \frac{2}{3n} \frac{\binom{n - 1}{(n - 1)/2}}{2^{n - 1}} \mathbf{1}_{n\text{ odd}}.$$ -/
theorem optRandFirstWinProb_starTree {n : ℕ} (hn : 0 < n) :
    optRandFirstWinProb (starTree n) =
      2 / 3 - 1 / (3 * (n : ℝ)) +
        if Odd n then
          2 / (3 * (n : ℝ)) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1)
        else 0 := by
  rw [odd_binom_ite_eq_starOddCentralBinom]
  exact (starTree_winProb_closed_form_aux n hn).1

/-- Exact optimal second-player win probability on `starTree n` against a uniform-random opponent
for every `n > 0`:
$$\mathcal{Q}(S_n) = \frac{2}{3} - \frac{2}{3n}
  + \frac{2}{3n} \frac{\binom{n}{n/2}}{2^n} \mathbf{1}_{n\text{ even}}.$$ -/
theorem optRandSecondWinProb_starTree {n : ℕ} (hn : 0 < n) :
    optRandSecondWinProb (starTree n) =
      2 / 3 - 2 / (3 * (n : ℝ)) +
        if Even n then
          2 / (3 * (n : ℝ)) * (Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n
        else 0 := by
  rw [even_binom_ite_eq_starOddCentralBinom]
  exact (starTree_winProb_closed_form_aux n hn).2

/-- Exact optimal first-player win probability on `SimpleGraph.starGraph r` on a finite vertex
type `V`. -/
theorem optRandFirstWinProb_starGraph {V : Type*} [Fintype V] (r : V) :
    optRandFirstWinProb (SimpleGraph.starGraph r) =
      2 / 3 - 1 / (3 * (Fintype.card V : ℝ)) +
        if Odd (Fintype.card V) then
          2 / (3 * (Fintype.card V : ℝ)) *
            (Nat.choose (Fintype.card V - 1) ((Fintype.card V - 1) / 2) : ℝ) /
            (2 : ℝ) ^ (Fintype.card V - 1)
        else 0 := by
  rw [Iso.optRandFirstWinProb_eq (starGraphIsoStarTree r),
    optRandFirstWinProb_starTree (Fintype.card_pos_iff.mpr ⟨r⟩)]

/-- Exact optimal second-player win probability on `SimpleGraph.starGraph r` on a finite vertex
type `V`. -/
theorem optRandSecondWinProb_starGraph {V : Type*} [Fintype V] (r : V) :
    optRandSecondWinProb (SimpleGraph.starGraph r) =
      2 / 3 - 2 / (3 * (Fintype.card V : ℝ)) +
        if Even (Fintype.card V) then
          2 / (3 * (Fintype.card V : ℝ)) *
            (Nat.choose (Fintype.card V) (Fintype.card V / 2) : ℝ) /
            (2 : ℝ) ^ Fintype.card V
        else 0 := by
  rw [Iso.optRandSecondWinProb_eq (starGraphIsoStarTree r),
    optRandSecondWinProb_starTree (Fintype.card_pos_iff.mpr ⟨r⟩)]

private lemma tendsto_div_mul_starOddCentralBinom (f : ℕ → ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ 2 / (3 * (n : ℝ)) * starOddCentralBinom (f n))
      Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (1 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 / 3 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards with n
    exact mul_nonneg (by positivity) (starOddCentralBinom_nonneg (f n))
  · filter_upwards with n
    have hle := starOddCentralBinom_le_one (f n)
    have hpos : 0 ≤ 2 / (3 * (n : ℝ)) := by positivity
    calc
      2 / (3 * (n : ℝ)) * starOddCentralBinom (f n) ≤ 2 / (3 * (n : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hle hpos
      _ = (2 / 3 : ℝ) * (1 / (n : ℝ)) := by ring

private lemma tendsto_star_linear_plus_binom (a : ℝ) (f : ℕ → ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ 2 / 3 - a / (3 * (n : ℝ)) + 2 / (3 * (n : ℝ)) * starOddCentralBinom (f n))
      Filter.atTop (nhds (2 / 3)) := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (a / 3) * (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := a / 3)).mul tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Filter.Tendsto
      (fun n : ℕ ↦ (2 / 3 : ℝ) - (a / 3) * (1 / (n : ℝ)) +
        2 / (3 * (n : ℝ)) * starOddCentralBinom (f n))
      Filter.atTop (nhds ((2 / 3 : ℝ) - 0 + 0)) :=
    (tendsto_const_nhds.sub h1).add (tendsto_div_mul_starOddCentralBinom f)
  rw [show ((2 / 3 : ℝ) - 0 + 0) = 2 / 3 by ring] at h2
  exact h2.congr fun n ↦ by ring

/-- As $n \to \infty$, the optimal first-player win probability $\mathcal{P}(S_n)$ on stars
converges to $2 / 3$. -/
theorem tendsto_optRandFirstWinProb_starTree :
    Filter.Tendsto (fun n : ℕ ↦ optRandFirstWinProb (starTree n)) Filter.atTop (nhds (2 / 3)) := by
  refine (tendsto_star_linear_plus_binom 1 id).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact ((starTree_winProb_closed_form_aux n hn).1).symm

/-- As $n \to \infty$, the optimal second-player win probability $\mathcal{Q}(S_n)$ on stars
converges to $2 / 3$. -/
theorem tendsto_optRandSecondWinProb_starTree :
    Filter.Tendsto (fun n : ℕ ↦ optRandSecondWinProb (starTree n))
      Filter.atTop (nhds (2 / 3)) := by
  refine (tendsto_star_linear_plus_binom 2 (· + 1)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact ((starTree_winProb_closed_form_aux n hn).2).symm

/-- Scaled star identity $m \mathcal{P}(S_m) = \frac{2}{3} m - \frac{1}{3} + \frac{2}{3} C(m)$ for
every positive integer $m$. -/
theorem mul_optRandFirstWinProb_starTree_eq {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * optRandFirstWinProb (starTree m) =
      2 / 3 * (m : ℝ) - 1 / 3 + 2 / 3 * starOddCentralBinom m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [(starTree_winProb_closed_form_aux m hm).1]
  field_simp [hm_ne]

/-- Scaled star identity $m \mathcal{Q}(S_m) = \frac{2}{3} m - \frac{2}{3} + \frac{2}{3} C(m + 1)$
for every positive integer $m$. -/
theorem mul_optRandSecondWinProb_starTree_eq {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * optRandSecondWinProb (starTree m) =
      2 / 3 * (m : ℝ) - 2 / 3 + 2 / 3 * starOddCentralBinom (m + 1) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [(starTree_winProb_closed_form_aux m hm).2]
  field_simp [hm_ne]

/-- Lower linear bound $\frac{2}{3} m - \frac{2}{3} \le m \mathcal{Q}(S_m)$ for every positive
integer $m$. -/
theorem le_mul_optRandSecondWinProb_starTree {m : ℕ} (hm : 0 < m) :
    2 / 3 * (m : ℝ) - 2 / 3 ≤ (m : ℝ) * optRandSecondWinProb (starTree m) := by
  rw [mul_optRandSecondWinProb_starTree_eq hm]
  linarith [starOddCentralBinom_nonneg (m + 1)]

/-- Upper linear bound $m \mathcal{Q}(S_m) \le \frac{2}{3} m - \frac{1}{3}$ for every positive
integer $m$. -/
theorem mul_optRandSecondWinProb_starTree_le {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * optRandSecondWinProb (starTree m) ≤ 2 / 3 * (m : ℝ) - 1 / 3 := by
  rw [mul_optRandSecondWinProb_starTree_eq hm]
  have hle := starOddCentralBinom_le_half (m := m + 1) (by omega)
  linarith

/-- Superadditivity of $n \mapsto n \mathcal{Q}(S_n)$ across all natural numbers:
$m \mathcal{Q}(S_m) + n \mathcal{Q}(S_n) \le (m + n) \mathcal{Q}(S_{m + n})$. -/
theorem superadditive_mul_optRandSecondWinProb_starTree (m n : ℕ) :
    (m : ℝ) * optRandSecondWinProb (starTree m) + (n : ℝ) * optRandSecondWinProb (starTree n) ≤
      ((m + n : ℕ) : ℝ) * optRandSecondWinProb (starTree (m + n)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Nat.zero_add]; simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hm : 0 < m := Nat.pos_of_ne_zero hm0
      have hn : 0 < n := Nat.pos_of_ne_zero hn0
      have hmn : 0 < m + n := by omega
      have h1 := mul_optRandSecondWinProb_starTree_le hm
      have h2 := mul_optRandSecondWinProb_starTree_le hn
      have h3 := le_mul_optRandSecondWinProb_starTree hmn
      push_cast at h3 ⊢
      linarith

end StarClosedFormAndSuperadditivity

/-! ### 4. Exact Win Probabilities, Endpoint Optimality, and Asymptotics on Paths -/

section PathWinProbabilities

/-- Bellman recurrence for `optRandFirstMoveWinProb` at vertex `i : Fin n` on
`SimpleGraph.pathGraph n` in terms of the two subpaths of orders `(i : ℕ)` and
`n - 1 - (i : ℕ)`. -/
theorem optRandFirstMoveWinProb_pathGraph_rec {n : ℕ} (i : Fin n) :
    optRandFirstMoveWinProb (SimpleGraph.pathGraph n) i =
      1 / (n : ℝ) +
        ((i : ℕ) : ℝ) / (n : ℝ) * optRandSecondWinProb (SimpleGraph.pathGraph (i : ℕ)) +
        ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) *
          optRandSecondWinProb (SimpleGraph.pathGraph (n - 1 - (i : ℕ))) := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  have hi1 : (i : ℕ) ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  rw [optRandFirstMoveWinProb_eq, Fintype.card_fin,
    tsum_connectedComponent_pathGraph_compl i optRandSecondWinProb
      (fun e ↦ Iso.optRandSecondWinProb_eq e),
    Nat.cast_sub hi1, Nat.cast_sub hn1, Nat.cast_one]
  ring

/-- Bellman recurrence for `optRandSecondMoveWinProb` at vertex `i : Fin n` on
`SimpleGraph.pathGraph n` in terms of the two subpaths of orders `(i : ℕ)` and
`n - 1 - (i : ℕ)`. -/
theorem optRandSecondMoveWinProb_pathGraph_rec {n : ℕ} (i : Fin n) :
    optRandSecondMoveWinProb (SimpleGraph.pathGraph n) i =
      ((i : ℕ) : ℝ) / (n : ℝ) * optRandFirstWinProb (SimpleGraph.pathGraph (i : ℕ)) +
        ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) *
          optRandFirstWinProb (SimpleGraph.pathGraph (n - 1 - (i : ℕ))) := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  have hi1 : (i : ℕ) ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  rw [optRandSecondMoveWinProb_eq, Fintype.card_fin,
    tsum_connectedComponent_pathGraph_compl i optRandFirstWinProb
      (fun e ↦ Iso.optRandFirstWinProb_eq e),
    Nat.cast_sub hi1, Nat.cast_sub hn1, Nat.cast_one]
  ring

private lemma pathSplitTerms_congr {n : ℕ} (i : Fin n) (g₁ g₂ : ℕ → ℝ)
    (hg : ∀ m : ℕ, m < n → 0 < m → g₁ m = g₂ m) :
    ((i : ℕ) : ℝ) / (n : ℝ) * g₁ (i : ℕ) = ((i : ℕ) : ℝ) / (n : ℝ) * g₂ (i : ℕ) ∧
    ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * g₁ (n - 1 - (i : ℕ)) =
      ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * g₂ (n - 1 - (i : ℕ)) := by
  have hn1 : 1 ≤ n := by have := i.isLt; omega
  have hi1 : (i : ℕ) ≤ n - 1 := Nat.le_pred_of_lt i.isLt
  have hcast : ((n - 1 - (i : ℕ) : ℕ) : ℝ) = (n : ℝ) - 1 - ((i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hi1, Nat.cast_sub hn1, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
    · simp [h0]
    · rw [hg (i : ℕ) i.isLt hpos]
  · rw [← hcast]
    rcases Nat.eq_zero_or_pos (n - 1 - (i : ℕ)) with h0 | hpos
    · simp [h0]
    · rw [hg (n - 1 - (i : ℕ)) (by omega) hpos]

private lemma pathGraph_winProb_eq_seq_aux :
    ∀ n : ℕ, 0 < n →
      optRandFirstWinProb (SimpleGraph.pathGraph n) = pathOptFirstSeq n ∧
      optRandSecondWinProb (SimpleGraph.pathGraph n) = pathOptSecondSeq n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    refine ⟨?_, ?_⟩
    · rw [optRandFirstWinProb_eq_sup', pathOptFirstSeq_eq_sup'_fin hn]
      refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
      rcases pathSplitTerms_congr i (fun m ↦ optRandSecondWinProb (SimpleGraph.pathGraph m))
        pathOptSecondSeq (fun m hm hm0 ↦ (ih m hm hm0).2) with ⟨hL, hR⟩
      rw [optRandFirstMoveWinProb_pathGraph_rec i, hL, hR]
    · rw [optRandSecondWinProb_eq_avg, Fintype.card_fin, pathOptSecondSeq_eq_avg_fin hn]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases pathSplitTerms_congr i (fun m ↦ optRandFirstWinProb (SimpleGraph.pathGraph m))
        pathOptFirstSeq (fun m hm hm0 ↦ (ih m hm hm0).1) with ⟨hL, hR⟩
      rw [optRandSecondMoveWinProb_pathGraph_rec i, hL, hR]

/-- On a path graph `SimpleGraph.pathGraph n` with `n > 0`, the optimal first-player win
probability against a uniform-random opponent equals `pathOptFirstSeq n` ($p_n$). -/
theorem optRandFirstWinProb_pathGraph {n : ℕ} (hn : 0 < n) :
    optRandFirstWinProb (SimpleGraph.pathGraph n) = pathOptFirstSeq n :=
  (pathGraph_winProb_eq_seq_aux n hn).1

/-- On a path graph `SimpleGraph.pathGraph n` with `n > 0`, the optimal second-player win
probability against a uniform-random opponent equals `pathOptSecondSeq n` ($q_n$). -/
theorem optRandSecondWinProb_pathGraph {n : ℕ} (hn : 0 < n) :
    optRandSecondWinProb (SimpleGraph.pathGraph n) = pathOptSecondSeq n :=
  (pathGraph_winProb_eq_seq_aux n hn).2

/-- Closed-form move win probability for the optimal first player guessing `i : Fin n` on
`SimpleGraph.pathGraph n` in terms of `pathOptSecondSeq`. -/
theorem optRandFirstMoveWinProb_pathGraph {n : ℕ} (i : Fin n) :
    optRandFirstMoveWinProb (SimpleGraph.pathGraph n) i =
      1 / (n : ℝ) + ((i : ℕ) : ℝ) / (n : ℝ) * pathOptSecondSeq (i : ℕ) +
        ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * pathOptSecondSeq (n - 1 - (i : ℕ)) := by
  rcases pathSplitTerms_congr i (fun m ↦ optRandSecondWinProb (SimpleGraph.pathGraph m))
    pathOptSecondSeq (fun _ _ hm0 ↦ optRandSecondWinProb_pathGraph hm0) with ⟨hL, hR⟩
  rw [optRandFirstMoveWinProb_pathGraph_rec i, hL, hR]

/-- Closed-form conditional win probability for the optimal second player after random initial
guess `i : Fin n` on `SimpleGraph.pathGraph n` in terms of `pathOptFirstSeq`. -/
theorem optRandSecondMoveWinProb_pathGraph {n : ℕ} (i : Fin n) :
    optRandSecondMoveWinProb (SimpleGraph.pathGraph n) i =
      ((i : ℕ) : ℝ) / (n : ℝ) * pathOptFirstSeq (i : ℕ) +
        ((n : ℝ) - 1 - ((i : ℕ) : ℝ)) / (n : ℝ) * pathOptFirstSeq (n - 1 - (i : ℕ)) := by
  rcases pathSplitTerms_congr i (fun m ↦ optRandFirstWinProb (SimpleGraph.pathGraph m))
    pathOptFirstSeq (fun _ _ hm0 ↦ optRandFirstWinProb_pathGraph hm0) with ⟨hL, hR⟩
  rw [optRandSecondMoveWinProb_pathGraph_rec i, hL, hR]

/-- Choosing the left endpoint `⟨0, hn⟩` of `SimpleGraph.pathGraph n` achieves the optimal
first-player win probability. -/
theorem optRandFirstMoveWinProb_pathGraph_zero {n : ℕ} (hn : 0 < n) :
    optRandFirstMoveWinProb (SimpleGraph.pathGraph n) ⟨0, hn⟩ =
      optRandFirstWinProb (SimpleGraph.pathGraph n) := by
  rw [optRandFirstMoveWinProb_pathGraph ⟨0, hn⟩, optRandFirstWinProb_pathGraph hn,
    pathOptFirstSeq_eq_endpoint hn]; simp

/-- Choosing the right endpoint `⟨n - 1, _⟩` of `SimpleGraph.pathGraph n` achieves the optimal
first-player win probability. -/
theorem optRandFirstMoveWinProb_pathGraph_last {n : ℕ} (hn : 0 < n) :
    optRandFirstMoveWinProb (SimpleGraph.pathGraph n) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      optRandFirstWinProb (SimpleGraph.pathGraph n) := by
  rw [optRandFirstMoveWinProb_pathGraph ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
    optRandFirstWinProb_pathGraph hn, pathOptFirstSeq_eq_endpoint hn]
  dsimp only; rw [Nat.sub_self, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring

/-- Any graph isomorphic to `SimpleGraph.pathGraph n` (`n > 0`) has optimal first-player win
probability `pathOptFirstSeq n`. -/
theorem optRandFirstWinProb_of_iso_pathGraph {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (e : T ≃g SimpleGraph.pathGraph n) (hn : 0 < n) : optRandFirstWinProb T = pathOptFirstSeq n :=
  (Iso.optRandFirstWinProb_eq e).trans (optRandFirstWinProb_pathGraph hn)

/-- Any graph isomorphic to `SimpleGraph.pathGraph n` (`n > 0`) has optimal second-player win
probability `pathOptSecondSeq n`. -/
theorem optRandSecondWinProb_of_iso_pathGraph {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (e : T ≃g SimpleGraph.pathGraph n) (hn : 0 < n) : optRandSecondWinProb T = pathOptSecondSeq n :=
  (Iso.optRandSecondWinProb_eq e).trans (optRandSecondWinProb_pathGraph hn)

/-- `Nonempty`-isomorphism variant of `optRandFirstWinProb_of_iso_pathGraph`. -/
theorem optRandFirstWinProb_of_nonempty_iso_pathGraph {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (he : Nonempty (T ≃g SimpleGraph.pathGraph n)) (hn : 0 < n) :
    optRandFirstWinProb T = pathOptFirstSeq n :=
  let ⟨e⟩ := he; optRandFirstWinProb_of_iso_pathGraph e hn

/-- `Nonempty`-isomorphism variant of `optRandSecondWinProb_of_iso_pathGraph`. -/
theorem optRandSecondWinProb_of_nonempty_iso_pathGraph {V : Type*} {T : SimpleGraph V} {n : ℕ}
    (he : Nonempty (T ≃g SimpleGraph.pathGraph n)) (hn : 0 < n) :
    optRandSecondWinProb T = pathOptSecondSeq n :=
  let ⟨e⟩ := he; optRandSecondWinProb_of_iso_pathGraph e hn

/-- As $n \to \infty$, the optimal first-player win probability $\mathcal{P}(P_n)$ on path graphs
converges to $(1 + e^{-2}) / 2$. -/
theorem tendsto_optRandFirstWinProb_pathGraph :
    Filter.Tendsto (fun n : ℕ ↦ optRandFirstWinProb (SimpleGraph.pathGraph n))
      Filter.atTop (nhds ((1 + Real.exp (-2)) / 2)) := by
  refine tendsto_pathOptFirstSeq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with _ h
  exact (optRandFirstWinProb_pathGraph h).symm

/-- As $n \to \infty$, the optimal second-player win probability $\mathcal{Q}(P_n)$ on path graphs
converges to $(1 + e^{-2}) / 2$. -/
theorem tendsto_optRandSecondWinProb_pathGraph :
    Filter.Tendsto (fun n : ℕ ↦ optRandSecondWinProb (SimpleGraph.pathGraph n))
      Filter.atTop (nhds ((1 + Real.exp (-2)) / 2)) := by
  refine tendsto_pathOptSecondSeq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with _ h
  exact (optRandSecondWinProb_pathGraph h).symm

end PathWinProbabilities

end Papers.arxiv_2008_11543
