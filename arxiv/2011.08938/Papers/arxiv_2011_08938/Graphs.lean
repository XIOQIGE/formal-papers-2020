module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
Thomas Michael Keller, and Dawei Shen, "The Adjacency Spectra of Some Families of Minimally
Connected Prime Graphs", arXiv:2011.08938, https://arxiv.org/abs/2011.08938.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Minimally Connected Prime Graph Families (`arxiv-2011.08938`)

Canonical graph constructions and structural APIs for the families of minimally connected prime
graphs studied in Chris Florez, Jonathan Higgins, Kyle Huang, Thomas Michael Keller, and Dawei
Shen, *The Adjacency Spectra of Some Families of Minimally Connected Prime Graphs*
(`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **Complete bridge graphs `completeBridgeGraph` ($B_{m,n}$)** and the admissibility predicate
   `IsMinimallyConnectedBridgePair`, together with connectivity, exact vertex degrees, maximum
   degree, edge count, self-complementarity of $B_{2,2}$, and the characteristic polynomial via the
   Cvetković–Doob–Sachs bridge recurrence.
2. **Suspension graphs `suspensionGraph` ($S(m,n)$)** and indicator vector `suspensionVec`,
   together with the block-matrix decomposition of $A(S(m,n))$ and connectivity for
   `2 ≤ m ∨ 2 ≤ n`.
3. **Vertex duplication and reseminant graphs**: `duplicateVertex`, `duplicateVertexFin`,
   `ReseminantSeq`, `sameVertexSeq`, `IsReseminant`, `IsSameVertexReseminant`, `tildeRGraph`
   ($\tilde{R}_n$), and the $5$-cycle clique blowup `c5Blowup`, plus Figure 1 witnesses.

## Main declarations

- **Admissible bridge pairs & $B_{m,n}$**: `IsMinimallyConnectedBridgePair`, `completeBridgeGraph`,
  `connected_completeBridgeGraph`, `degree_completeBridgeGraph_inl`,
  `degree_completeBridgeGraph_inr`, `maxDegree_completeBridgeGraph`,
  `card_edgeFinset_completeBridgeGraph`, `completeBridgeGraphTwoTwoIsoCompl`,
  `charpoly_adjMatrix_completeBridgeGraph`, `charpoly_adjMatrix_completeBridgeGraph_of_two_le`.
- **Suspension graphs $S(m,n)$**: `suspensionVec`, `suspensionGraph`,
  `not_suspensionGraph_adj_inr_inr`, `adjMatrix_suspensionGraph_fromBlocks`,
  `connected_suspensionGraph`.
- **Vertex duplication, reseminant graphs & $C_5$ blowups**: `duplicateVertex`,
  `not_duplicateVertex_adj_none_none`, `isoDuplicateVertex`, `duplicateVertexFin`,
  `not_duplicateVertexFin_adj_last_last`, `duplicateVertexFinIso`, `ReseminantSeq`,
  `ReseminantSeq.graph`, `sameVertexSeq`, `IsReseminant`, `isReseminant_cycleGraph_five`,
  `IsReseminant.duplicateVertex`, `iso_isReseminant_iff`, `IsSameVertexReseminant`,
  `IsSameVertexReseminant.isReseminant`, `iso_isSameVertexReseminant_iff`, `tildeRGraph`,
  `tildeRGraph_zero`, `isSameVertexReseminant_tildeRGraph`, `isReseminant_tildeRGraph`,
  `c5Blowup`, `degree_c5Blowup`, `card_c5Blowup`, `c5BlowupOnesIsoCycleGraphFive`.
- **Figure 1 witnesses**: `completeBridgeGraph_four_three_connected`,
  `suspensionGraph_four_three_connected`, `tildeRGraph_one_edgeFinset_card`,
  `isMinimallyConnectedBridgePair_four_three`.

## Source correspondence

- Section 1 (`B_{m,n}`, `S(m,n)`, vertex duplication, `\mathcal{R}`, `\tilde{\mathcal{R}}`,
  `\tilde{R}_n`, ): `IsMinimallyConnectedBridgePair`, `completeBridgeGraph`,
  `suspensionVec`, `suspensionGraph`, `duplicateVertex`, `duplicateVertexFin`, `ReseminantSeq`,
  `sameVertexSeq`, `IsReseminant`, `IsSameVertexReseminant`, `tildeRGraph`, and the Figure 1
  witnesses `completeBridgeGraph_four_three_connected`, `suspensionGraph_four_three_connected`,
  `tildeRGraph_one_edgeFinset_card`, `isMinimallyConnectedBridgePair_four_three`.
- Section 2 ( and `B_{2,2}` self-complementarity):
  `completeBridgeGraph_adj_*`, `completeBridgeGraphTwoTwoIsoCompl`,
  `adjMatrix_suspensionGraph_fromBlocks`.
- Section 3 (`e(B_{m,n})` and maximum degree): `degree_completeBridgeGraph_inl`,
  `degree_completeBridgeGraph_inr`, `maxDegree_completeBridgeGraph`,
  `card_edgeFinset_completeBridgeGraph`, `charpoly_adjMatrix_completeBridgeGraph`.
- Section 4 (`\mathcal{R}`, `\tilde{R}_n`, and 5-part vertex partitions): `c5Blowup`,
  `degree_c5Blowup`, `card_c5Blowup`, `c5BlowupOnesIsoCycleGraphFive`.

## Formalization Notes

None.
-/

@[expose] public section

open SimpleGraph
open scoped Polynomial

namespace Papers.arxiv_2011_08938

/-! ### 1. Admissible Complete Bridge Pairs -/

section BridgePair

/-- Admissibility condition for a complete bridge graph `B_{m,n}` (`m ≥ n`) to be a minimally
connected prime graph of a finite solvable group: `1 < n ≤ m`, `(m, n) = (2, 1)`, or
`(m, n) = (1, 1)`. -/
def IsMinimallyConnectedBridgePair (m n : ℕ) : Prop :=
  (1 < n ∧ n ≤ m) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 1)

/-- Definitional expansion of `IsMinimallyConnectedBridgePair`. -/
theorem isMinimallyConnectedBridgePair_def (m n : ℕ) :
    IsMinimallyConnectedBridgePair m n =
      ((1 < n ∧ n ≤ m) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 1)) :=
  rfl

/-- Equivalence unfolding `IsMinimallyConnectedBridgePair`. -/
@[grind =]
theorem isMinimallyConnectedBridgePair_iff {m n : ℕ} :
    IsMinimallyConnectedBridgePair m n ↔
      (1 < n ∧ n ≤ m) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 1) :=
  Iff.rfl

/-- The left clique size of any admissible bridge pair satisfies `1 ≤ m`. -/
theorem IsMinimallyConnectedBridgePair.one_le_left {m n : ℕ}
    (h : IsMinimallyConnectedBridgePair m n) : 1 ≤ m := by
  rcases h with ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- The right clique size of any admissible bridge pair satisfies `1 ≤ n`. -/
theorem IsMinimallyConnectedBridgePair.one_le_right {m n : ℕ}
    (h : IsMinimallyConnectedBridgePair m n) : 1 ≤ n := by
  rcases h with ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Every admissible bridge pair satisfies `n ≤ m`. -/
theorem IsMinimallyConnectedBridgePair.le {m n : ℕ}
    (h : IsMinimallyConnectedBridgePair m n) : n ≤ m := by
  rcases h with ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Any admissible bridge pair with `4 < m + n` satisfies `2 ≤ n`. -/
theorem IsMinimallyConnectedBridgePair.two_le_of_four_lt_add {m n : ℕ}
    (h : IsMinimallyConnectedBridgePair m n) (h4 : 4 < m + n) : 2 ≤ n := by
  rcases h with ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- Any admissible bridge pair with `4 < m + n` satisfies `3 ≤ m`. -/
theorem IsMinimallyConnectedBridgePair.three_le_left_of_four_lt_add {m n : ℕ}
    (h : IsMinimallyConnectedBridgePair m n) (h4 : 4 < m + n) : 3 ≤ m := by
  rcases h with ⟨_, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

end BridgePair

/-! ### 2. Complete Bridge Graphs `B_{m,n}` -/

section CompleteBridgeGraph

/-- The complete bridge graph `B_{m,n}` on `Fin m ⊕ Fin n`, formed from `K_m` and `K_n` by adding
a single bridge edge between `.inl ⟨m - 1, _⟩` and `.inr ⟨0, _⟩`. -/
def completeBridgeGraph (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    SimpleGraph (Fin m ⊕ Fin n) :=
  bridgeJoin (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n))
    ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ⟨0, hn⟩

/-- Definitional expansion of `completeBridgeGraph`. -/
theorem completeBridgeGraph_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    completeBridgeGraph m n hm hn =
      bridgeJoin (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n))
        ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ⟨0, hn⟩ :=
  rfl

/-- Decidability of adjacency in `completeBridgeGraph`. -/
instance instDecidableRelCompleteBridgeGraphAdj (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    DecidableRel (completeBridgeGraph m n hm hn).Adj
  | .inl u, .inl v =>
      decidable_of_iff (u ≠ v) (by simp [completeBridgeGraph_def])
  | .inr w, .inr z =>
      decidable_of_iff (w ≠ z) (by simp [completeBridgeGraph_def])
  | .inl u, .inr w =>
      decidable_of_iff (u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ w = ⟨0, hn⟩)
        (by simp [completeBridgeGraph_def])
  | .inr w, .inl u =>
      decidable_of_iff (u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ w = ⟨0, hn⟩)
        (by simp [completeBridgeGraph_def])

section CompleteBridgeAPI

variable {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}

@[simp, grind =]
theorem completeBridgeGraph_adj_inl_inl (u v : Fin m) :
    (completeBridgeGraph m n hm hn).Adj (.inl u) (.inl v) ↔ u ≠ v := by
  rw [completeBridgeGraph_def]
  simp

@[simp, grind =]
theorem completeBridgeGraph_adj_inr_inr (w z : Fin n) :
    (completeBridgeGraph m n hm hn).Adj (.inr w) (.inr z) ↔ w ≠ z := by
  rw [completeBridgeGraph_def]
  simp

@[simp, grind =]
theorem completeBridgeGraph_adj_inl_inr (u : Fin m) (w : Fin n) :
    (completeBridgeGraph m n hm hn).Adj (.inl u) (.inr w) ↔
      u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ w = ⟨0, hn⟩ := by
  rw [completeBridgeGraph_def]
  simp

@[simp, grind =]
theorem completeBridgeGraph_adj_inr_inl (w : Fin n) (u : Fin m) :
    (completeBridgeGraph m n hm hn).Adj (.inr w) (.inl u) ↔
      u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ w = ⟨0, hn⟩ := by
  rw [completeBridgeGraph_def]
  simp

/-- Every complete bridge graph `B_{m,n}` (`1 ≤ m`, `1 ≤ n`) is connected. -/
theorem connected_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (completeBridgeGraph m n hm hn).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let a : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  let b : Fin n := ⟨0, hn⟩
  have hab : (completeBridgeGraph m n hm hn).Reachable (.inl a) (.inr b) :=
    Adj.reachable ((completeBridgeGraph_adj_inl_inr a b).mpr ⟨rfl, rfl⟩)
  refine ⟨.inl a, ?_⟩
  rintro (u | w)
  · rcases eq_or_ne a u with rfl | hau
    · exact Reachable.rfl
    · exact Adj.reachable ((completeBridgeGraph_adj_inl_inl a u).mpr hau)
  · rcases eq_or_ne b w with rfl | hbw
    · exact hab
    · exact hab.trans (Adj.reachable ((completeBridgeGraph_adj_inr_inr b w).mpr hbw))

/-- Degree of a vertex `.inl u` in `completeBridgeGraph m n hm hn`: `m` at the bridge vertex
`⟨m - 1, _⟩` and `m - 1` elsewhere in `K_m`. -/
theorem degree_completeBridgeGraph_inl (u : Fin m) :
    (completeBridgeGraph m n hm hn).degree (.inl u) =
      if u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then m else m - 1 := by
  have hdeg :
      (completeBridgeGraph m n hm hn).degree (.inl u) =
        (bridgeJoin (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n))
          ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ⟨0, hn⟩).degree (.inl u) := by
    simp only [← card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_neighborFinset, mem_neighborFinset]
    rfl
  rw [hdeg, degree_bridgeJoin_inl]
  simp only [complete_graph_degree, Fintype.card_fin]
  split_ifs <;> omega

/-- Degree of a vertex `.inr w` in `completeBridgeGraph m n hm hn`: `n` at the bridge vertex
`⟨0, _⟩` and `n - 1` elsewhere in `K_n`. -/
theorem degree_completeBridgeGraph_inr (w : Fin n) :
    (completeBridgeGraph m n hm hn).degree (.inr w) =
      if w = ⟨0, hn⟩ then n else n - 1 := by
  have hdeg :
      (completeBridgeGraph m n hm hn).degree (.inr w) =
        (bridgeJoin (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n))
          ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ⟨0, hn⟩).degree (.inr w) := by
    simp only [← card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_neighborFinset, mem_neighborFinset]
    rfl
  rw [hdeg, degree_bridgeJoin_inr]
  simp only [complete_graph_degree, Fintype.card_fin]
  split_ifs <;> omega

/-- Whenever `n ≤ m`, the maximum vertex degree of `completeBridgeGraph m n hm hn` is `m`. -/
theorem maxDegree_completeBridgeGraph (hnm : n ≤ m) :
    (completeBridgeGraph m n hm hn).maxDegree = m := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ m ?_) ?_
  · rintro (u | w)
    · rw [degree_completeBridgeGraph_inl]
      split_ifs <;> omega
    · rw [degree_completeBridgeGraph_inr]
      split_ifs <;> omega
  · have hle := (completeBridgeGraph m n hm hn).degree_le_maxDegree
      (.inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)
    simpa [degree_completeBridgeGraph_inl] using hle

/-- The number of edges of `completeBridgeGraph m n hm hn` is `m.choose 2 + n.choose 2 + 1`. -/
theorem card_edgeFinset_completeBridgeGraph :
    (completeBridgeGraph m n hm hn).edgeFinset.card = m.choose 2 + n.choose 2 + 1 := by
  have hsum := (completeBridgeGraph m n hm hn).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hsum
  have hL : ∑ u : Fin m, (completeBridgeGraph m n hm hn).degree (.inl u) =
      2 * m.choose 2 + 1 := by
    let a : Fin m := ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    have hrewrite :
        (∑ u : Fin m, (completeBridgeGraph m n hm hn).degree (.inl u)) =
          ∑ u : Fin m, ((m - 1) + if u = a then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [degree_completeBridgeGraph_inl]
      split_ifs <;> omega
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Nat.choose_two_right]
    have hdiv : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  have hR : ∑ w : Fin n, (completeBridgeGraph m n hm hn).degree (.inr w) =
      2 * n.choose 2 + 1 := by
    let b : Fin n := ⟨0, hn⟩
    have hrewrite :
        (∑ w : Fin n, (completeBridgeGraph m n hm hn).degree (.inr w)) =
          ∑ w : Fin n, ((n - 1) + if w = b then 1 else 0) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [degree_completeBridgeGraph_inr]
      split_ifs <;> omega
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Nat.choose_two_right]
    have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    omega
  rw [hL, hR] at hsum
  omega

end CompleteBridgeAPI

/-- Self-complementarity of `B_{2,2}`: `completeBridgeGraph 2 2` is isomorphic to its complement.
-/
def completeBridgeGraphTwoTwoIsoCompl :
    completeBridgeGraph 2 2 (by decide) (by decide) ≃g
      (completeBridgeGraph 2 2 (by decide) (by decide))ᶜ where
  toEquiv :=
    { toFun
        | .inl 0 => .inl 1
        | .inl 1 => .inr 1
        | .inr 0 => .inl 0
        | .inr 1 => .inr 0
      invFun
        | .inl 0 => .inr 0
        | .inl 1 => .inl 0
        | .inr 0 => .inr 1
        | .inr 1 => .inl 1
      left_inv := by rintro (x | x) <;> fin_cases x <;> rfl
      right_inv := by rintro (x | x) <;> fin_cases x <;> rfl }
  map_rel_iff' {x y} := by
    rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
      simp [compl_adj]

private lemma charpoly_induce_ne_complete_fin {k : ℕ} (a : Fin k)
    (R : Type*) [CommRing R] :
    (((⊤ : SimpleGraph (Fin k)).induce {v | v ≠ a}).adjMatrix R).charpoly =
      ((⊤ : SimpleGraph (Fin (k - 1))).adjMatrix R).charpoly := by
  have hcard : Fintype.card ↑({v : Fin k | v ≠ a} : Set (Fin k)) = k - 1 := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun x ↦
        x ∈ ({v : Fin k | v ≠ a} : Set (Fin k))) = Finset.univ.erase a by ext x; simp,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let e : (⊤ : SimpleGraph ↑({v : Fin k | v ≠ a} : Set (Fin k))) ≃g
      (⊤ : SimpleGraph (Fin (k - 1))) :=
    { toEquiv := Fintype.equivFinOfCardEq hcard
      map_rel_iff' := by simp }
  have hadj : ((⊤ : SimpleGraph (Fin k)).induce {v | v ≠ a}).adjMatrix R =
      (⊤ : SimpleGraph ↑({v : Fin k | v ≠ a} : Set (Fin k))).adjMatrix R := by
    ext i j
    simp [adjMatrix_apply, Subtype.ext_iff]
  rw [hadj, e.charpoly_adjMatrix_eq R]

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of
`completeBridgeGraph m n hm hn` satisfies the Cvetković–Doob–Sachs bridge decomposition in terms of
complete-graph characteristic polynomials. -/
theorem charpoly_adjMatrix_completeBridgeGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (R : Type*) [CommRing R] :
    ((completeBridgeGraph m n hm hn).adjMatrix R).charpoly =
      (Polynomial.X - ((m - 1 : ℕ) : R[X])) * (Polynomial.X + 1) ^ (m - 1) *
        ((Polynomial.X - ((n - 1 : ℕ) : R[X])) * (Polynomial.X + 1) ^ (n - 1)) -
        ((⊤ : SimpleGraph (Fin (m - 1))).adjMatrix R).charpoly *
          ((⊤ : SimpleGraph (Fin (n - 1))).adjMatrix R).charpoly := by
  have hm_ne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hn_ne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hadj : (completeBridgeGraph m n hm hn).adjMatrix R =
      (bridgeJoin (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n))
        ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ⟨0, hn⟩).adjMatrix R := by
    ext (x | x) (y | y) <;> simp [adjMatrix_apply]
  rw [hadj, charpoly_adjMatrix_bridgeJoin,
    charpoly_adjMatrix_top (V := Fin m) R, charpoly_adjMatrix_top (V := Fin n) R,
    Fintype.card_fin, Fintype.card_fin,
    charpoly_induce_ne_complete_fin _ R, charpoly_induce_ne_complete_fin _ R]

/-- Factored characteristic polynomial of `completeBridgeGraph m n` over any commutative ring `R`
when `2 ≤ m` and `2 ≤ n`. -/
theorem charpoly_adjMatrix_completeBridgeGraph_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (R : Type*) [CommRing R] :
    ((completeBridgeGraph m n (by omega) (by omega)).adjMatrix R).charpoly =
      (Polynomial.X + 1) ^ (m + n - 4) *
        ((Polynomial.X - ((m - 1 : ℕ) : R[X])) * (Polynomial.X + 1) *
          ((Polynomial.X - ((n - 1 : ℕ) : R[X])) * (Polynomial.X + 1)) -
          (Polynomial.X - ((m - 2 : ℕ) : R[X])) * (Polynomial.X - ((n - 2 : ℕ) : R[X]))) := by
  have hm1_ne : Nonempty (Fin (m - 1)) := ⟨⟨0, by omega⟩⟩
  have hn1_ne : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  rw [charpoly_adjMatrix_completeBridgeGraph, charpoly_adjMatrix_top (V := Fin (m - 1)) R,
    charpoly_adjMatrix_top (V := Fin (n - 1)) R, Fintype.card_fin, Fintype.card_fin]
  have hm_pow : (Polynomial.X + 1 : R[X]) ^ (m - 1) =
      (Polynomial.X + 1) ^ (m - 2) * (Polynomial.X + 1) := by
    rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
  have hn_pow : (Polynomial.X + 1 : R[X]) ^ (n - 1) =
      (Polynomial.X + 1) ^ (n - 2) * (Polynomial.X + 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  have hmn : m - 2 + (n - 2) = m + n - 4 := by omega
  rw [show m - 1 - 1 = m - 2 by omega, show n - 1 - 1 = n - 2 by omega,
    hm_pow, hn_pow, ← hmn, pow_add]
  ring

end CompleteBridgeGraph

/-! ### 3. Suspension Graphs `S(m,n)` -/

section SuspensionGraph

/-- Suspension adjacency indicator vector on `Fin m ⊕ Fin n`: `0` at the two bridge vertices
`.inl ⟨m - 1, _⟩` and `.inr ⟨0, _⟩`, and `1` elsewhere. -/
def suspensionVec (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (R : Type*) [Zero R] [One R] :
    Fin m ⊕ Fin n → R
  | .inl u => if u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 0 else 1
  | .inr v => if v = ⟨0, hn⟩ then 0 else 1

/-- Definitional expansion of `suspensionVec`. -/
theorem suspensionVec_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (R : Type*) [Zero R] [One R] :
    suspensionVec m n hm hn R = fun x ↦ match x with
      | .inl u => if u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 0 else 1
      | .inr v => if v = ⟨0, hn⟩ then 0 else 1 := by
  ext (u | v) <;> rfl

@[simp, grind =]
theorem suspensionVec_inl {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n} (R : Type*) [Zero R] [One R]
    (u : Fin m) :
    suspensionVec m n hm hn R (.inl u) =
      if u = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 0 else 1 :=
  rfl

@[simp, grind =]
theorem suspensionVec_inr {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n} (R : Type*) [Zero R] [One R]
    (v : Fin n) :
    suspensionVec m n hm hn R (.inr v) = if v = ⟨0, hn⟩ then 0 else 1 :=
  rfl

/-- The suspension graph `S(m,n)` on `(Fin m ⊕ Fin n) ⊕ Unit`, obtained from
`completeBridgeGraph m n hm hn` by adjoining `.inr ()` connected to all non-bridge vertices of
`B_{m,n}`. -/
def suspensionGraph (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    SimpleGraph ((Fin m ⊕ Fin n) ⊕ Unit) where
  Adj
    | .inl x, .inl y => (completeBridgeGraph m n hm hn).Adj x y
    | .inl x, .inr () =>
        x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩
    | .inr (), .inl x =>
        x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩
    | .inr (), .inr () => False
  symm.symm
    | .inl _, .inl _, h => (completeBridgeGraph m n hm hn).adj_symm h
    | .inl _, .inr (), h => h
    | .inr (), .inl _, h => h
  loopless.irrefl
    | .inl x, h => (completeBridgeGraph m n hm hn).loopless.irrefl x h

/-- Definitional expansion of `suspensionGraph`. -/
theorem suspensionGraph_def (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (suspensionGraph m n hm hn).Adj = fun a b ↦ match a, b with
      | .inl x, .inl y => (completeBridgeGraph m n hm hn).Adj x y
      | .inl x, .inr () =>
          x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩
      | .inr (), .inl x =>
          x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩
      | .inr (), .inr () => False :=
  rfl

/-- Decidability of adjacency in `suspensionGraph`. -/
instance instDecidableRelSuspensionGraphAdj (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    DecidableRel (suspensionGraph m n hm hn).Adj
  | .inl x, .inl y => inferInstanceAs (Decidable ((completeBridgeGraph m n hm hn).Adj x y))
  | .inl x, .inr () =>
      inferInstanceAs
        (Decidable (x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩))
  | .inr (), .inl x =>
      inferInstanceAs
        (Decidable (x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩))
  | .inr (), .inr () => isFalse id

@[simp, grind =]
theorem suspensionGraph_adj_inl_inl {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    (x y : Fin m ⊕ Fin n) :
    (suspensionGraph m n hm hn).Adj (.inl x) (.inl y) ↔
      (completeBridgeGraph m n hm hn).Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem suspensionGraph_adj_inl_inr {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    (x : Fin m ⊕ Fin n) (u : Unit) :
    (suspensionGraph m n hm hn).Adj (.inl x) (.inr u) ↔
      x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩ := by
  cases u
  rfl

@[simp, grind =]
theorem suspensionGraph_adj_inr_inl {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    (u : Unit) (x : Fin m ⊕ Fin n) :
    (suspensionGraph m n hm hn).Adj (.inr u) (.inl x) ↔
      x ≠ .inl ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ∧ x ≠ .inr ⟨0, hn⟩ := by
  cases u
  rfl

/-- No two `Unit` suspension vertices are adjacent in `suspensionGraph m n hm hn`. -/
@[grind .]
theorem not_suspensionGraph_adj_inr_inr {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n} (u v : Unit) :
    ¬ (suspensionGraph m n hm hn).Adj (.inr u) (.inr v) := by
  cases u
  cases v
  exact id

/-- Over any semiring `R`, the adjacency matrix of `suspensionGraph m n hm hn` is the `2 × 2`
block matrix with top-left block `(completeBridgeGraph m n hm hn).adjMatrix R`, off-diagonal
column/row blocks determined by `suspensionVec m n hm hn R`, and zero bottom-right entry. -/
theorem adjMatrix_suspensionGraph_fromBlocks {m n : ℕ} {hm : 1 ≤ m} {hn : 1 ≤ n}
    (R : Type*) [Semiring R] :
    (suspensionGraph m n hm hn).adjMatrix R =
      Matrix.fromBlocks ((completeBridgeGraph m n hm hn).adjMatrix R)
        (Matrix.replicateCol Unit (suspensionVec m n hm hn R))
        (Matrix.replicateRow Unit (suspensionVec m n hm hn R)) 0 := by
  ext (x | u) (y | v)
  · simp [adjMatrix_apply]
  · rcases x with a | b
    · by_cases ha : a = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ <;> simp [adjMatrix_apply, ha]
    · by_cases hb : b = ⟨0, hn⟩ <;> simp [adjMatrix_apply, hb]
  · rcases y with a | b
    · by_cases ha : a = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ <;> simp [adjMatrix_apply, ha]
    · by_cases hb : b = ⟨0, hn⟩ <;> simp [adjMatrix_apply, hb]
  · simp [adjMatrix_apply]

/-- Whenever `2 ≤ m ∨ 2 ≤ n`, the suspension graph `S(m,n)` is connected. -/
theorem connected_suspensionGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : 2 ≤ m ∨ 2 ≤ n) : (suspensionGraph m n hm hn).Connected := by
  rw [connected_iff_exists_forall_reachable]
  have hex : ∃ x : Fin m ⊕ Fin n, (suspensionGraph m n hm hn).Adj (.inl x) (.inr ()) := by
    rcases hmn with hm2 | hn2
    · refine ⟨.inl ⟨0, hm⟩, ?_⟩
      simp only [suspensionGraph_adj_inl_inr, ne_eq, Sum.inl.injEq, Fin.ext_iff, reduceCtorEq,
        not_false_eq_true, and_true]
      omega
    · refine ⟨.inr ⟨1, hn2⟩, ?_⟩
      simp [Fin.ext_iff]
  obtain ⟨x₀, hx₀⟩ := hex
  have hconn := connected_completeBridgeGraph hm hn
  let emb : completeBridgeGraph m n hm hn →g suspensionGraph m n hm hn :=
    ⟨Sum.inl, fun h ↦ (suspensionGraph_adj_inl_inl _ _).mpr h⟩
  refine ⟨.inl x₀, ?_⟩
  rintro (y | ⟨⟩)
  · exact (hconn x₀ y).map emb
  · exact Adj.reachable hx₀

end SuspensionGraph

/-! ### 4. Vertex Duplication -/

section VertexDuplication

/-- Vertex duplication `G.duplicateVertex v₀` on `Option V`: adjoins a new vertex `none` adjacent
to `some v₀` and to all `some x` with `G.Adj v₀ x`. -/
def duplicateVertex {V : Type*} (G : SimpleGraph V) (v₀ : V) : SimpleGraph (Option V) where
  Adj
    | .some x, .some y => G.Adj x y
    | .none, .some x => x = v₀ ∨ G.Adj v₀ x
    | .some x, .none => x = v₀ ∨ G.Adj v₀ x
    | .none, .none => False
  symm.symm
    | .some _, .some _, h => G.adj_symm h
    | .none, .some _, h => h
    | .some _, .none, h => h
  loopless.irrefl
    | .some x, h => G.loopless.irrefl x h

/-- Definitional expansion of `duplicateVertex`. -/
theorem duplicateVertex_def {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (duplicateVertex G v₀).Adj = fun a b ↦ match a, b with
      | .some x, .some y => G.Adj x y
      | .none, .some x => x = v₀ ∨ G.Adj v₀ x
      | .some x, .none => x = v₀ ∨ G.Adj v₀ x
      | .none, .none => False :=
  rfl

/-- Decidability of adjacency in `duplicateVertex`. -/
instance instDecidableRelDuplicateVertexAdj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) :
    DecidableRel (duplicateVertex G v₀).Adj
  | .some x, .some y => ‹DecidableRel G.Adj› x y
  | .none, .some x => inferInstanceAs (Decidable (x = v₀ ∨ G.Adj v₀ x))
  | .some x, .none => inferInstanceAs (Decidable (x = v₀ ∨ G.Adj v₀ x))
  | .none, .none => isFalse id

@[simp, grind =]
theorem duplicateVertex_adj_some_some {V : Type*} (G : SimpleGraph V) (v₀ x y : V) :
    (duplicateVertex G v₀).Adj (.some x) (.some y) ↔ G.Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem duplicateVertex_adj_none_some {V : Type*} (G : SimpleGraph V) (v₀ x : V) :
    (duplicateVertex G v₀).Adj .none (.some x) ↔ x = v₀ ∨ G.Adj v₀ x :=
  Iff.rfl

@[simp, grind =]
theorem duplicateVertex_adj_some_none {V : Type*} (G : SimpleGraph V) (v₀ x : V) :
    (duplicateVertex G v₀).Adj (.some x) .none ↔ x = v₀ ∨ G.Adj v₀ x :=
  Iff.rfl

/-- The duplicated vertex `none` is not adjacent to itself in `duplicateVertex G v₀`. -/
@[grind .]
theorem not_duplicateVertex_adj_none_none {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    ¬ (duplicateVertex G v₀).Adj .none .none :=
  id

/-- Functorial graph isomorphism `duplicateVertex G v₀ ≃g duplicateVertex H (e v₀)` induced by
a graph isomorphism `e : G ≃g H`. -/
def isoDuplicateVertex {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v₀ : V) : duplicateVertex G v₀ ≃g duplicateVertex H (e v₀) where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' {x y} := by
    rcases x with _ | x <;> rcases y with _ | y <;> simp [e.map_adj_iff]

@[simp, grind =]
theorem isoDuplicateVertex_apply_none {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v₀ : V) : isoDuplicateVertex e v₀ .none = .none :=
  rfl

@[simp, grind =]
theorem isoDuplicateVertex_apply_some {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v₀ x : V) : isoDuplicateVertex e v₀ (.some x) = .some (e x) :=
  rfl

/-- Vertex duplication on `Fin n`, placing original vertices at `i.castSucc` and the duplicated
copy of `v₀` at `Fin.last n`. -/
def duplicateVertexFin {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) :
    SimpleGraph (Fin (n + 1)) :=
  (duplicateVertex G v₀).comap finSuccEquivLast

/-- Definitional expansion of `duplicateVertexFin`. -/
theorem duplicateVertexFin_def {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) :
    duplicateVertexFin G v₀ = (duplicateVertex G v₀).comap finSuccEquivLast :=
  rfl

/-- Decidability of adjacency in `duplicateVertexFin`. -/
instance instDecidableRelDuplicateVertexFinAdj {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v₀ : Fin n) :
    DecidableRel (duplicateVertexFin G v₀).Adj :=
  inferInstanceAs (DecidableRel ((duplicateVertex G v₀).comap finSuccEquivLast).Adj)

/-- Canonical graph isomorphism between `duplicateVertexFin G v₀` on `Fin (n + 1)` and
`duplicateVertex G v₀` on `Option (Fin n)`. -/
def duplicateVertexFinIso {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) :
    duplicateVertexFin G v₀ ≃g duplicateVertex G v₀ where
  toEquiv := finSuccEquivLast
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem duplicateVertexFinIso_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n)
    (x : Fin (n + 1)) :
    duplicateVertexFinIso G v₀ x = finSuccEquivLast x :=
  rfl

@[simp, grind =]
theorem duplicateVertexFinIso_symm_apply {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n)
    (y : Option (Fin n)) :
    (duplicateVertexFinIso G v₀).symm y = finSuccEquivLast.symm y :=
  rfl

@[simp, grind =]
theorem duplicateVertexFin_adj_castSucc_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (v₀ i j : Fin n) :
    (duplicateVertexFin G v₀).Adj i.castSucc j.castSucc ↔ G.Adj i j := by
  simp [duplicateVertexFin_def]

@[simp, grind =]
theorem duplicateVertexFin_adj_last_castSucc {n : ℕ} (G : SimpleGraph (Fin n))
    (v₀ i : Fin n) :
    (duplicateVertexFin G v₀).Adj (Fin.last n) i.castSucc ↔ i = v₀ ∨ G.Adj v₀ i := by
  simp [duplicateVertexFin_def]

@[simp, grind =]
theorem duplicateVertexFin_adj_castSucc_last {n : ℕ} (G : SimpleGraph (Fin n))
    (v₀ i : Fin n) :
    (duplicateVertexFin G v₀).Adj i.castSucc (Fin.last n) ↔ i = v₀ ∨ G.Adj v₀ i := by
  simp [duplicateVertexFin_def]

/-- The duplicated vertex `Fin.last n` is not adjacent to itself in `duplicateVertexFin G v₀`. -/
@[grind .]
theorem not_duplicateVertexFin_adj_last_last {n : ℕ} (G : SimpleGraph (Fin n)) (v₀ : Fin n) :
    ¬ (duplicateVertexFin G v₀).Adj (Fin.last n) (Fin.last n) := by
  simp [duplicateVertexFin_def]

end VertexDuplication

/-! ### 5. Reseminant Graphs, Same-Vertex Reseminant Graphs, and `C_5` Blowups -/

section ReseminantGraphs

/-- Inductive sequence of vertex duplications starting from `cycleGraph 5`. -/
inductive ReseminantSeq : ℕ → Type
  | base : ReseminantSeq 0
  | dup {k : ℕ} (s : ReseminantSeq k) (v : Fin (k + 5)) : ReseminantSeq (k + 1)

/-- The finite simple graph on `Fin (k + 5)` realized by a sequence `s : ReseminantSeq k`. -/
def ReseminantSeq.graph : ∀ {k : ℕ}, ReseminantSeq k → SimpleGraph (Fin (k + 5))
  | 0, .base => cycleGraph 5
  | _ + 1, .dup s v => duplicateVertexFin s.graph v

/-- Definitional expansion of `ReseminantSeq.graph`. -/
theorem ReseminantSeq.graph_def :
    ∀ {k : ℕ} (s : ReseminantSeq k),
      s.graph = match k, s with
        | 0, .base => cycleGraph 5
        | _ + 1, .dup s' v => duplicateVertexFin s'.graph v
  | _, .base => rfl
  | _, .dup _ _ => rfl

@[simp, grind =]
theorem ReseminantSeq.graph_base : ReseminantSeq.base.graph = cycleGraph 5 :=
  rfl

@[simp, grind =]
theorem ReseminantSeq.graph_dup {k : ℕ} (s : ReseminantSeq k) (v : Fin (k + 5)) :
    (s.dup v).graph = duplicateVertexFin s.graph v :=
  rfl

/-- Decidability of adjacency in `ReseminantSeq.graph`. -/
instance ReseminantSeq.instDecidableRelGraphAdj :
    ∀ {k : ℕ} (s : ReseminantSeq k), DecidableRel s.graph.Adj
  | 0, .base => inferInstanceAs (DecidableRel (cycleGraph 5).Adj)
  | _ + 1, .dup s v =>
      @instDecidableRelDuplicateVertexFinAdj _ s.graph s.instDecidableRelGraphAdj v

/-- Vertex-duplication sequence of length `k` obtained by repeatedly duplicating the same initial
vertex `v₀ : Fin 5` of `cycleGraph 5`. -/
def sameVertexSeq (v₀ : Fin 5) : (k : ℕ) → ReseminantSeq k
  | 0 => .base
  | k + 1 => .dup (sameVertexSeq v₀ k) ⟨v₀.1, by omega⟩

/-- Definitional expansion of `sameVertexSeq`. -/
theorem sameVertexSeq_def (v₀ : Fin 5) (k : ℕ) :
    sameVertexSeq v₀ k = match k with
      | 0 => .base
      | k' + 1 => .dup (sameVertexSeq v₀ k') ⟨v₀.1, by omega⟩ := by
  cases k <;> rfl

@[simp, grind =]
theorem sameVertexSeq_zero (v₀ : Fin 5) : sameVertexSeq v₀ 0 = .base :=
  rfl

@[simp, grind =]
theorem sameVertexSeq_succ (v₀ : Fin 5) (k : ℕ) :
    sameVertexSeq v₀ (k + 1) = .dup (sameVertexSeq v₀ k) ⟨v₀.1, by omega⟩ :=
  rfl

/-- A simple graph `G` is *reseminant* (`\mathcal{R}`) if it is isomorphic to the realization of
some vertex-duplication sequence starting from `cycleGraph 5`. -/
def IsReseminant {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (s : ReseminantSeq k), Nonempty (G ≃g s.graph)

/-- Definitional expansion of `IsReseminant`. -/
theorem isReseminant_def {V : Type*} (G : SimpleGraph V) :
    IsReseminant G = (∃ (k : ℕ) (s : ReseminantSeq k), Nonempty (G ≃g s.graph)) :=
  rfl

/-- Equivalence unfolding `IsReseminant`. -/
@[grind =]
theorem isReseminant_iff {V : Type*} {G : SimpleGraph V} :
    IsReseminant G ↔ ∃ (k : ℕ) (s : ReseminantSeq k), Nonempty (G ≃g s.graph) :=
  Iff.rfl

/-- The `5`-cycle `cycleGraph 5` is reseminant. -/
theorem isReseminant_cycleGraph_five : IsReseminant (cycleGraph 5) :=
  ⟨0, .base, ⟨Iso.refl⟩⟩

/-- Vertex duplication preserves the property of being reseminant. -/
theorem IsReseminant.duplicateVertex {V : Type*} {G : SimpleGraph V} (hG : IsReseminant G)
    (v₀ : V) : IsReseminant (duplicateVertex G v₀) := by
  obtain ⟨k, s, ⟨e⟩⟩ := hG
  exact ⟨k + 1, s.dup (e v₀),
    ⟨(isoDuplicateVertex e v₀).trans (duplicateVertexFinIso s.graph (e v₀)).symm⟩⟩

/-- Being reseminant is invariant under graph isomorphism. -/
theorem iso_isReseminant_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsReseminant G ↔ IsReseminant H :=
  ⟨fun ⟨k, s, ⟨φ⟩⟩ ↦ ⟨k, s, ⟨e.symm.trans φ⟩⟩, fun ⟨k, s, ⟨ψ⟩⟩ ↦ ⟨k, s, ⟨e.trans ψ⟩⟩⟩

/-- A simple graph `G` belongs to `\tilde{\mathcal{R}}` if it is isomorphic to a graph obtained
from `cycleGraph 5` by repeatedly duplicating the same vertex `v₀ : Fin 5`. -/
def IsSameVertexReseminant {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (v₀ : Fin 5), Nonempty (G ≃g (sameVertexSeq v₀ k).graph)

/-- Definitional expansion of `IsSameVertexReseminant`. -/
theorem isSameVertexReseminant_def {V : Type*} (G : SimpleGraph V) :
    IsSameVertexReseminant G =
      (∃ (k : ℕ) (v₀ : Fin 5), Nonempty (G ≃g (sameVertexSeq v₀ k).graph)) :=
  rfl

/-- Equivalence unfolding `IsSameVertexReseminant`. -/
@[grind =]
theorem isSameVertexReseminant_iff {V : Type*} {G : SimpleGraph V} :
    IsSameVertexReseminant G ↔
      ∃ (k : ℕ) (v₀ : Fin 5), Nonempty (G ≃g (sameVertexSeq v₀ k).graph) :=
  Iff.rfl

/-- Every graph in `\tilde{\mathcal{R}}` is reseminant. -/
theorem IsSameVertexReseminant.isReseminant {V : Type*} {G : SimpleGraph V}
    (hG : IsSameVertexReseminant G) : IsReseminant G := by
  obtain ⟨k, v₀, h⟩ := hG
  exact ⟨k, sameVertexSeq v₀ k, h⟩

/-- Membership in `\tilde{\mathcal{R}}` is invariant under graph isomorphism. -/
theorem iso_isSameVertexReseminant_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsSameVertexReseminant G ↔ IsSameVertexReseminant H :=
  ⟨fun ⟨k, v₀, ⟨φ⟩⟩ ↦ ⟨k, v₀, ⟨e.symm.trans φ⟩⟩, fun ⟨k, v₀, ⟨ψ⟩⟩ ↦ ⟨k, v₀, ⟨e.trans ψ⟩⟩⟩

/-- Canonical `(n + 5)`-vertex graph `\tilde{R}_n` obtained by duplicating vertex `0` of
`cycleGraph 5` `n` times. -/
def tildeRGraph (n : ℕ) : SimpleGraph (Fin (n + 5)) :=
  (sameVertexSeq 0 n).graph

/-- Definitional expansion of `tildeRGraph`. -/
theorem tildeRGraph_def (n : ℕ) : tildeRGraph n = (sameVertexSeq 0 n).graph :=
  rfl

/-- Decidability of adjacency in `tildeRGraph`. -/
instance instDecidableRelTildeRGraphAdj (n : ℕ) : DecidableRel (tildeRGraph n).Adj :=
  inferInstanceAs (DecidableRel (sameVertexSeq 0 n).graph.Adj)

/-- At `n = 0`, `tildeRGraph 0` coincides with `cycleGraph 5`. -/
theorem tildeRGraph_zero : tildeRGraph 0 = cycleGraph 5 :=
  rfl

/-- Successor step of `tildeRGraph`: `tildeRGraph (n + 1)` duplicates vertex `⟨0, _⟩` of
`tildeRGraph n`. -/
theorem tildeRGraph_succ (n : ℕ) :
    tildeRGraph (n + 1) = duplicateVertexFin (tildeRGraph n) ⟨0, by omega⟩ :=
  rfl

/-- Every `tildeRGraph n` belongs to `\tilde{\mathcal{R}}`. -/
theorem isSameVertexReseminant_tildeRGraph (n : ℕ) : IsSameVertexReseminant (tildeRGraph n) :=
  ⟨n, 0, ⟨Iso.refl⟩⟩

/-- Every `tildeRGraph n` is reseminant. -/
theorem isReseminant_tildeRGraph (n : ℕ) : IsReseminant (tildeRGraph n) :=
  (isSameVertexReseminant_tildeRGraph n).isReseminant

/-- Clique blowup `c5Blowup b` of `cycleGraph 5` with fiber sizes `b : Fin 5 → ℕ`: distinct
vertices `u ≠ v` are adjacent iff they share a fiber or their fibers are adjacent in `cycleGraph 5`.
-/
def c5Blowup (b : Fin 5 → ℕ) : SimpleGraph (Σ i : Fin 5, Fin (b i)) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp Eq.symm (cycleGraph 5).adj_symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `c5Blowup`. -/
theorem c5Blowup_def (b : Fin 5 → ℕ) :
    (c5Blowup b).Adj = fun u v ↦ u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1) :=
  rfl

/-- Decidability of adjacency in `c5Blowup`. -/
instance instDecidableRelC5BlowupAdj (b : Fin 5 → ℕ) : DecidableRel (c5Blowup b).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1)))

@[simp, grind =]
theorem c5Blowup_adj (b : Fin 5 → ℕ) {u v : Σ i : Fin 5, Fin (b i)} :
    (c5Blowup b).Adj u v ↔ u ≠ v ∧ (u.1 = v.1 ∨ (cycleGraph 5).Adj u.1 v.1) :=
  Iff.rfl

/-- Vertex degree in `c5Blowup b`: a vertex `u` in fiber `u.1` is adjacent to the remaining
`b u.1 - 1` vertices of its own fiber and all vertices in fibers `u.1 - 1` and `u.1 + 1`. -/
theorem degree_c5Blowup (b : Fin 5 → ℕ) (u : Σ i : Fin 5, Fin (b i)) :
    (c5Blowup b).degree u = b u.1 - 1 + b (u.1 - 1) + b (u.1 + 1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sigma]
  have hfiber (i : Fin 5) :
      (∑ j : Fin (b i), if (c5Blowup b).Adj u ⟨i, j⟩ then 1 else 0) =
        (if u.1 = i then b i - 1 else 0) +
          (if (cycleGraph 5).Adj u.1 i then b i else 0) := by
    by_cases hui : u.1 = i
    · rcases u with ⟨i₀, j₀⟩
      dsimp only at hui
      subst hui
      have hite :
          (∑ j : Fin (b i₀), if (c5Blowup b).Adj ⟨i₀, j₀⟩ ⟨i₀, j⟩ then 1 else 0) =
            ∑ j : Fin (b i₀), if j ≠ j₀ then 1 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [Sigma.ext_iff, eq_comm]
      rw [hite, ← Finset.card_filter, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp
    · by_cases hadj : (cycleGraph 5).Adj u.1 i
      · have hite :
            (∑ j : Fin (b i), if (c5Blowup b).Adj u ⟨i, j⟩ then 1 else 0) =
              ∑ _j : Fin (b i), 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hne : u ≠ ⟨i, j⟩ := fun h ↦ hui (congrArg Sigma.fst h)
          simp [hne, hadj]
        rw [hite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        simp [hui, hadj]
      · have hite :
            (∑ j : Fin (b i), if (c5Blowup b).Adj u ⟨i, j⟩ then 1 else 0) =
              ∑ _j : Fin (b i), 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [hui, hadj]
        rw [hite, Finset.sum_const_zero]
        simp [hui, hadj]
  simp only [hfiber, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hnbr : (∑ i : Fin 5, if (cycleGraph 5).Adj u.1 i then b i else 0) =
      b (u.1 - 1) + b (u.1 + 1) := by
    rw [← Finset.sum_filter, ← neighborFinset_eq_filter, cycleGraph_neighborFinset,
      Finset.sum_pair]
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc u.1, left_eq_add]
    exact ne_of_beq_false rfl
  rw [hnbr, add_assoc]

/-- The total number of vertices in `c5Blowup b` equals `∑ i : Fin 5, b i`. -/
theorem card_c5Blowup (b : Fin 5 → ℕ) :
    Fintype.card (Σ i : Fin 5, Fin (b i)) = ∑ i : Fin 5, b i := by
  simp

/-- The trivial blowup `c5Blowup (fun _ ↦ 1)` is canonically isomorphic to `cycleGraph 5`. -/
def c5BlowupOnesIsoCycleGraphFive :
    c5Blowup (fun _ ↦ 1) ≃g cycleGraph 5 where
  toEquiv :=
    { toFun := Sigma.fst
      invFun i := ⟨i, 0⟩
      left_inv := fun ⟨_, j⟩ ↦ Sigma.ext rfl (heq_of_eq (Fin.eq_zero j).symm)
      right_inv _ := rfl }
  map_rel_iff' {u v} := by
    rcases u with ⟨i, j⟩
    rcases v with ⟨i', j'⟩
    have hj : j = 0 := Fin.eq_zero j
    have hj' : j' = 0 := Fin.eq_zero j'
    subst hj hj'
    simp only [Equiv.coe_fn_mk, c5Blowup_adj, ne_eq, Sigma.mk.injEq, heq_eq_eq, and_true]
    refine ⟨fun hadj ↦ ⟨(cycleGraph 5).ne_of_adj hadj, Or.inr hadj⟩, ?_⟩
    rintro ⟨hne, heq | hadj⟩
    · exact absurd heq hne
    · exact hadj

end ReseminantGraphs

/-! ### 6. Concrete Figure 1 Witnesses -/

section Figure1Witnesses

/-- Concrete witness that `B_{4,3}` is connected. -/
theorem completeBridgeGraph_four_three_connected :
    (completeBridgeGraph 4 3 (by decide) (by decide)).Connected :=
  connected_completeBridgeGraph (by decide) (by decide)

/-- Concrete witness that `S(4,3)` is connected. -/
theorem suspensionGraph_four_three_connected :
    (suspensionGraph 4 3 (by decide) (by decide)).Connected :=
  connected_suspensionGraph (by decide) (by decide) (by decide)

/-- Concrete witness that `\tilde{R}_1` has `8` edges on `6` vertices. -/
theorem tildeRGraph_one_edgeFinset_card : (tildeRGraph 1).edgeFinset.card = 8 := by
  decide

/-- Concrete witness that the pair `(4, 3)` satisfies `IsMinimallyConnectedBridgePair`. -/
theorem isMinimallyConnectedBridgePair_four_three :
    IsMinimallyConnectedBridgePair 4 3 := by
  simp [isMinimallyConnectedBridgePair_iff]

end Figure1Witnesses

end Papers.arxiv_2011_08938
