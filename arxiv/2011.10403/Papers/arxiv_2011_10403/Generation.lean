module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "Minimal Prime Graphs of Finite Solvable Groups",
   arXiv:2011.10403v1, https://arxiv.org/abs/2011.10403v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10403.MinimalPrimeGraphs
public import Papers.arxiv_2011_10403.Reseminant

import Mathlib.Tactic.FinCases

/-!
# Single-Vertex Generation Between Prime Graph Classes (Section 3)

This module formalizes Section 3 (*Generating Prime Graphs*) of Florez, Higgins, Huang, Keller,
and Shen, *Minimal Prime Graphs of Solvable Groups* (`arXiv:2011.10403`):

1. **Lemma 3.1 (`exists_generates_isMPG_of_isMPG`)**: every minimal prime graph (MPG,
   $\mathcal{G}$) generates another MPG via true-twin vertex duplication.
2. **Lemma 3.2 (`exists_generates_isMCPGBridge_of_isMCPGBridge`)**: every MCPG complete bridge
   graph ($\mathcal{C}$) generates another graph in $\mathcal{C}$ by adjoining a vertex to one of
   the complete subgraphs.
3. **Corollary 3.3 (`exists_generates_isMCPG_of_isMCPG`)**: every minimally connected prime graph
   (MCPG, $\hat{\mathcal{G}}$) generates another MCPG.
4. **Lemma 3.4 (`bridgeToMPG`, `isMPG_bridgeToMPG`,
   `exists_generates_isMPG_of_completeBridgeGraph`, `bridgeToMPG_two_two_iso_cycleGraph_five`)**:
   every $B_{m,n} \in \mathcal{C}$ with $m \ge n \ge 2$ generates an MPG by connecting a new vertex
   to all non-bridge vertices; on $B_{2,2}$ this produces $C_5$.
5. **Lemma 3.5 (`not_generates_isMCPGBridge_of_isMPG`)**: no MPG can generate a graph in
   $\mathcal{C}$, since complements of graphs in $\mathcal{C}$ are `2`-colorable whereas
   complements of MPGs are not.
6. **Theorem 3.6 (`generation_classification`, `exists_isMCPGBridge_generates_isMPG`,
   `exists_generates_isMPG_iff_four_le_card_of_isMCPGBridge`)**: full generation classification
   among $\mathcal{G}$ and $\mathcal{C}$, together with the sharp threshold $|V| \ge 4$ for
   $\mathcal{C} \to \mathcal{G}$ and counterexample witnesses for $B_{1,1}$ and $B_{2,1}$.

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`), Section 3 (L389–520):
  - Lemma 3.1 (`\label{MPG to MPG construction}`, L398–404): `exists_generates_isMPG_of_isMPG`.
  - Lemma 3.2 (`\label{non-MPG MCPG to non-MPG MCPG construction}`, L406–412):
    `exists_generates_isMCPGBridge_of_isMCPGBridge`.
  - Corollary 3.3 (`\label{MCPG to MCPG construction}`, L437–446):
    `exists_generates_isMCPG_of_isMCPG`.
  - Lemma 3.4 (`\label{non-MPG MCPG to MPG construction}`, L450–465): `bridgeToMPG`,
    `isMPG_bridgeToMPG`, `exists_generates_isMPG_of_completeBridgeGraph`.
  - Remark (L486): `bridgeToMPG_two_two_iso_cycleGraph_five`.
  - Lemma 3.5 (`\label{No construction from MPG to non-MPG MCPG}`, L488–501):
    `not_generates_isMCPGBridge_of_isMPG`.
  - Theorem 3.6 (`\label{Collecting Construction Lemmas}`, L505–513): `generation_classification`,
    `exists_isMCPGBridge_generates_isMPG`.

## Formalization notes

- In the proof of Lemma 3.2 (L411), the exception clause for $(m, n) = (2, 1)$ swaps $m$ and $n$:
  increasing the clique of size $m = 2$ yields $B_{3,1} \notin \mathcal{C}$, whereas increasing the
  clique of size $n = 1$ yields $B_{2,2} \in \mathcal{C}$.
- In the closing remark after Theorem 3.6 (L519), the claim that every MCPG generates a graph in
  $\mathcal{G}$ requires $|V(\Gamma)| \ge 4$: since every MPG has at least `5` vertices, neither
  $B_{1,1}$ nor $B_{2,1}$ can generate an MPG
  (`not_exists_generates_isMPG_completeBridgeGraph_one_one`,
  `not_exists_generates_isMPG_completeBridgeGraph_two_one`).
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

universe u

/-! ### 1. Internal transport helpers for vertex extensions -/

section Helpers

private def isoExtendVertex {V W : Type*} {G : SimpleGraph V} {K : SimpleGraph W}
    (e : G ≃g K) (S : Set W) :
    extendVertex G (e ⁻¹' S) ≃g extendVertex K S where
  toEquiv := Equiv.optionCongr e.toEquiv
  map_rel_iff' := fun {a b} ↦ by
    cases a <;> cases b <;> simp [e.map_rel_iff]

private def extendLeftBridgeIso {m n : ℕ} (hm : 1 ≤ m) :
    extendVertex (completeBridgeGraph m n) {x | x.isLeft} ≃g
      completeBridgeGraph (m + 1) n where
  toEquiv :=
    { toFun := fun o ↦
        match o with
        | none => .inl (Fin.last m)
        | some (.inl i) => .inl i.castSucc
        | some (.inr j) => .inr j
      invFun := fun x ↦
        match x with
        | .inl i => Fin.lastCases none (fun k ↦ some (.inl k)) i
        | .inr j => some (.inr j)
      left_inv := fun o ↦ by
        rcases o with _ | (i | j)
        · simp
        · simp
        · rfl
      right_inv := fun x ↦ by
        rcases x with i | j
        · refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp
        · rfl }
  map_rel_iff' := fun {a b} ↦ by
    rcases a with _ | (i | i) <;> rcases b with _ | (j | j)
    · simp
    · simp only [Equiv.coe_fn_mk, completeBridgeGraph_adj_inl_inl, extendVertex_adj_none_some,
        Set.mem_ofPred_eq, Sum.isLeft_inl, iff_true]
      exact (Fin.castSucc_ne_last j).symm
    · simp only [Equiv.coe_fn_mk, completeBridgeGraph_adj_inl_inr, Fin.val_last,
        extendVertex_adj_none_some, Set.mem_ofPred_eq, Sum.isLeft_inr, Bool.false_eq_true,
        iff_false, not_and]
      intro h; omega
    · simp only [Equiv.coe_fn_mk, completeBridgeGraph_adj_inl_inl, extendVertex_adj_some_none,
        Set.mem_ofPred_eq, Sum.isLeft_inl, iff_true]
      exact Fin.castSucc_ne_last i
    · simp [Fin.castSucc_inj]
    · simp
    · simp only [Equiv.coe_fn_mk, completeBridgeGraph_adj_inr_inl, Fin.val_last,
        extendVertex_adj_some_none, Set.mem_ofPred_eq, Sum.isLeft_inr, Bool.false_eq_true,
        iff_false, not_and]
      intro h; omega
    · simp
    · simp

private def extendRightBridgeIso {m n : ℕ} (hn : 1 ≤ n) :
    extendVertex (completeBridgeGraph m n)
        ((completeBridgeGraphSwap m n) ⁻¹' {x | x.isLeft}) ≃g
      completeBridgeGraph m (n + 1) :=
  ((isoExtendVertex (completeBridgeGraphSwap m n) {x | x.isLeft}).trans
    (extendLeftBridgeIso hn)).trans (completeBridgeGraphSwap (n + 1) m)

end Helpers

/-! ### 2. Lemmas 3.1, 3.2, and Corollary 3.3: Closure Under Generation -/

section SelfGeneration

/-- Every minimal prime graph generates another minimal prime graph (via true-twin vertex
duplication). -/
theorem exists_generates_isMPG_of_isMPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) :
    ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMPG H := by
  have hpos : 0 < Fintype.card V := lt_of_lt_of_le (by omega) hG.two_le_card
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨duplicateVertex G v, generates_duplicateVertex G v, isMPG_duplicateVertex hG v⟩

/-- Every MCPG complete bridge graph in $\mathcal{C}$ generates another graph in $\mathcal{C}$. -/
theorem exists_generates_isMCPGBridge_of_isMCPGBridge {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMCPGBridge G) :
    ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMCPGBridge H := by
  obtain ⟨m, n, hmn, ⟨e⟩⟩ := (isMCPGBridge_iff G).mp hG
  rcases hmn with ⟨hn, hnm⟩ | ⟨rfl, rfl | rfl⟩
  · let S : Set (Fin m ⊕ Fin n) := {x | x.isLeft}
    refine ⟨extendVertex G (e ⁻¹' S), generates_extendVertex G _, (isMCPGBridge_iff _).mpr ?_⟩
    exact ⟨m + 1, n, Or.inl ⟨hn, by omega⟩,
      ⟨(isoExtendVertex e S).trans (extendLeftBridgeIso (by omega))⟩⟩
  · let S : Set (Fin 1 ⊕ Fin 1) := {x | x.isLeft}
    refine ⟨extendVertex G (e ⁻¹' S), generates_extendVertex G _, (isMCPGBridge_iff _).mpr ?_⟩
    exact ⟨2, 1, Or.inr ⟨rfl, Or.inr rfl⟩,
      ⟨(isoExtendVertex e S).trans (extendLeftBridgeIso le_rfl)⟩⟩
  · let S : Set (Fin 2 ⊕ Fin 1) := (completeBridgeGraphSwap 2 1) ⁻¹' {x | x.isLeft}
    refine ⟨extendVertex G (e ⁻¹' S), generates_extendVertex G _, (isMCPGBridge_iff _).mpr ?_⟩
    exact ⟨2, 2, Or.inl ⟨by omega, le_rfl⟩,
      ⟨(isoExtendVertex e S).trans (extendRightBridgeIso le_rfl)⟩⟩

/-- Every minimally connected prime graph generates another minimally connected prime graph. -/
theorem exists_generates_isMCPG_of_isMCPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMCPG G) :
    ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMCPG H := by
  classical
  by_cases hMPG : IsMPG G
  · obtain ⟨H, hgen, hH⟩ := exists_generates_isMPG_of_isMPG hMPG
    exact ⟨H, hgen, hH.isMCPG⟩
  · have hbr : IsMCPGBridge G := isMCPGBridge_of_isMCPG_not_isMPG hG hMPG
    obtain ⟨H, hgen, hH⟩ := exists_generates_isMCPGBridge_of_isMCPGBridge hbr
    exact ⟨H, hgen, isMCPG_of_isMCPGBridge hH⟩

end SelfGeneration

/-! ### 3. Lemma 3.4: Generating Minimal Prime Graphs from Complete Bridge Graphs -/

section BridgeToMPG

/-- The single-vertex extension of $B_{m,n}$ adjoining `none` adjacent to every non-bridge
vertex. -/
def bridgeToMPG (m n : ℕ) : SimpleGraph (Option (Fin m ⊕ Fin n)) :=
  extendVertex (completeBridgeGraph m n)
    {x | match x with | .inl i => i.val ≠ 0 | .inr j => j.val ≠ 0}

/-- Definitional expansion of `bridgeToMPG`. -/
theorem bridgeToMPG_def (m n : ℕ) :
    bridgeToMPG m n =
      extendVertex (completeBridgeGraph m n)
        {x | match x with | .inl i => i.val ≠ 0 | .inr j => j.val ≠ 0} := by
  rfl

/-- Adjacency between two old vertices in `bridgeToMPG m n`. -/
@[simp]
theorem bridgeToMPG_adj_some_some (m n : ℕ) (x y : Fin m ⊕ Fin n) :
    (bridgeToMPG m n).Adj (some x) (some y) ↔ (completeBridgeGraph m n).Adj x y := by
  rw [bridgeToMPG_def, extendVertex_adj_some_some]

/-- Adjacency between `none` and `some (.inl i)` in `bridgeToMPG m n`. -/
@[simp]
theorem bridgeToMPG_adj_none_some_inl (m n : ℕ) (i : Fin m) :
    (bridgeToMPG m n).Adj none (some (.inl i)) ↔ i.val ≠ 0 := by
  rw [bridgeToMPG_def, extendVertex_adj_none_some]
  rfl

/-- Adjacency between `none` and `some (.inr j)` in `bridgeToMPG m n`. -/
@[simp]
theorem bridgeToMPG_adj_none_some_inr (m n : ℕ) (j : Fin n) :
    (bridgeToMPG m n).Adj none (some (.inr j)) ↔ j.val ≠ 0 := by
  rw [bridgeToMPG_def, extendVertex_adj_none_some]
  rfl

/-- Adjacency between `some (.inl i)` and `none` in `bridgeToMPG m n`. -/
@[simp]
theorem bridgeToMPG_adj_some_inl_none (m n : ℕ) (i : Fin m) :
    (bridgeToMPG m n).Adj (some (.inl i)) none ↔ i.val ≠ 0 := by
  rw [bridgeToMPG_def, extendVertex_adj_some_none]
  rfl

/-- Adjacency between `some (.inr j)` and `none` in `bridgeToMPG m n`. -/
@[simp]
theorem bridgeToMPG_adj_some_inr_none (m n : ℕ) (j : Fin n) :
    (bridgeToMPG m n).Adj (some (.inr j)) none ↔ j.val ≠ 0 := by
  rw [bridgeToMPG_def, extendVertex_adj_some_none]
  rfl

/-- The new vertex `none` is not adjacent to itself in `bridgeToMPG m n`. -/
theorem bridgeToMPG_adj_none_none (m n : ℕ) : ¬ (bridgeToMPG m n).Adj none none :=
  extendVertex_adj_none_none _ _

/-- `bridgeToMPG m n` is generated from `completeBridgeGraph m n`. -/
theorem generates_bridgeToMPG (m n : ℕ) :
    Generates (completeBridgeGraph m n) (bridgeToMPG m n) :=
  generates_extendVertex _ _

private lemma bridgeToMPG_compl_adj_some_inl_inl (m n : ℕ) (i j : Fin m) :
    ¬ (bridgeToMPG m n)ᶜ.Adj (some (.inl i)) (some (.inl j)) := by
  rw [compl_adj]
  rintro ⟨hne, hna⟩
  exact hna ((bridgeToMPG_adj_some_some m n _ _).mpr
    ((completeBridgeGraph_adj_inl_inl m n i j).mpr fun h ↦ hne (by rw [h])))

private lemma bridgeToMPG_compl_adj_some_inr_inr (m n : ℕ) (i j : Fin n) :
    ¬ (bridgeToMPG m n)ᶜ.Adj (some (.inr i)) (some (.inr j)) := by
  rw [compl_adj]
  rintro ⟨hne, hna⟩
  exact hna ((bridgeToMPG_adj_some_some m n _ _).mpr
    ((completeBridgeGraph_adj_inr_inr m n i j).mpr fun h ↦ hne (by rw [h])))

private lemma bridgeToMPG_compl_adj_none_inl_iff (m n : ℕ) (i : Fin m) :
    (bridgeToMPG m n)ᶜ.Adj none (some (.inl i)) ↔ i.val = 0 := by
  simp [compl_adj]

private lemma bridgeToMPG_compl_adj_none_inr_iff (m n : ℕ) (j : Fin n) :
    (bridgeToMPG m n)ᶜ.Adj none (some (.inr j)) ↔ j.val = 0 := by
  simp [compl_adj]

private lemma bridgeToMPG_compl_adj_some_inl_inr_iff (m n : ℕ) (i : Fin m) (j : Fin n) :
    (bridgeToMPG m n)ᶜ.Adj (some (.inl i)) (some (.inr j)) ↔ ¬ (i.val = 0 ∧ j.val = 0) := by
  simp [compl_adj]

/-- For `m ≥ n ≥ 2`, `bridgeToMPG m n` is a minimal prime graph. -/
theorem isMPG_bridgeToMPG {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    IsMPG (bridgeToMPG m n) := by
  have hm : 2 ≤ m := le_trans hn hnm
  let H := bridgeToMPG m n
  have hreach : ∀ x : Option (Fin m ⊕ Fin n), H.Reachable x none := by
    rintro (_ | (i | j))
    · exact Reachable.refl none
    · by_cases hi : i.val = 0
      · have h1 : H.Adj (some (.inl i)) (some (.inl ⟨1, hm⟩)) := by
          simp [H, Fin.ext_iff, hi]
        have h2 : H.Adj (some (.inl ⟨1, hm⟩)) none := by simp [H]
        exact h1.reachable.trans h2.reachable
      · exact ((bridgeToMPG_adj_some_inl_none m n i).mpr hi).reachable
    · by_cases hj : j.val = 0
      · have h1 : H.Adj (some (.inr j)) (some (.inr ⟨1, hn⟩)) := by
          simp [H, Fin.ext_iff, hj]
        have h2 : H.Adj (some (.inr ⟨1, hn⟩)) none := by simp [H]
        exact h1.reachable.trans h2.reachable
      · exact ((bridgeToMPG_adj_some_inr_none m n j).mpr hj).reachable
  have hconn : H.Connected :=
    { preconnected := fun x y ↦ (hreach x).trans (hreach y).symm, nonempty := ⟨none⟩ }
  have hno_none : ∀ a b : Option (Fin m ⊕ Fin n),
      Hᶜ.Adj none a → Hᶜ.Adj none b → ¬ Hᶜ.Adj a b := by
    rintro (_ | (i | i)) (_ | (j | j)) ha hb hab
    · exact Hᶜ.ne_of_adj ha rfl
    · exact Hᶜ.ne_of_adj ha rfl
    · exact Hᶜ.ne_of_adj ha rfl
    · exact Hᶜ.ne_of_adj hb rfl
    · exact bridgeToMPG_compl_adj_some_inl_inl m n i j hab
    · have hi := (bridgeToMPG_compl_adj_none_inl_iff m n i).mp ha
      have hj := (bridgeToMPG_compl_adj_none_inr_iff m n j).mp hb
      exact (bridgeToMPG_compl_adj_some_inl_inr_iff m n i j).mp hab ⟨hi, hj⟩
    · exact Hᶜ.ne_of_adj hb rfl
    · have hi := (bridgeToMPG_compl_adj_none_inr_iff m n i).mp ha
      have hj := (bridgeToMPG_compl_adj_none_inl_iff m n j).mp hb
      exact (bridgeToMPG_compl_adj_some_inl_inr_iff m n j i).mp hab.symm ⟨hj, hi⟩
    · exact bridgeToMPG_compl_adj_some_inr_inr m n i j hab
  have hcf : Hᶜ.CliqueFree 3 := by
    rw [cliqueFree_three_iff_no_triangle]
    intro u v w h1 h2 h3
    cases u with
    | none => exact hno_none v w h1 h3 h2
    | some x =>
      cases v with
      | none => exact hno_none (some x) w h1.symm h2 h3
      | some y =>
        cases w with
        | none => exact hno_none (some x) (some y) h3.symm h2.symm h1
        | some z =>
          rcases x with i | i <;> rcases y with j | j <;> rcases z with k | k
          · exact bridgeToMPG_compl_adj_some_inl_inl m n i j h1
          · exact bridgeToMPG_compl_adj_some_inl_inl m n i j h1
          · exact bridgeToMPG_compl_adj_some_inl_inl m n i k h3
          · exact bridgeToMPG_compl_adj_some_inr_inr m n j k h2
          · exact bridgeToMPG_compl_adj_some_inl_inl m n j k h2
          · exact bridgeToMPG_compl_adj_some_inr_inr m n i k h3
          · exact bridgeToMPG_compl_adj_some_inr_inr m n i j h1
          · exact bridgeToMPG_compl_adj_some_inr_inr m n i j h1
  have hcol : Hᶜ.Colorable 3 := by
    let col : Option (Fin m ⊕ Fin n) → Fin 3
      | none => 2
      | some (.inl _) => 0
      | some (.inr _) => 1
    refine ⟨Coloring.mk col fun {x y} hxy ↦ ?_⟩
    rcases x with _ | (i | i) <;> rcases y with _ | (j | j)
    · exact (Hᶜ.ne_of_adj hxy rfl).elim
    · simp [col]
    · simp [col]
    · simp [col]
    · exact (bridgeToMPG_compl_adj_some_inl_inl m n i j hxy).elim
    · simp [col]
    · simp [col]
    · simp [col]
    · exact (bridgeToMPG_compl_adj_some_inr_inr m n i j hxy).elim
  rw [isMPG_iff]
  refine ⟨by simp; omega, hconn, hcf, hcol, fun u v huv ⟨hcf', _⟩ ↦ ?_⟩
  rw [compl_deleteEdges_singleton] at hcf'
  have hno := (cliqueFree_three_sup_edge_iff hcf (H.ne_of_adj huv)).mp hcf'
  rcases u with _ | (i | i) <;> rcases v with _ | (j | j)
  · exact bridgeToMPG_adj_none_none m n huv
  · have hj : j.val ≠ 0 := (bridgeToMPG_adj_none_some_inl m n j).mp huv
    refine hno (some (.inr ⟨0, by omega⟩)) ⟨?_, ?_⟩
    · exact (bridgeToMPG_compl_adj_none_inr_iff m n ⟨0, by omega⟩).mpr rfl
    · exact (bridgeToMPG_compl_adj_some_inl_inr_iff m n j ⟨0, by omega⟩).mpr (by simp [hj])
  · have hj : j.val ≠ 0 := (bridgeToMPG_adj_none_some_inr m n j).mp huv
    refine hno (some (.inl ⟨0, by omega⟩)) ⟨?_, ?_⟩
    · exact (bridgeToMPG_compl_adj_none_inl_iff m n ⟨0, by omega⟩).mpr rfl
    · exact ((bridgeToMPG_compl_adj_some_inl_inr_iff m n ⟨0, by omega⟩ j).mpr (by simp [hj])).symm
  · have hi : i.val ≠ 0 := (bridgeToMPG_adj_some_inl_none m n i).mp huv
    refine hno (some (.inr ⟨0, by omega⟩)) ⟨?_, ?_⟩
    · exact (bridgeToMPG_compl_adj_some_inl_inr_iff m n i ⟨0, by omega⟩).mpr (by simp [hi])
    · exact (bridgeToMPG_compl_adj_none_inr_iff m n ⟨0, by omega⟩).mpr rfl
  · refine hno (some (.inr ⟨1, hn⟩)) ⟨?_, ?_⟩
    · exact (bridgeToMPG_compl_adj_some_inl_inr_iff m n i ⟨1, hn⟩).mpr (by simp)
    · exact (bridgeToMPG_compl_adj_some_inl_inr_iff m n j ⟨1, hn⟩).mpr (by simp)
  · obtain ⟨hi, hj⟩ := (completeBridgeGraph_adj_inl_inr m n i j).mp
      ((bridgeToMPG_adj_some_some m n _ _).mp huv)
    refine hno none ⟨?_, ?_⟩
    · exact ((bridgeToMPG_compl_adj_none_inl_iff m n i).mpr hi).symm
    · exact ((bridgeToMPG_compl_adj_none_inr_iff m n j).mpr hj).symm
  · have hi : i.val ≠ 0 := (bridgeToMPG_adj_some_inr_none m n i).mp huv
    refine hno (some (.inl ⟨0, by omega⟩)) ⟨?_, ?_⟩
    · exact ((bridgeToMPG_compl_adj_some_inl_inr_iff m n ⟨0, by omega⟩ i).mpr (by simp [hi])).symm
    · exact (bridgeToMPG_compl_adj_none_inl_iff m n ⟨0, by omega⟩).mpr rfl
  · obtain ⟨hj, hi⟩ := (completeBridgeGraph_adj_inr_inl m n i j).mp
      ((bridgeToMPG_adj_some_some m n _ _).mp huv)
    refine hno none ⟨?_, ?_⟩
    · exact ((bridgeToMPG_compl_adj_none_inr_iff m n i).mpr hi).symm
    · exact ((bridgeToMPG_compl_adj_none_inl_iff m n j).mpr hj).symm
  · refine hno (some (.inl ⟨1, hm⟩)) ⟨?_, ?_⟩
    · exact ((bridgeToMPG_compl_adj_some_inl_inr_iff m n ⟨1, hm⟩ i).mpr (by simp)).symm
    · exact ((bridgeToMPG_compl_adj_some_inl_inr_iff m n ⟨1, hm⟩ j).mpr (by simp)).symm

/-- Every complete bridge graph isomorphic to $B_{m,n}$ with $m \ge n \ge 2$ generates a minimal
prime graph. -/
theorem exists_generates_isMPG_of_completeBridgeGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) (hiso : Nonempty (G ≃g completeBridgeGraph m n)) :
    ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMPG H := by
  obtain ⟨e⟩ := hiso
  let S : Set (Fin m ⊕ Fin n) :=
    {x | match x with | .inl i => i.val ≠ 0 | .inr j => j.val ≠ 0}
  refine ⟨extendVertex G (e ⁻¹' S), generates_extendVertex G _, ?_⟩
  have hiso' : extendVertex G (e ⁻¹' S) ≃g bridgeToMPG m n := by
    rw [bridgeToMPG_def]
    exact isoExtendVertex e S
  exact (iso_isMPG_iff hiso').mpr (isMPG_bridgeToMPG hn hnm)

/-- Applying `bridgeToMPG` to $B_{2,2}$ produces a graph isomorphic to the `5`-cycle $C_5$. -/
theorem bridgeToMPG_two_two_iso_cycleGraph_five :
    Nonempty (bridgeToMPG 2 2 ≃g cycleGraph 5) := by
  let toFun : Option (Fin 2 ⊕ Fin 2) → Fin 5
    | none => 0
    | some (.inl ⟨1, _⟩) => 1
    | some (.inl ⟨0, _⟩) => 2
    | some (.inr ⟨0, _⟩) => 3
    | some (.inr ⟨1, _⟩) => 4
  let invFun : Fin 5 → Option (Fin 2 ⊕ Fin 2)
    | 0 => none
    | 1 => some (.inl 1)
    | 2 => some (.inl 0)
    | 3 => some (.inr 0)
    | 4 => some (.inr 1)
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (_ | (i | j))
    · rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  have hright : Function.RightInverse invFun toFun := by
    intro k; fin_cases k <;> rfl
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {a b} ↦ ?_⟩⟩
  rcases a with _ | (i | i) <;> rcases b with _ | (j | j)
  · simp [toFun]
  · fin_cases j <;> simp only [Equiv.coe_fn_mk, toFun, bridgeToMPG_adj_none_some_inl,
      cycleGraph_adj] <;> decide
  · fin_cases j <;> simp only [Equiv.coe_fn_mk, toFun, bridgeToMPG_adj_none_some_inr,
      cycleGraph_adj] <;> decide
  · fin_cases i <;> simp only [Equiv.coe_fn_mk, toFun, bridgeToMPG_adj_some_inl_none,
      cycleGraph_adj] <;> decide
  · fin_cases i <;> fin_cases j <;> simp [toFun, cycleGraph_adj]
  · fin_cases i <;> fin_cases j <;> simp [toFun, cycleGraph_adj]
  · fin_cases i <;> simp only [Equiv.coe_fn_mk, toFun, bridgeToMPG_adj_some_inr_none,
      cycleGraph_adj] <;> decide
  · fin_cases i <;> fin_cases j <;> simp [toFun, cycleGraph_adj]
  · fin_cases i <;> fin_cases j <;> simp [toFun, cycleGraph_adj]

end BridgeToMPG

/-! ### 4. Lemma 3.5, Sharpness Threshold, and Theorem 3.6 -/

section ObstructionAndClassification

/-- No minimal prime graph can generate a complete bridge graph in $\mathcal{C}$. -/
theorem not_generates_isMCPGBridge_of_isMPG {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsMPG G) (hH : IsMCPGBridge H) :
    ¬ Generates G H := by
  intro hgen
  obtain ⟨_, ⟨f⟩⟩ := (generates_iff G H).mp hgen
  obtain ⟨m, n, _, ⟨e⟩⟩ := (isMCPGBridge_iff H).mp hH
  have hHcol2 : Hᶜ.Colorable 2 :=
    (iso_colorable_iff (SimpleGraph.Iso.compl e)).mpr (colorable_two_compl_completeBridgeGraph m n)
  obtain ⟨c⟩ := hHcol2
  have hGcol2 : Gᶜ.Colorable 2 := by
    let fCompl : Gᶜ →g Hᶜ :=
      ⟨f, fun {u v} huv ↦ ⟨f.injective.ne huv.1, fun h ↦ huv.2 (f.map_rel_iff.mp h)⟩⟩
    exact ⟨c.comp fCompl⟩
  exact not_colorable_two_compl_of_isMPG hG hGcol2

/-- No graph on fewer than `4` vertices can generate a minimal prime graph (since every MPG has at
least `5` vertices). -/
theorem not_generates_isMPG_of_card_lt_four {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hcard : Fintype.card V < 4) (hH : IsMPG H) :
    ¬ Generates G H := by
  intro hgen
  have hWcard : Fintype.card W = Fintype.card V + 1 := (generates_iff G H).mp hgen |>.1
  have h5 : 5 ≤ Fintype.card W := five_le_card_of_isMPG hH
  omega

/-- The complete bridge graph $B_{1,1} \in \mathcal{C}$ cannot generate any minimal prime
graph. -/
theorem not_exists_generates_isMPG_completeBridgeGraph_one_one :
    IsMCPGBridge (completeBridgeGraph 1 1) ∧
      ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        Generates (completeBridgeGraph 1 1) H → ¬ IsMPG H := by
  refine ⟨(isMCPGBridge_iff _).mpr ⟨1, 1, Or.inr ⟨rfl, Or.inl rfl⟩, ⟨Iso.refl⟩⟩,
    fun H hgen hH ↦ not_generates_isMPG_of_card_lt_four (by simp) hH hgen⟩

/-- The complete bridge graph $B_{2,1} \in \mathcal{C}$ cannot generate any minimal prime
graph. -/
theorem not_exists_generates_isMPG_completeBridgeGraph_two_one :
    IsMCPGBridge (completeBridgeGraph 2 1) ∧
      ∀ {W : Type u} [Fintype W] (H : SimpleGraph W),
        Generates (completeBridgeGraph 2 1) H → ¬ IsMPG H := by
  refine ⟨(isMCPGBridge_iff _).mpr ⟨2, 1, Or.inr ⟨rfl, Or.inr rfl⟩, ⟨Iso.refl⟩⟩,
    fun H hgen hH ↦ not_generates_isMPG_of_card_lt_four (by simp) hH hgen⟩

/-- A complete bridge graph in $\mathcal{C}$ generates an MPG if and only if it has at least `4`
vertices. -/
theorem exists_generates_isMPG_iff_four_le_card_of_isMCPGBridge {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsMCPGBridge G) :
    (∃ H : SimpleGraph (Option V), Generates G H ∧ IsMPG H) ↔ 4 ≤ Fintype.card V := by
  constructor
  · rintro ⟨H, hgen, hH⟩
    by_contra hlt
    exact not_generates_isMPG_of_card_lt_four (by omega) hH hgen
  · intro hcard
    obtain ⟨m, n, hmn, ⟨e⟩⟩ := (isMCPGBridge_iff G).mp hG
    have hcard_eq : Fintype.card V = m + n := by
      simpa using Fintype.card_congr e.toEquiv
    rcases hmn with ⟨hn, hnm⟩ | ⟨rfl, rfl | rfl⟩
    · exact exists_generates_isMPG_of_completeBridgeGraph (by omega) hnm ⟨e⟩
    · omega
    · omega

/-- The complete bridge graph $B_{2,2} \in \mathcal{C}$ generates the minimal prime graph
`bridgeToMPG 2 2 ≃g cycleGraph 5`. -/
theorem exists_isMCPGBridge_generates_isMPG :
    ∃ H : SimpleGraph (Option (Fin 2 ⊕ Fin 2)),
      IsMCPGBridge (completeBridgeGraph 2 2) ∧
      Generates (completeBridgeGraph 2 2) H ∧
      IsMPG H ∧
      Nonempty (H ≃g cycleGraph 5) :=
  ⟨bridgeToMPG 2 2,
    (isMCPGBridge_iff _).mpr ⟨2, 2, Or.inl ⟨by omega, le_rfl⟩, ⟨Iso.refl⟩⟩,
    generates_bridgeToMPG 2 2,
    isMPG_bridgeToMPG le_rfl le_rfl,
    bridgeToMPG_two_two_iso_cycleGraph_five⟩

/-- Complete classification of single-vertex generation relations among $\mathcal{G}$ (`IsMPG`)
and $\mathcal{C}$ (`IsMCPGBridge`), with the sharp order threshold `4 ≤ Fintype.card V` for
$\mathcal{C} \to \mathcal{G}$. -/
theorem generation_classification :
    (∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      IsMPG G → ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMPG H) ∧
    (∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      IsMCPGBridge G → ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMCPGBridge H) ∧
    (∀ {V : Type u} [Fintype V] {G : SimpleGraph V},
      IsMCPGBridge G → 4 ≤ Fintype.card V →
        ∃ H : SimpleGraph (Option V), Generates G H ∧ IsMPG H) ∧
    (∀ {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W},
      IsMPG G → IsMCPGBridge H → ¬ Generates G H) :=
  ⟨fun hG ↦ exists_generates_isMPG_of_isMPG hG,
   fun hG ↦ exists_generates_isMCPGBridge_of_isMCPGBridge hG,
   fun hG hcard ↦ (exists_generates_isMPG_iff_four_le_card_of_isMCPGBridge hG).mpr hcard,
   fun hG hH ↦ not_generates_isMCPGBridge_of_isMPG hG hH⟩

end ObstructionAndClassification

end Papers.arxiv_2011_10403
