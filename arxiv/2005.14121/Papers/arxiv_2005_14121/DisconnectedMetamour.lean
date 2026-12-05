module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Gaar, Daniel Krenn, "A
   characterization of graphs with regular distance-$2$ graphs", arXiv:2005.14121 (v6),
   https://arxiv.org/abs/2005.14121, DOI: https://doi.org/10.1016/j.dam.2022.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_14121.ComponentTrichotomy
public import Papers.arxiv_2005_14121.Defs
public import Papers.arxiv_2005_14121.ExceptionalGraphs

import Mathlib.Combinatorics.SimpleGraph.Sum
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Classification of Connected $2$-Metamour-Regular Graphs with Disconnected Metamour Graph

Complete classification of finite connected $2$-metamour-regular graphs whose metamour graph is
disconnected and whose metamour-respecting cuts all induce disconnected subgraphs, formalized
under standard Lean axioms inside `namespace Papers.arxiv_2005_14121`:

1. **Lower bound on vertex count (`six_le_card_of_disconnected_metamourGraph_two_regular`)**:
   every nonempty finite $2$-metamour-regular graph with disconnected metamour graph has at least
   $6$ vertices, since its metamour graph decomposes into at least two cycles of length $\ge 3$.
2. **Canonical two-cycle split analysis**: pulling back along the two cycle components of
   `metamourGraph G` reduces `G` to a connected graph on `Fin r₁ ⊕ Fin r₂` (`3 ≤ r₁, r₂`) with
   `metamourGraph G₀ = cycleGraph r₁ ⊕g cycleGraph r₂` and disconnected side subgraphs `G₁, G₂`:
   - Side components have size at most $2$; any side edge forces $r = 4$ with antipodal edges
     (`{0, 2}` or `{1, 3}`), yielding normalized side signatures `(2, 2)` or `(2, 1, 1)`.
   - An edgeless side `G₁ = ⊥` with `4 ≤ r₁` forces `G₂ = ⊥`, `r₁ = r₂`, and
     `G ≃g cycleGraph (2 * r₁)`.
   - The remaining signature pairs on `(4, 4)`, `(4, 3)` / `(3, 4)`, and `(3, 3)` classify `G` up
     to isomorphism into `cycleGraph 6`, the $12$ disconnected-metamour exceptional graphs
     `graphH44a..c`, `graphH43a..d`, `graphH33a..e`, and the three small cycle-complement joins
     `cycleComplJoin ![4, 4]`, `cycleComplJoin ![4, 3]`, and `cycleComplJoin ![3, 3]`.
3. **Cut classification, complement-inequality classification, and $K_{3,3}$ counterexample**:
   - `disconnected_metamourGraph_cut_classification` and
     `disconnected_metamourGraph_two_components_classification`: sharp 3-branch classification
     matching all intermediate signature claims.
   - `disconnected_metamourGraph_ne_compl_classification`: exact 2-branch classification (even
     `cycleGraph n` or one of the $12$ disconnected-metamour exceptional graphs) when
     `metamourGraph G ≠ Gᶜ`.
   - `not_literal_pro_2mmr_metamour_graph_not_cn_cycleComplJoin_three_three`: explicit compiling
     counterexample on $K_{3,3} = \overline{C_3} \nabla \overline{C_3}$ (`cycleComplJoin ![3, 3]`).

## Main declarations

- `Papers.arxiv_2005_14121.six_le_card_of_disconnected_metamourGraph_two_regular`
- `Papers.arxiv_2005_14121.disconnected_metamourGraph_cut_classification`
- `Papers.arxiv_2005_14121.disconnected_metamourGraph_two_components_classification`
- `Papers.arxiv_2005_14121.disconnected_metamourGraph_ne_compl_classification`
- `Papers.arxiv_2005_14121.not_literal_pro_2mmr_metamour_graph_not_cn_cycleComplJoin_three_three`

## Source correspondence

Section 9.2 (`pro:2mmr:metamour-graph-not-cn` and Claims A–I: `beh:2mmr:nle6`,
`beh:2mmr:component-with-2-vertices-implies-4-vertices-total`, `beh:2mmr:2-2-and-2-2-components`,
`beh:2mmr:2-2-and-2-1-1-components`, `beh:2mmr:2-1-1-and-2-1-1-components`,
`beh:2mmr:many-components-with-1-vertex-Cn`, `beh:2mmr:2-2-and-1-1-1`,
`beh:2mmr:2-1-1-and-1-1-1`, `beh:2mmr:1-1-1-and-1-1-1`) of Gaar–Krenn (`arXiv:2005.14121v6`).

## Formalization notes

In `pro:2mmr:metamour-graph-not-cn` (`arXiv:2005.14121v6`, Proposition 9.7), the hypothesis assumes
statement (c) (`it:general:exceptional`) of Theorem 3.20 (`thm:kmmr:metamour-graph-not-connected`),
namely that `metamourGraph G` has two connected components whose induced subgraphs in `G` are both
disconnected. Within the proof of Proposition 9.7, Claim C (`beh:2mmr:2-2-and-2-2-components`),
Claim G (`beh:2mmr:2-2-and-1-1-1`), and Claim I (`beh:2mmr:1-1-1-and-1-1-1`) explicitly derive the
three cycle-complement joins $\overline{C_4} \nabla \overline{C_4}$ (`cycleComplJoin ![4, 4]`),
$\overline{C_4} \nabla \overline{C_3}$ (`cycleComplJoin ![4, 3]`), and
$\overline{C_3} \nabla \overline{C_3} = K_{3,3}$ (`cycleComplJoin ![3, 3]`), because
$\overline{C_3}$ and $\overline{C_4}$ are both disconnected; however, those three joins were
omitted when collecting the cases into the displayed conclusion of Proposition 9.7 (in Theorem 3.13
`thm:2mriff` they belong to the join branch `metamourGraph G = Gᶜ`). Both the sharp 3-branch cut
classification (`disconnected_metamourGraph_cut_classification`), the exact 2-branch
`metamourGraph G ≠ Gᶜ` classification (`disconnected_metamourGraph_ne_compl_classification`), and
the explicit $K_{3,3}$ counterexample
(`not_literal_pro_2mmr_metamour_graph_not_cn_cycleComplJoin_three_three`) are formalized below.
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

/-! ### 1. Vertex Lower Bound and Canonical Two-Cycle Split Setup -/

private lemma exists_two_components_of_not_connected {V : Type*} [Nonempty V] {H : SimpleGraph V}
    (hH : ¬H.Connected) : ∃ C₁ C₂ : H.ConnectedComponent, C₁ ≠ C₂ := by
  by_contra hall; push Not at hall
  exact hH ⟨fun a b ↦ ConnectedComponent.eq.mp (hall _ _)⟩

/-- Every nonempty finite $2$-metamour-regular graph whose metamour graph is disconnected has at
least $6$ vertices. -/
theorem six_le_card_of_disconnected_metamourGraph_two_regular {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hreg : IsMetamourRegular G 2) (hM : ¬(metamourGraph G).Connected) :
    6 ≤ Fintype.card V := by
  classical
  obtain ⟨C₁, C₂, hne⟩ := exists_two_components_of_not_connected hM
  obtain ⟨n₁, hn₁, ⟨φ₁⟩⟩ := isMetamourRegular_two_iff_components_cycle.mp hreg C₁
  obtain ⟨n₂, hn₂, ⟨φ₂⟩⟩ := isMetamourRegular_two_iff_components_cycle.mp hreg C₂
  let A₁ : Finset V := C₁.supp.toFinset
  let A₂ : Finset V := C₂.supp.toFinset
  have hcard₁ : A₁.card = n₁ := by
    simpa [A₁, Fintype.card_ofFinset] using Fintype.card_congr φ₁.toEquiv
  have hcard₂ : A₂.card = n₂ := by
    simpa [A₂, Fintype.card_ofFinset] using Fintype.card_congr φ₂.toEquiv
  have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
    hne (((C₁.mem_supp_iff v).mp (Set.mem_toFinset.mp hv₁)).symm.trans
      ((C₂.mem_supp_iff v).mp (Set.mem_toFinset.mp hv₂)))
  have hle : (A₁ ∪ A₂).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂] at hle
  omega

private def IsDisconnectedExceptional {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
    Nonempty (G ≃g graphH43a) ∨ Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨
    Nonempty (G ≃g graphH43d) ∨ Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨
    Nonempty (G ≃g graphH33c) ∨ Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e)

private def IsSmallCycleComplJoin {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g cycleComplJoin ![4, 4]) ∨
    Nonempty (G ≃g cycleComplJoin ![4, 3]) ∨
    Nonempty (G ≃g cycleComplJoin ![3, 3])

private def SatisfiesCutOutcome {V : Type*} (n : ℕ) (G : SimpleGraph V) : Prop :=
  (Even n ∧ Nonempty (G ≃g cycleGraph n)) ∨
    IsDisconnectedExceptional G ∨
    IsSmallCycleComplJoin G

private lemma iso_nonempty_iff {U V W : Type*} {G : SimpleGraph U} {G' : SimpleGraph V}
    (φ : G ≃g G') (H : SimpleGraph W) : Nonempty (G ≃g H) ↔ Nonempty (G' ≃g H) :=
  ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

private lemma iso_satisfiesCutOutcome {U V : Type*} {n : ℕ} {G : SimpleGraph U}
    {G' : SimpleGraph V} (φ : G ≃g G') (h : SatisfiesCutOutcome n G) :
    SatisfiesCutOutcome n G' := by
  rcases h with ⟨hev, hC⟩ | hEx | hJ
  · exact Or.inl ⟨hev, (iso_nonempty_iff φ _).mp hC⟩
  · refine Or.inr (Or.inl ?_)
    dsimp [IsDisconnectedExceptional] at hEx ⊢; simp only [← iso_nonempty_iff φ]; exact hEx
  · refine Or.inr (Or.inr ?_)
    dsimp [IsSmallCycleComplJoin] at hJ ⊢; simp only [← iso_nonempty_iff φ]; exact hJ

private def IsSplitTwoRegular (r₁ r₂ : ℕ) (G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)) : Prop :=
  3 ≤ r₁ ∧ 3 ≤ r₂ ∧ G₀.Connected ∧
    metamourGraph G₀ = cycleGraph r₁ ⊕g cycleGraph r₂ ∧
    ¬(G₀.comap Sum.inl).Connected ∧ ¬(G₀.comap Sum.inr).Connected

private def comapIso {α β : Type*} (G : SimpleGraph β) (e : α ≃ β) : G.comap e ≃g G where
  toEquiv := e
  map_rel_iff' := Iff.rfl

@[simp] private lemma comapIso_apply {α β : Type*} (G : SimpleGraph β) (e : α ≃ β) (x : α) :
    comapIso G e x = e x := rfl

private lemma isSplitTwoRegular_swap {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) :
    IsSplitTwoRegular r₂ r₁ (G₀.comap (Equiv.sumComm (Fin r₂) (Fin r₁))) := by
  obtain ⟨hr₁, hr₂, hconn, hM, hd₁, hd₂⟩ := h
  let φ := comapIso G₀ (Equiv.sumComm (Fin r₂) (Fin r₁))
  refine ⟨hr₂, hr₁, φ.connected_iff.mpr hconn, ?_, hd₂, hd₁⟩
  ext x y
  rw [← (isoMetamourGraph φ).map_adj_iff, isoMetamourGraph_apply, isoMetamourGraph_apply, hM]
  cases x <;> cases y <;> simp [φ]

private lemma isSplitTwoRegular_sumCongr {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) (α₁ : cycleGraph r₁ ≃g cycleGraph r₁)
    (α₂ : cycleGraph r₂ ≃g cycleGraph r₂) :
    IsSplitTwoRegular r₁ r₂ (G₀.comap (α₁.toEquiv.sumCongr α₂.toEquiv)) := by
  obtain ⟨hr₁, hr₂, hconn, hM, hd₁, hd₂⟩ := h
  let e := α₁.toEquiv.sumCongr α₂.toEquiv
  let φ := comapIso G₀ e
  have hc₁ : (G₀.comap e).comap Sum.inl = (G₀.comap Sum.inl).comap α₁.toEquiv := by ext; simp [e]
  have hc₂ : (G₀.comap e).comap Sum.inr = (G₀.comap Sum.inr).comap α₂.toEquiv := by ext; simp [e]
  refine ⟨hr₁, hr₂, φ.connected_iff.mpr hconn, ?_, ?_, ?_⟩
  · ext x y
    rw [← (isoMetamourGraph φ).map_adj_iff, isoMetamourGraph_apply, isoMetamourGraph_apply, hM]
    rcases x with u | u <;> rcases y with v | v
    · simpa [φ, e] using α₁.map_adj_iff
    · simp [φ, e]
    · simp [φ, e]
    · simpa [φ, e] using α₂.map_adj_iff
  · rw [hc₁]; exact fun hc ↦ hd₁ ((comapIso _ α₁.toEquiv).connected_iff.mp hc)
  · rw [hc₂]; exact fun hc ↦ hd₂ ((comapIso _ α₂.toEquiv).connected_iff.mp hc)

private lemma exists_isSplitTwoRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hreg : IsMetamourRegular G 2) (hM : ¬(metamourGraph G).Connected)
    (hcut : ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected) :
    ∃ (r₁ r₂ : ℕ) (G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)),
      r₁ + r₂ = Fintype.card V ∧ Nonempty (G₀ ≃g G) ∧ IsSplitTwoRegular r₁ r₂ G₀ := by
  classical
  have h2 := card_connectedComponent_metamourGraph_eq_two hconn hM hcut
  have eC : Fin 2 ≃ (metamourGraph G).ConnectedComponent := (Finite.equivFinOfCardEq h2).symm
  let CM₁ := eC 0; let CM₂ := eC 1
  have hCM_ne : CM₁ ≠ CM₂ := eC.injective.ne (by decide)
  have hpart : ∀ v : V, v ∈ CM₁.supp ↔ v ∉ CM₂.supp := fun v ↦
    ⟨fun hv₁ hv₂ ↦ hCM_ne (((CM₁.mem_supp_iff v).mp hv₁).symm.trans
      ((CM₂.mem_supp_iff v).mp hv₂)), fun hnv₂ ↦ by
      obtain ⟨i, hi⟩ := eC.surjective ((metamourGraph G).connectedComponentMk v)
      fin_cases i
      · exact (CM₁.mem_supp_iff v).mpr hi.symm
      · exact False.elim (hnv₂ ((CM₂.mem_supp_iff v).mpr hi.symm))⟩
  obtain ⟨r₁, hr₁, ⟨φ₁⟩⟩ := isMetamourRegular_two_iff_components_cycle.mp hreg CM₁
  obtain ⟨r₂, hr₂, ⟨φ₂⟩⟩ := isMetamourRegular_two_iff_components_cycle.mp hreg CM₂
  let eCompl : ↥CM₂.supp ≃ ↥(CM₁.supp)ᶜ :=
    { toFun := fun x ↦ ⟨x.1, fun hx₁ ↦ (hpart x.1).mp hx₁ x.2⟩
      invFun := fun x ↦ ⟨x.1, by_contra fun hx₂ ↦ x.2 ((hpart x.1).mpr hx₂)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eV : Fin r₁ ⊕ Fin r₂ ≃ V :=
    (φ₁.toEquiv.symm.sumCongr (φ₂.toEquiv.symm.trans eCompl)).trans (Equiv.Set.sumCompl CM₁.supp)
  let G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂) := G.comap eV
  let ψ : G₀ ≃g G := comapIso G eV
  have heV_inl : ∀ i : Fin r₁, eV (.inl i) = (φ₁.symm i).1 := fun _ ↦ rfl
  have heV_inr : ∀ j : Fin r₂, eV (.inr j) = (φ₂.symm j).1 := fun _ ↦ rfl
  have hM₀ : metamourGraph G₀ = cycleGraph r₁ ⊕g cycleGraph r₂ := by
    ext x y
    rw [← (isoMetamourGraph ψ).map_adj_iff, isoMetamourGraph_apply, isoMetamourGraph_apply]
    rcases x with i | j <;> rcases y with i' | j'
    · rw [comapIso_apply, comapIso_apply, heV_inl, heV_inl, sum_adj_inl, ← induce_adj,
        ← φ₁.symm.map_adj_iff]
    · refine ⟨fun hadj ↦ False.elim (hCM_ne (((CM₁.mem_supp_iff _).mp (φ₁.symm i).2).symm.trans
        ((ConnectedComponent.eq.mpr hadj.reachable).trans
          ((CM₂.mem_supp_iff _).mp (φ₂.symm j').2)))), fun h ↦ by simp at h⟩
    · refine ⟨fun hadj ↦ False.elim (hCM_ne (((CM₁.mem_supp_iff _).mp (φ₁.symm i').2).symm.trans
        ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans
          ((CM₂.mem_supp_iff _).mp (φ₂.symm j).2)))), fun h ↦ by simp at h⟩
    · rw [comapIso_apply, comapIso_apply, heV_inr, heV_inr, sum_adj_inr, ← induce_adj,
        ← φ₂.symm.map_adj_iff]
  let hiso₁ : G₀.comap Sum.inl ≃g G.induce CM₁.supp :=
    { toEquiv := φ₁.toEquiv.symm, map_rel_iff' := Iff.rfl }
  let hiso₂ : G₀.comap Sum.inr ≃g G.induce CM₂.supp :=
    { toEquiv := φ₂.toEquiv.symm, map_rel_iff' := Iff.rfl }
  have hd₁ : ¬(G₀.comap Sum.inl).Connected := fun hc₁ ↦
    hcut CM₁.supp (isMetamourCut_connectedComponent_supp hM CM₁) (hiso₁.connected_iff.mp hc₁)
  have hd₂ : ¬(G₀.comap Sum.inr).Connected := fun hc₂ ↦
    hcut CM₂.supp (isMetamourCut_connectedComponent_supp hM CM₂) (hiso₂.connected_iff.mp hc₂)
  exact ⟨r₁, r₂, G₀, by simpa using Fintype.card_congr eV, ⟨ψ⟩,
    hr₁, hr₂, ψ.connected_iff.mpr hconn, hM₀, hd₁, hd₂⟩

/-! ### 2. Structural Rules on Split Two-Cycle Graphs -/

private lemma cycleGraph_adj_val_iff {n : ℕ} (hn : 2 ≤ n) {x y : Fin n} :
    (cycleGraph n).Adj x y ↔
      ((x.val + 1 < n ∧ y.val = x.val + 1) ∨ (x.val + 1 = n ∧ y.val = 0)) ∨
      ((y.val + 1 < n ∧ x.val = y.val + 1) ∨ (y.val + 1 = n ∧ x.val = 0)) := by
  rw [cycleGraph_adj']
  have hsub : ∀ a b : Fin n, (a - b).val = 1 ↔
      (b.val + 1 < n ∧ a.val = b.val + 1) ∨ (b.val + 1 = n ∧ a.val = 0) := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    rw [Fin.sub_def]; dsimp
    by_cases hle : b.val ≤ a.val
    · have hlt_n : n - b.val + a.val = n + (a.val - b.val) := by omega
      rw [hlt_n, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsub x y, hsub y x, or_comm]

private lemma not_isMetamour_inl_inr {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) (a : Fin r₁) (b : Fin r₂) :
    ¬IsMetamour G₀ (.inl a) (.inr b) := by
  rw [← metamourGraph_adj, h.2.2.2.1]; simp

private lemma isMetamour_inl_iff {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) {a a' : Fin r₁} :
    IsMetamour G₀ (.inl a) (.inl a') ↔ (cycleGraph r₁).Adj a a' := by
  rw [← metamourGraph_adj, h.2.2.2.1, sum_adj_inl]

private lemma adj_inr_iff_of_adj_inl {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) {a₁ a₂ : Fin r₁} (ha : G₀.Adj (.inl a₁) (.inl a₂))
    (b : Fin r₂) : G₀.Adj (.inl a₁) (.inr b) ↔ G₀.Adj (.inl a₂) (.inr b) :=
  ⟨fun h₁ ↦ by_contra fun hn₂ ↦ not_isMetamour_inl_inr h a₂ b
    (isMetamour_iff.mpr ⟨by simp, hn₂, .inl a₁, ha.symm, h₁⟩),
   fun h₂ ↦ by_contra fun hn₁ ↦ not_isMetamour_inl_inr h a₁ b
    (isMetamour_iff.mpr ⟨by simp, hn₁, .inl a₂, ha, h₂⟩)⟩

private lemma adj_inl_iff_of_adj_inr {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) {b₁ b₂ : Fin r₂} (hb : G₀.Adj (.inr b₁) (.inr b₂))
    (a : Fin r₁) : G₀.Adj (.inl a) (.inr b₁) ↔ G₀.Adj (.inl a) (.inr b₂) :=
  ⟨fun h₁ ↦ by_contra fun hn₂ ↦ not_isMetamour_inl_inr h a b₂
    (isMetamour_iff.mpr ⟨by simp, hn₂, .inr b₁, h₁, hb⟩),
   fun h₂ ↦ by_contra fun hn₁ ↦ not_isMetamour_inl_inr h a b₁
    (isMetamour_iff.mpr ⟨by simp, hn₁, .inr b₂, h₂, hb.symm⟩)⟩

private lemma sum_walk_mem_range_inl {r₁ r₂ : ℕ} {x y : Fin r₁ ⊕ Fin r₂}
    (p : (cycleGraph r₁ ⊕g cycleGraph r₂).Walk x y) (hx : x ∈ Set.range Sum.inl) :
    y ∈ Set.range Sum.inl := by
  induction p with
  | nil => exact hx
  | @cons _ z _ hxz _ ih =>
    obtain ⟨u, rfl⟩ := hx
    cases z with
    | inl v => exact ih ⟨v, rfl⟩
    | inr w => simp at hxz

private lemma maxMetamourDegree_le_two_of_isSplitTwoRegular {r₁ r₂ : ℕ}
    {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)} (h : IsSplitTwoRegular r₁ r₂ G₀) :
    maxMetamourDegree G₀ ≤ 2 := by
  obtain ⟨hr₁, hr₂, _, hM, _, _⟩ := h
  refine maxMetamourDegree_le_iff.mpr fun x ↦ ?_
  rw [metamourDegree_def, hM]
  rcases x with a | b
  · have heq : (cycleGraph r₁ ⊕g cycleGraph r₂).neighborSet (.inl a) =
        Sum.inl '' (cycleGraph r₁).neighborSet a := by ext z; cases z <;> simp
    rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective, ncard_neighborSet]
    obtain ⟨m, rfl⟩ : ∃ m, r₁ = m + 3 := ⟨r₁ - 3, by omega⟩
    exact cycleGraph_degree_three_le.le
  · have heq : (cycleGraph r₁ ⊕g cycleGraph r₂).neighborSet (.inr b) =
        Sum.inr '' (cycleGraph r₂).neighborSet b := by ext z; cases z <;> simp
    rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective, ncard_neighborSet]
    obtain ⟨m, rfl⟩ : ∃ m, r₂ = m + 3 := ⟨r₂ - 3, by omega⟩
    exact cycleGraph_degree_three_le.le

private lemma eq_of_adj_inl_both {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) {x y z : Fin r₁}
    (hxy : G₀.Adj (.inl x) (.inl y)) (hxz : G₀.Adj (.inl x) (.inl z)) : y = z := by
  classical
  by_contra hyz
  have hr₁ := h.1; have hr₂ := h.2.1
  have hxy_ne : x ≠ y := fun heq ↦ G₀.irrefl (heq ▸ hxy)
  have hxz_ne : x ≠ z := fun heq ↦ G₀.irrefl (heq ▸ hxz)
  let U : Set (Fin r₁ ⊕ Fin r₂) := Set.range Sum.inl
  have hU : IsMetamourCut G₀ U := by
    refine isMetamourCut_iff.mpr ⟨⟨.inl x, x, rfl⟩,
      ⟨.inr ⟨0, by omega⟩, by simp [U]⟩, fun u hu v hr ↦ ?_⟩
    rw [h.2.2.2.1] at hr; obtain ⟨p⟩ := hr; exact sum_walk_mem_range_inl p hu
  let hisoU : G₀.comap Sum.inl ≃g G₀.induce U :=
    { toEquiv := Equiv.ofInjective Sum.inl Sum.inl_injective, map_rel_iff' := Iff.rfl }
  have hdiscU : ¬(G₀.induce U).Connected := fun hc ↦ h.2.2.2.2.1 (hisoU.connected_iff.mpr hc)
  let xU : U := ⟨.inl x, x, rfl⟩; let yU : U := ⟨.inl y, y, rfl⟩; let zU : U := ⟨.inl z, z, rfl⟩
  let C := (G₀.induce U).connectedComponentMk xU
  have hxC : xU ∈ C.supp := (C.mem_supp_iff _).mpr rfl
  have hyC : yU ∈ C.supp := (C.mem_supp_iff _).mpr
    (ConnectedComponent.eq.mpr (induce_adj.mpr hxy.symm).reachable)
  have hzC : zU ∈ C.supp := (C.mem_supp_iff _).mpr
    (ConnectedComponent.eq.mpr (induce_adj.mpr hxz.symm).reachable)
  have hle2 : Nat.card C.supp ≤ 2 := (card_supp_le_and_subset_component_of_isMetamourCut h.2.2.1
    (maxMetamourDegree_le_two_of_isSplitTwoRegular h) hU hdiscU C).1
  let S : Set C.supp := {⟨xU, hxC⟩, ⟨yU, hyC⟩, ⟨zU, hzC⟩}
  have hxyS : (⟨xU, hxC⟩ : C.supp) ≠ ⟨yU, hyC⟩ := fun heq ↦
    hxy_ne (Sum.inl_injective (congrArg (Subtype.val ∘ Subtype.val) heq))
  have hxzS : (⟨xU, hxC⟩ : C.supp) ≠ ⟨zU, hzC⟩ := fun heq ↦
    hxz_ne (Sum.inl_injective (congrArg (Subtype.val ∘ Subtype.val) heq))
  have hyzS : (⟨yU, hyC⟩ : C.supp) ≠ ⟨zU, hzC⟩ := fun heq ↦
    hyz (Sum.inl_injective (congrArg (Subtype.val ∘ Subtype.val) heq))
  have hcardS : S.ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxyS, hxzS]), Set.ncard_pair hyzS]
  have hleS : S.ncard ≤ (Set.univ : Set C.supp).ncard := Set.ncard_le_ncard (Set.subset_univ S)
  rw [Set.ncard_univ] at hleS
  omega

private lemma eq_four_and_antipodal_of_adj_inl {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) {x₀ y₀ : Fin r₁} (hxy₀ : G₀.Adj (.inl x₀) (.inl y₀)) :
    r₁ = 4 ∧ ∀ x y : Fin r₁, G₀.Adj (.inl x) (.inl y) → y.val = (x.val + 2) % r₁ := by
  have hshare : ∀ {x y z : Fin r₁}, G₀.Adj (.inl x) (.inl y) →
      (cycleGraph r₁).Adj x z → (cycleGraph r₁).Adj y z := by
    intro x y z hxy hxz
    obtain ⟨_, hnadj_xz, w, hxw, hwz⟩ := isMetamour_iff.mp ((isMetamour_inl_iff h).mpr hxz)
    rcases w with u | b
    · have huy : y = u := eq_of_adj_inl_both h hxy hxw
      subst huy
      exact False.elim (((cycleGraph r₁).ne_of_adj hxz) (eq_of_adj_inl_both h hxy.symm hwz))
    · have hyb : G₀.Adj (.inl y) (.inr b) := (adj_inr_iff_of_adj_inl h hxy b).mp hxw
      have hyz_ne : y ≠ z := fun heq ↦ hnadj_xz (heq ▸ hxy)
      have hnadj_yz : ¬G₀.Adj (.inl y) (.inl z) := fun hyz ↦
        ((cycleGraph r₁).ne_of_adj hxz) (eq_of_adj_inl_both h hxy.symm hyz)
      exact (isMetamour_inl_iff h).mp
        (isMetamour_iff.mpr ⟨by simp [hyz_ne], hnadj_yz, .inr b, hyb, hwz⟩)
  have hr₁_ge3 := h.1
  have hr₁_ne3 : r₁ ≠ 3 := by
    rintro rfl
    have hnot : ¬(cycleGraph 3).Adj x₀ y₀ := fun hc ↦
      ((isMetamour_inl_iff h).mpr hc).not_adj hxy₀
    rw [cycleGraph_three_eq_top, top_adj] at hnot
    exact hnot fun heq ↦ G₀.irrefl (heq ▸ hxy₀)
  have hant : ∀ {x y : Fin r₁}, G₀.Adj (.inl x) (.inl y) → r₁ = 4 ∧ y.val = (x.val + 2) % 4 := by
    intro x y hxy
    have hne : x.val ≠ y.val := fun heq ↦ G₀.irrefl (Fin.ext heq ▸ hxy)
    have hx := x.isLt; have hy := y.isLt
    obtain ⟨a₁, ha₁_lt, ha₁_eq⟩ : ∃ a₁ < r₁,
        (x.val + 1 < r₁ ∧ a₁ = x.val + 1) ∨ (x.val + 1 = r₁ ∧ a₁ = 0) :=
      if hlt : x.val + 1 < r₁ then ⟨x.val + 1, hlt, Or.inl ⟨hlt, rfl⟩⟩
      else ⟨0, by omega, Or.inr ⟨by omega, rfl⟩⟩
    obtain ⟨a₂, ha₂_lt, ha₂_eq⟩ : ∃ a₂ < r₁,
        (x.val = 0 ∧ a₂ + 1 = r₁) ∨ (0 < x.val ∧ x.val = a₂ + 1) :=
      if hx0 : x.val = 0 then ⟨r₁ - 1, by omega, Or.inl ⟨hx0, by omega⟩⟩
      else ⟨x.val - 1, by omega, Or.inr ⟨by omega, by omega⟩⟩
    have hz₁ : (cycleGraph r₁).Adj x ⟨a₁, ha₁_lt⟩ := by
      rw [cycleGraph_adj_val_iff (by omega)]; dsimp; omega
    have hz₂ : (cycleGraph r₁).Adj x ⟨a₂, ha₂_lt⟩ := by
      rw [cycleGraph_adj_val_iff (by omega)]; dsimp; omega
    have hy₁ := (cycleGraph_adj_val_iff (by omega)).mp (hshare hxy hz₁)
    have hy₂ := (cycleGraph_adj_val_iff (by omega)).mp (hshare hxy hz₂)
    dsimp at hy₁ hy₂
    omega
  obtain ⟨hr4, _⟩ := hant hxy₀
  subst hr4
  exact ⟨rfl, fun x y hxy ↦ (hant hxy).2⟩

private lemma fin_succ_val {m : ℕ} (i : Fin (m + 4)) :
    (i + 1).val = if i.val + 1 < m + 4 then i.val + 1 else 0 := by
  have hi := i.isLt
  have h1 : (1 : Fin (m + 4)).val = 1 := Nat.mod_eq_of_lt (a := 1) (b := m + 4) (by omega)
  rw [Fin.val_add, h1]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have heq : i.val + 1 = m + 4 := by omega
    rw [heq, Nat.mod_self]

private lemma cycle_pair_eq_of_four_le {m : ℕ} {i j : Fin (m + 4)}
    (hiff : ∀ u : Fin (m + 4), (u = i ∨ u = i + 1) ↔ (u = j ∨ u = j + 1)) : i = j := by
  have hj : j = i ∨ j = i + 1 := (hiff j).mpr (Or.inl rfl)
  have hj1 : j + 1 = i ∨ j + 1 = i + 1 := (hiff (j + 1)).mpr (Or.inr rfl)
  have hi_lt := i.isLt; have hj_lt := j.isLt
  have hi1 := fin_succ_val i; have hj1_v := fin_succ_val j
  simp only [Fin.ext_iff] at hj hj1 ⊢
  split_ifs at hi1 hj1_v <;> omega

private lemma cycle_no_third_adj {m : ℕ} {i u : Fin (m + 4)}
    (hui : u ≠ i) (hui1 : u ≠ i + 1)
    (hc1 : (cycleGraph (m + 4)).Adj u i) (hc2 : (cycleGraph (m + 4)).Adj u (i + 1)) : False := by
  have hi_lt := i.isLt; have hu_lt := u.isLt; have hi1 := fin_succ_val i
  have hne1 : u.val ≠ i.val := Fin.val_ne_of_ne hui
  have hne2 : u.val ≠ (i + 1).val := Fin.val_ne_of_ne hui1
  rw [cycleGraph_adj_val_iff (by omega)] at hc1 hc2
  split_ifs at hi1 <;> omega

private lemma cycle_adj_succ {m : ℕ} (i : Fin (m + 4)) : (cycleGraph (m + 4)).Adj i (i + 1) := by
  have hi_lt := i.isLt; have hi1 := fin_succ_val i
  rw [cycleGraph_adj_val_iff (by omega)]; split_ifs at hi1 <;> omega

private lemma exists_inj_edge_map_of_comap_inl_eq_bot {m r₂ : ℕ}
    {G₀ : SimpleGraph (Fin (m + 4) ⊕ Fin r₂)} (h : IsSplitTwoRegular (m + 4) r₂ G₀)
    (hbot₁ : G₀.comap Sum.inl = ⊥) :
    ∃ f : Fin (m + 4) → Fin r₂, Function.Injective f ∧
      ∀ (i u : Fin (m + 4)), G₀.Adj (.inl u) (.inr (f i)) ↔ u = i ∨ u = i + 1 := by
  classical
  have hn_inl : ∀ u v : Fin (m + 4), ¬G₀.Adj (.inl u) (.inl v) := fun u v huv ↦ by
    have hb : (G₀.comap Sum.inl).Adj u v := huv; rw [hbot₁] at hb; exact hb
  have hnb_pair : ∀ {b : Fin r₂} {i : Fin (m + 4)},
      G₀.Adj (.inl i) (.inr b) → G₀.Adj (.inl (i + 1)) (.inr b) →
      ∀ u : Fin (m + 4), G₀.Adj (.inl u) (.inr b) ↔ u = i ∨ u = i + 1 := by
    intro b i hi hi1 u
    refine ⟨fun hu ↦ by_contra fun hnot ↦ ?_, fun hmem ↦ hmem.elim (· ▸ hi) (· ▸ hi1)⟩
    push Not at hnot; obtain ⟨hui, hui1⟩ := hnot
    exact cycle_no_third_adj hui hui1
      ((isMetamour_inl_iff h).mp
        (isMetamour_iff.mpr ⟨by simp [hui], hn_inl u i, .inr b, hu, hi.symm⟩))
      ((isMetamour_inl_iff h).mp
        (isMetamour_iff.mpr ⟨by simp [hui1], hn_inl u (i + 1), .inr b, hu, hi1.symm⟩))
  have hex_f : ∀ i : Fin (m + 4), ∃ b : Fin r₂,
      G₀.Adj (.inl i) (.inr b) ∧ G₀.Adj (.inl (i + 1)) (.inr b) := by
    intro i
    obtain ⟨_, _, w, hiw, hw1⟩ := isMetamour_iff.mp ((isMetamour_inl_iff h).mpr (cycle_adj_succ i))
    rcases w with u | b
    · exact False.elim (hn_inl i u hiw)
    · exact ⟨b, hiw, hw1.symm⟩
  choose f hf using hex_f
  have hf_inj : Function.Injective f := fun i j hij ↦
    cycle_pair_eq_of_four_le fun u ↦ by
      rw [← hnb_pair (hf i).1 (hf i).2 u, hij, hnb_pair (hf j).1 (hf j).2 u]
  exact ⟨f, hf_inj, fun i u ↦ hnb_pair (hf i).1 (hf i).2 u⟩

private lemma even_and_iso_cycleGraph_of_comap_inl_eq_bot {r₁ r₂ : ℕ}
    {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)} (h : IsSplitTwoRegular r₁ r₂ G₀)
    (hr₁4 : 4 ≤ r₁) (hbot₁ : G₀.comap Sum.inl = ⊥) :
    Even (r₁ + r₂) ∧ Nonempty (G₀ ≃g cycleGraph (r₁ + r₂)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, r₁ = m + 4 := ⟨r₁ - 4, by omega⟩
  obtain ⟨f, hf_inj, hf_adj⟩ := exists_inj_edge_map_of_comap_inl_eq_bot h hbot₁
  have hle_r : m + 4 ≤ r₂ := by simpa using Fintype.card_le_of_injective f hf_inj
  have hbot₂ : G₀.comap Sum.inr = ⊥ := by
    by_contra hne_bot
    obtain ⟨b₁, b₂, hb₁₂⟩ : ∃ b₁ b₂ : Fin r₂, G₀.Adj (.inr b₁) (.inr b₂) := by
      by_contra hall; push Not at hall; exact hne_bot (by ext x y; simp [hall x y])
    have hb_ne : b₁ ≠ b₂ := fun heq ↦ G₀.irrefl (heq ▸ hb₁₂)
    have hr₂_eq4 : r₂ = 4 := (eq_four_and_antipodal_of_adj_inl (isSplitTwoRegular_swap h) hb₁₂).1
    subst hr₂_eq4; obtain rfl : m = 0 := by omega
    obtain ⟨i₁, rfl⟩ := (Finite.surjective_of_injective hf_inj) b₁
    obtain ⟨i₂, rfl⟩ := (Finite.surjective_of_injective hf_inj) b₂
    refine hb_ne (congrArg f (cycle_pair_eq_of_four_le fun u ↦ ?_))
    rw [← hf_adj i₁ u, adj_inl_iff_of_adj_inr h hb₁₂ u, hf_adj i₂ u]
  have hle_l : r₂ ≤ m + 4 := by
    obtain ⟨k, rfl⟩ : ∃ k, r₂ = k + 4 := ⟨r₂ - 4, by omega⟩
    obtain ⟨g, hg_inj, _⟩ :=
      exists_inj_edge_map_of_comap_inl_eq_bot (isSplitTwoRegular_swap h) hbot₂
    simpa using Fintype.card_le_of_injective g hg_inj
  have hr₂_eq : r₂ = m + 4 := by omega
  subst hr₂_eq
  let ef : Fin (m + 4) ≃ Fin (m + 4) :=
    Equiv.ofBijective f ⟨hf_inj, Finite.surjective_of_injective hf_inj⟩
  have hn_inl : ∀ u v : Fin (m + 4), ¬G₀.Adj (.inl u) (.inl v) := fun u v huv ↦ by
    have hb : (G₀.comap Sum.inl).Adj u v := huv; rw [hbot₁] at hb; exact hb
  have hn_inr : ∀ u v : Fin (m + 4), ¬G₀.Adj (.inr u) (.inr v) := fun u v huv ↦ by
    have hb : (G₀.comap Sum.inr).Adj u v := huv; rw [hbot₂] at hb; exact hb
  have hadj_cross : ∀ (u b : Fin (m + 4)),
      G₀.Adj (.inl u) (.inr b) ↔ u = ef.symm b ∨ u = ef.symm b + 1 := by
    intro u b; conv_lhs => rw [← ef.apply_symm_apply b]
    exact hf_adj (ef.symm b) u
  let toCyc : Fin (m + 4) ⊕ Fin (m + 4) → Fin ((m + 4) + (m + 4))
    | .inl i => ⟨2 * i.val, by omega⟩
    | .inr b => ⟨2 * (ef.symm b).val + 1, by omega⟩
  have hinj : Function.Injective toCyc := by
    rintro (i | b) (j | b') h <;> dsimp [toCyc] at h <;> rw [Fin.ext_iff] at h <;> dsimp at h
    · exact congrArg Sum.inl (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg Sum.inr (ef.symm.injective (Fin.ext (by omega)))
  refine ⟨⟨m + 4, rfl⟩, ⟨{
    toEquiv := Equiv.ofBijective toCyc
      ((Fintype.bijective_iff_injective_and_card toCyc).mpr ⟨hinj, by simp⟩)
    map_rel_iff' := ?_ }⟩⟩
  rintro (u | b) (v | b') <;> simp only [Equiv.ofBijective_apply]
  · rw [cycleGraph_adj_val_iff (by omega)]; dsimp [toCyc]
    have hu := u.isLt; have hv := v.isLt
    exact ⟨fun hor ↦ by omega, fun hadj ↦ False.elim (hn_inl u v hadj)⟩
  · rw [cycleGraph_adj_val_iff (by omega), hadj_cross]; dsimp [toCyc]
    set j := ef.symm b'
    have hu := u.isLt; have hj := j.isLt; have hj1 := fin_succ_val j
    rw [Fin.ext_iff, Fin.ext_iff]; split_ifs at hj1 <;> omega
  · rw [cycleGraph_adj_val_iff (by omega), adj_comm, hadj_cross]; dsimp [toCyc]
    set j := ef.symm b
    have hv := v.isLt; have hj := j.isLt; have hj1 := fin_succ_val j
    rw [Fin.ext_iff, Fin.ext_iff]; split_ifs at hj1 <;> omega
  · rw [cycleGraph_adj_val_iff (by omega)]; dsimp [toCyc]
    have hb₁ := (ef.symm b).isLt; have hb₂ := (ef.symm b').isLt
    exact ⟨fun hor ↦ by omega, fun hadj ↦ False.elim (hn_inr b b' hadj)⟩

/-! ### 3. Bipartite Component-Block Representation and Small Signature Claims -/

private def bipartiteBlockGraph {r₁ r₂ k₁ k₂ : ℕ} (G₁ : SimpleGraph (Fin r₁))
    (c₁ : Fin r₁ → Fin k₁) (G₂ : SimpleGraph (Fin r₂)) (c₂ : Fin r₂ → Fin k₂)
    (E : Fin k₁ → Fin k₂ → Bool) : SimpleGraph (Fin r₁ ⊕ Fin r₂) where
  Adj
    | .inl a, .inl a' => G₁.Adj a a'
    | .inr b, .inr b' => G₂.Adj b b'
    | .inl a, .inr b => E (c₁ a) (c₂ b) = true
    | .inr b, .inl a => E (c₁ a) (c₂ b) = true
  symm := ⟨by rintro (a | b) (a' | b') h <;> [exact h.symm; exact h; exact h; exact h.symm]⟩
  loopless := ⟨by rintro (a | b) h <;> [exact G₁.irrefl h; exact G₂.irrefl h]⟩

private instance instDecidableRelBipartiteBlockGraphAdj {r₁ r₂ k₁ k₂ : ℕ}
    (G₁ : SimpleGraph (Fin r₁)) [DecidableRel G₁.Adj] (c₁ : Fin r₁ → Fin k₁)
    (G₂ : SimpleGraph (Fin r₂)) [DecidableRel G₂.Adj] (c₂ : Fin r₂ → Fin k₂)
    (E : Fin k₁ → Fin k₂ → Bool) :
    DecidableRel (bipartiteBlockGraph G₁ c₁ G₂ c₂ E).Adj
  | .inl a, .inl a' => inferInstanceAs (Decidable (G₁.Adj a a'))
  | .inr b, .inr b' => inferInstanceAs (Decidable (G₂.Adj b b'))
  | .inl a, .inr b => inferInstanceAs (Decidable (E (c₁ a) (c₂ b) = true))
  | .inr b, .inl a => inferInstanceAs (Decidable (E (c₁ a) (c₂ b) = true))

private def IsSideBlock {r k : ℕ} (Gs : SimpleGraph (Fin r)) (cs : Fin r → Fin k)
    (reps : Fin k → Fin r) : Prop :=
  (∀ i, cs (reps i) = i) ∧
    (∀ a, a = reps (cs a) ∨ Gs.Adj a (reps (cs a))) ∧
    (∀ a a', Gs.Adj a a' → cs a = cs a')

private abbrev sideG4_22 : SimpleGraph (Fin 4) := edgeListGraph 4 [(0, 2), (1, 3)]
private abbrev sideC4_22 : Fin 4 → Fin 2 := ![0, 1, 0, 1]
private abbrev sideRep4_22 : Fin 2 → Fin 4 := ![0, 1]
private abbrev sideG4_211 : SimpleGraph (Fin 4) := edgeListGraph 4 [(0, 2)]
private abbrev sideC4_211 : Fin 4 → Fin 3 := ![0, 1, 0, 2]
private abbrev sideRep4_211 : Fin 3 → Fin 4 := ![0, 1, 3]
private abbrev sideG3_111 : SimpleGraph (Fin 3) := edgeListGraph 3 []
private abbrev sideC3_111 : Fin 3 → Fin 3 := id
private abbrev sideRep3_111 : Fin 3 → Fin 3 := id

private lemma isSideBlock_4_22 : IsSideBlock sideG4_22 sideC4_22 sideRep4_22 :=
  ⟨by decide, by decide, by decide⟩

private lemma isSideBlock_4_211 : IsSideBlock sideG4_211 sideC4_211 sideRep4_211 :=
  ⟨by decide, by decide, by decide⟩

private lemma isSideBlock_3_111 : IsSideBlock sideG3_111 sideC3_111 sideRep3_111 :=
  ⟨by decide, by decide, by decide⟩

private lemma sideG3_111_eq_bot : sideG3_111 = ⊥ := by ext u v; revert u v; decide

private def bipartiteBlockPermIso {r₁ r₂ k₁ k₂ : ℕ} (G₁ : SimpleGraph (Fin r₁))
    (c₁ : Fin r₁ → Fin k₁) (G₂ : SimpleGraph (Fin r₂)) (c₂ : Fin r₂ → Fin k₂)
    (E : Fin k₁ → Fin k₂ → Bool) (α₁ : Fin r₁ ≃ Fin r₁) (π₁ : Fin k₁ ≃ Fin k₁)
    (α₂ : Fin r₂ ≃ Fin r₂) (π₂ : Fin k₂ ≃ Fin k₂)
    (hG₁ : ∀ a a', G₁.Adj (α₁ a) (α₁ a') ↔ G₁.Adj a a')
    (hc₁ : ∀ a, c₁ (α₁ a) = π₁ (c₁ a))
    (hG₂ : ∀ b b', G₂.Adj (α₂ b) (α₂ b') ↔ G₂.Adj b b')
    (hc₂ : ∀ b, c₂ (α₂ b) = π₂ (c₂ b)) :
    bipartiteBlockGraph G₁ c₁ G₂ c₂ (fun i j ↦ E (π₁ i) (π₂ j)) ≃g
      bipartiteBlockGraph G₁ c₁ G₂ c₂ E where
  toEquiv := α₁.sumCongr α₂
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · exact hG₁ a a'
    · dsimp [bipartiteBlockGraph]; rw [hc₁ a, hc₂ b']
    · dsimp [bipartiteBlockGraph]; rw [hc₁ a', hc₂ b]
    · exact hG₂ b b'

private noncomputable def isoFinOfSumElim {r₁ r₂ n : ℕ} {G : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    {H : SimpleGraph (Fin n)} (v₁ : Fin r₁ → Fin n) (v₂ : Fin r₂ → Fin n)
    (hcard : r₁ + r₂ = n)
    (hinj : ∀ x y : Fin r₁ ⊕ Fin r₂, Sum.elim v₁ v₂ x = Sum.elim v₁ v₂ y → x = y)
    (hadj : ∀ x y : Fin r₁ ⊕ Fin r₂, G.Adj x y ↔ H.Adj (Sum.elim v₁ v₂ x) (Sum.elim v₁ v₂ y)) :
    G ≃g H where
  toEquiv := Equiv.ofBijective (Sum.elim v₁ v₂)
    ((Fintype.bijective_iff_injective_and_card (Sum.elim v₁ v₂)).mpr ⟨hinj, by simp [hcard]⟩)
  map_rel_iff' := (hadj _ _).symm

private def sumEquivSigmaTwo (r₁ r₂ : ℕ) : Fin r₁ ⊕ Fin r₂ ≃ Σ i : Fin 2, Fin (![r₁, r₂] i) where
  toFun | .inl a => ⟨0, a⟩ | .inr b => ⟨1, b⟩
  invFun | ⟨0, a⟩ => .inl a | ⟨1, b⟩ => .inr b
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨i, _⟩; fin_cases i <;> rfl

private def isoCycleComplJoinTwo {r₁ r₂ : ℕ} {G : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (hadj : ∀ x y : Fin r₁ ⊕ Fin r₂,
      G.Adj x y ↔ (cycleComplJoin ![r₁, r₂]).Adj (sumEquivSigmaTwo r₁ r₂ x)
        (sumEquivSigmaTwo r₁ r₂ y)) :
    G ≃g cycleComplJoin ![r₁, r₂] where
  toEquiv := sumEquivSigmaTwo r₁ r₂
  map_rel_iff' := (hadj _ _).symm

private lemma walk_exists_cross_left {r₁ r₂ k₁ k₂ : ℕ} {G₁ : SimpleGraph (Fin r₁)}
    {c₁ : Fin r₁ → Fin k₁} {rep₁ : Fin k₁ → Fin r₁} {G₂ : SimpleGraph (Fin r₂)}
    {c₂ : Fin r₂ → Fin k₂} {E : Fin k₁ → Fin k₂ → Bool} (hs₁ : IsSideBlock G₁ c₁ rep₁)
    {x y : Fin r₁ ⊕ Fin r₂} (p : (bipartiteBlockGraph G₁ c₁ G₂ c₂ E).Walk x y)
    (i : Fin k₁) (hx : ∃ a, x = .inl a ∧ c₁ a = i) (hy : ∃ b, y = .inr b) :
    ∃ j : Fin k₂, E i j = true := by
  induction p with
  | nil => obtain ⟨_, rfl, _⟩ := hx; obtain ⟨_, hb⟩ := hy; cases hb
  | @cons _ z _ hxz _ ih =>
    obtain ⟨a, rfl, hca⟩ := hx
    cases z with
    | inl a' => exact ih ⟨a', rfl, (hs₁.2.2 a a' hxz).symm.trans hca⟩ hy
    | inr b' => exact ⟨c₂ b', hca ▸ hxz⟩

private lemma bipartiteBlock_left_props {r₁ r₂ k₁ k₂ : ℕ} [NeZero k₂]
    {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)} (h : IsSplitTwoRegular r₁ r₂ G₀)
    {G₁ : SimpleGraph (Fin r₁)} {c₁ : Fin r₁ → Fin k₁} {rep₁ : Fin k₁ → Fin r₁}
    (hs₁ : IsSideBlock G₁ c₁ rep₁) (hG₁ : G₀.comap Sum.inl = G₁)
    {G₂ : SimpleGraph (Fin r₂)} {c₂ : Fin r₂ → Fin k₂} {rep₂ : Fin k₂ → Fin r₂}
    (hs₂ : IsSideBlock G₂ c₂ rep₂) (hG₂ : G₀.comap Sum.inr = G₂)
    (E : Fin k₁ → Fin k₂ → Bool)
    (hE : ∀ i j, (E i j = true) ↔ G₀.Adj (.inl (rep₁ i)) (.inr (rep₂ j))) :
    G₀ = bipartiteBlockGraph G₁ c₁ G₂ c₂ E ∧
      (∀ i : Fin k₁, ∃ j : Fin k₂, E i j = true) ∧
      (∀ i₁ i₂ : Fin k₁, i₁ ≠ i₂ →
        ((cycleGraph r₁).Adj (rep₁ i₁) (rep₁ i₂) ↔
          ∃ j : Fin k₂, E i₁ j = true ∧ E i₂ j = true)) := by
  have hG₁_adj : ∀ u v, G₀.Adj (.inl u) (.inl v) ↔ G₁.Adj u v := fun u v ↦ by rw [← hG₁]; rfl
  have hG₂_adj : ∀ u v, G₀.Adj (.inr u) (.inr v) ↔ G₂.Adj u v := fun u v ↦ by rw [← hG₂]; rfl
  have hcross : ∀ a b, G₀.Adj (.inl a) (.inr b) ↔ E (c₁ a) (c₂ b) = true := by
    intro a b; rw [hE]
    have ha_iff : G₀.Adj (.inl a) (.inr b) ↔ G₀.Adj (.inl (rep₁ (c₁ a))) (.inr b) := by
      rcases hs₁.2.1 a with heq | hadj
      · rw [← heq]
      · exact adj_inr_iff_of_adj_inl h ((hG₁_adj _ _).mpr hadj) b
    have hb_iff : G₀.Adj (.inl (rep₁ (c₁ a))) (.inr b) ↔
        G₀.Adj (.inl (rep₁ (c₁ a))) (.inr (rep₂ (c₂ b))) := by
      rcases hs₂.2.1 b with heq | hadj
      · rw [← heq]
      · exact adj_inl_iff_of_adj_inr h ((hG₂_adj _ _).mpr hadj) _
    exact ha_iff.trans hb_iff
  have hEq : G₀ = bipartiteBlockGraph G₁ c₁ G₂ c₂ E := by
    ext x y; rcases x with a | b <;> rcases y with a' | b'
    · exact hG₁_adj a a'
    · exact hcross a b'
    · rw [adj_comm]; exact hcross a' b
    · exact hG₂_adj b b'
  refine ⟨hEq, fun i ↦ ?_, fun i₁ i₂ hne ↦ ?_⟩
  · obtain ⟨p⟩ := h.2.2.1 (.inl (rep₁ i)) (.inr (rep₂ 0))
    rw [hEq] at p
    exact walk_exists_cross_left hs₁ p i ⟨rep₁ i, rfl, hs₁.1 i⟩ ⟨rep₂ 0, rfl⟩
  · rw [← isMetamour_inl_iff h, isMetamour_iff]
    have hrep_ne : rep₁ i₁ ≠ rep₁ i₂ := fun heq ↦ hne (by rw [← hs₁.1 i₁, heq, hs₁.1 i₂])
    have hnadj : ¬G₀.Adj (.inl (rep₁ i₁)) (.inl (rep₁ i₂)) := fun hadj ↦
      hne (by rw [← hs₁.1 i₁, hs₁.2.2 _ _ ((hG₁_adj _ _).mp hadj), hs₁.1 i₂])
    refine ⟨fun ⟨_, _, w, hw₁, hw₂⟩ ↦ ?_, fun ⟨j, hj₁, hj₂⟩ ↦ ?_⟩
    · rcases w with u | b
      · exact False.elim (hne (by rw [← hs₁.1 i₁, hs₁.2.2 _ _ ((hG₁_adj _ _).mp hw₁),
          hs₁.2.2 _ _ ((hG₁_adj _ _).mp hw₂), hs₁.1 i₂]))
      · rw [hcross, hs₁.1 i₁] at hw₁; rw [adj_comm, hcross, hs₁.1 i₂] at hw₂
        exact ⟨c₂ b, hw₁, hw₂⟩
    · exact ⟨by simp [hrep_ne], hnadj, .inr (rep₂ j), (hE _ _).mp hj₁, ((hE _ _).mp hj₂).symm⟩

private lemma bipartiteBlock_properties {r₁ r₂ k₁ k₂ : ℕ} [NeZero k₁] [NeZero k₂]
    {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)} (h : IsSplitTwoRegular r₁ r₂ G₀)
    {G₁ : SimpleGraph (Fin r₁)} {c₁ : Fin r₁ → Fin k₁} {rep₁ : Fin k₁ → Fin r₁}
    (hs₁ : IsSideBlock G₁ c₁ rep₁) (hG₁ : G₀.comap Sum.inl = G₁)
    {G₂ : SimpleGraph (Fin r₂)} {c₂ : Fin r₂ → Fin k₂} {rep₂ : Fin k₂ → Fin r₂}
    (hs₂ : IsSideBlock G₂ c₂ rep₂) (hG₂ : G₀.comap Sum.inr = G₂) :
    ∃ E : Fin k₁ → Fin k₂ → Bool,
      G₀ = bipartiteBlockGraph G₁ c₁ G₂ c₂ E ∧
      (∀ i : Fin k₁, ∃ j : Fin k₂, E i j = true) ∧
      (∀ j : Fin k₂, ∃ i : Fin k₁, E i j = true) ∧
      (∀ i₁ i₂ : Fin k₁, i₁ ≠ i₂ →
        ((cycleGraph r₁).Adj (rep₁ i₁) (rep₁ i₂) ↔ ∃ j : Fin k₂, E i₁ j = true ∧ E i₂ j = true)) ∧
      (∀ j₁ j₂ : Fin k₂, j₁ ≠ j₂ →
        ((cycleGraph r₂).Adj (rep₂ j₁) (rep₂ j₂) ↔
          ∃ i : Fin k₁, E i j₁ = true ∧ E i j₂ = true)) := by
  classical
  let E : Fin k₁ → Fin k₂ → Bool := fun i j ↦ decide (G₀.Adj (.inl (rep₁ i)) (.inr (rep₂ j)))
  obtain ⟨hEq, hrow, hmmL⟩ := bipartiteBlock_left_props h hs₁ hG₁ hs₂ hG₂ E
    (fun _ _ ↦ decide_eq_true_iff)
  obtain ⟨_, hcol, hmmR⟩ := bipartiteBlock_left_props (isSplitTwoRegular_swap h) hs₂ hG₂ hs₁ hG₁
    (fun j i ↦ E i j) (fun j i ↦ by simp [E, adj_comm])
  exact ⟨E, hEq, hrow, hcol, hmmL, hmmR⟩

private def rotCycleFour : cycleGraph 4 ≃g cycleGraph 4 where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by decide

private lemma sideG4_22_adj_antipodal {u v : Fin 4} (hv : v.val = (u.val + 2) % 4) :
    sideG4_22.Adj u v := by
  fin_cases u <;> fin_cases v <;> simp at hv <;> decide

private lemma eq_sideG4_211_of_adj_02 {r₂ : ℕ} {G₀ : SimpleGraph (Fin 4 ⊕ Fin r₂)}
    (hant : ∀ x y : Fin 4, G₀.Adj (.inl x) (.inl y) → y.val = (x.val + 2) % 4)
    (h02 : G₀.Adj (.inl 0) (.inl 2)) (hn13 : ¬G₀.Adj (.inl 1) (.inl 3)) :
    G₀.comap Sum.inl = sideG4_211 := by
  have h211 : sideG4_211.Adj 0 2 ∧ sideG4_211.Adj 2 0 := by decide
  ext u v; refine ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩
  · have hv := hant u v huv
    fin_cases u <;> fin_cases v <;> simp at hv
    · exact h211.1
    · exact False.elim (hn13 huv)
    · exact h211.2
    · exact False.elim (hn13 huv.symm)
  · fin_cases u <;> fin_cases v <;> simp [sideG4_211] at huv
    · exact h02
    · exact h02.symm

private lemma normalize_left_four {r₂ : ℕ} {G₀ : SimpleGraph (Fin 4 ⊕ Fin r₂)}
    (h : IsSplitTwoRegular 4 r₂ G₀) (hne : G₀.comap Sum.inl ≠ ⊥) :
    ∃ G₀' : SimpleGraph (Fin 4 ⊕ Fin r₂),
      Nonempty (G₀' ≃g G₀) ∧ IsSplitTwoRegular 4 r₂ G₀' ∧
      G₀'.comap Sum.inr = G₀.comap Sum.inr ∧
      (G₀'.comap Sum.inl = sideG4_22 ∨ G₀'.comap Sum.inl = sideG4_211) := by
  classical
  obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀ : Fin 4, G₀.Adj (.inl x₀) (.inl y₀) := by
    by_contra hall; push Not at hall; exact hne (by ext x y; simp [hall x y])
  have hant := (eq_four_and_antipodal_of_adj_inl h hxy₀).2
  have hor : G₀.Adj (.inl 0) (.inl 2) ∨ G₀.Adj (.inl 1) (.inl 3) := by
    have hy₀ := hant x₀ y₀ hxy₀
    fin_cases x₀ <;> fin_cases y₀ <;> simp at hy₀
    · exact Or.inl hxy₀
    · exact Or.inr hxy₀
    · exact Or.inl hxy₀.symm
    · exact Or.inr hxy₀.symm
  by_cases h02 : G₀.Adj (.inl 0) (.inl 2)
  · by_cases h13 : G₀.Adj (.inl 1) (.inl 3)
    · refine ⟨G₀, ⟨Iso.refl⟩, h, rfl, Or.inl ?_⟩
      ext u v; refine ⟨fun huv ↦ sideG4_22_adj_antipodal (hant u v huv), fun huv ↦ ?_⟩
      fin_cases u <;> fin_cases v <;> simp [sideG4_22] at huv
      all_goals first | exact h02 | exact h02.symm | exact h13 | exact h13.symm
    · exact ⟨G₀, ⟨Iso.refl⟩, h, rfl, Or.inr (eq_sideG4_211_of_adj_02 hant h02 h13)⟩
  · have h13 : G₀.Adj (.inl 1) (.inl 3) := hor.resolve_left h02
    let e := rotCycleFour.toEquiv.sumCongr (Equiv.refl (Fin r₂))
    have h' := isSplitTwoRegular_sumCongr h rotCycleFour Iso.refl
    have h02' : (G₀.comap e).Adj (.inl 0) (.inl 2) := h13
    exact ⟨G₀.comap e, ⟨comapIso G₀ e⟩, h', rfl,
      Or.inr (eq_sideG4_211_of_adj_02 ((eq_four_and_antipodal_of_adj_inl h' h02').2) h02'
        fun hc ↦ h02 hc.symm)⟩

/-! #### Computable Concrete Model Isomorphisms and Component-Swap Symmetries -/

private lemma sideG4_22_swap_adj (a a' : Fin 4) :
    sideG4_22.Adj (Equiv.addRight 1 a) (Equiv.addRight 1 a') ↔ sideG4_22.Adj a a' := by
  revert a a'; decide

private lemma sideC4_22_swap (a : Fin 4) :
    sideC4_22 (Equiv.addRight 1 a) = Equiv.swap 0 1 (sideC4_22 a) := by revert a; decide

private lemma sideG4_211_neg_adj (a a' : Fin 4) :
    sideG4_211.Adj (Equiv.neg (Fin 4) a) (Equiv.neg (Fin 4) a') ↔ sideG4_211.Adj a a' := by
  revert a a'; decide

private lemma sideC4_211_neg (a : Fin 4) :
    sideC4_211 (Equiv.neg (Fin 4) a) = Equiv.swap 1 2 (sideC4_211 a) := by revert a; decide

private lemma outcome_swap22L {r₂ k₂ : ℕ} {G₂ : SimpleGraph (Fin r₂)} {c₂ : Fin r₂ → Fin k₂}
    {n : ℕ} {E : Fin 2 → Fin k₂ → Bool}
    (h : SatisfiesCutOutcome n
      (bipartiteBlockGraph sideG4_22 sideC4_22 G₂ c₂ (fun i j ↦ E (Equiv.swap 0 1 i) j))) :
    SatisfiesCutOutcome n (bipartiteBlockGraph sideG4_22 sideC4_22 G₂ c₂ E) :=
  iso_satisfiesCutOutcome (bipartiteBlockPermIso sideG4_22 sideC4_22 G₂ c₂ E
    (Equiv.addRight 1) (Equiv.swap 0 1) (.refl _) (.refl _)
    sideG4_22_swap_adj sideC4_22_swap (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)) h

private lemma outcome_swap22R {r₁ k₁ : ℕ} {G₁ : SimpleGraph (Fin r₁)} {c₁ : Fin r₁ → Fin k₁}
    {n : ℕ} {E : Fin k₁ → Fin 2 → Bool}
    (h : SatisfiesCutOutcome n
      (bipartiteBlockGraph G₁ c₁ sideG4_22 sideC4_22 (fun i j ↦ E i (Equiv.swap 0 1 j)))) :
    SatisfiesCutOutcome n (bipartiteBlockGraph G₁ c₁ sideG4_22 sideC4_22 E) :=
  iso_satisfiesCutOutcome (bipartiteBlockPermIso G₁ c₁ sideG4_22 sideC4_22 E
    (.refl _) (.refl _) (Equiv.addRight 1) (Equiv.swap 0 1)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) sideG4_22_swap_adj sideC4_22_swap) h

private lemma outcome_swap211L {r₂ k₂ : ℕ} {G₂ : SimpleGraph (Fin r₂)} {c₂ : Fin r₂ → Fin k₂}
    {n : ℕ} {E : Fin 3 → Fin k₂ → Bool}
    (h : SatisfiesCutOutcome n
      (bipartiteBlockGraph sideG4_211 sideC4_211 G₂ c₂ (fun i j ↦ E (Equiv.swap 1 2 i) j))) :
    SatisfiesCutOutcome n (bipartiteBlockGraph sideG4_211 sideC4_211 G₂ c₂ E) :=
  iso_satisfiesCutOutcome (bipartiteBlockPermIso sideG4_211 sideC4_211 G₂ c₂ E
    (Equiv.neg _) (Equiv.swap 1 2) (.refl _) (.refl _)
    sideG4_211_neg_adj sideC4_211_neg (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)) h

private lemma outcome_swap211R {r₁ k₁ : ℕ} {G₁ : SimpleGraph (Fin r₁)} {c₁ : Fin r₁ → Fin k₁}
    {n : ℕ} {E : Fin k₁ → Fin 3 → Bool}
    (h : SatisfiesCutOutcome n
      (bipartiteBlockGraph G₁ c₁ sideG4_211 sideC4_211 (fun i j ↦ E i (Equiv.swap 1 2 j)))) :
    SatisfiesCutOutcome n (bipartiteBlockGraph G₁ c₁ sideG4_211 sideC4_211 E) :=
  iso_satisfiesCutOutcome (bipartiteBlockPermIso G₁ c₁ sideG4_211 sideC4_211 E
    (.refl _) (.refl _) (Equiv.neg _) (Equiv.swap 1 2)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl) sideG4_211_neg_adj sideC4_211_neg) h

private lemma outcome_perm111L {r₂ k₂ : ℕ} {G₂ : SimpleGraph (Fin r₂)} {c₂ : Fin r₂ → Fin k₂}
    {n : ℕ} {E : Fin 3 → Fin k₂ → Bool} (σ : Equiv.Perm (Fin 3))
    (h : SatisfiesCutOutcome n
      (bipartiteBlockGraph sideG3_111 sideC3_111 G₂ c₂ (fun i j ↦ E (σ i) j))) :
    SatisfiesCutOutcome n (bipartiteBlockGraph sideG3_111 sideC3_111 G₂ c₂ E) :=
  iso_satisfiesCutOutcome (bipartiteBlockPermIso sideG3_111 sideC3_111 G₂ c₂ E
    σ σ (.refl _) (.refl _)
    (fun a a' ↦ by rw [sideG3_111_eq_bot]; simp) (fun _ ↦ rfl)
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)) h

private lemma outcome_perm111R {r₁ k₁ : ℕ} {G₁ : SimpleGraph (Fin r₁)} {c₁ : Fin r₁ → Fin k₁}
    {n : ℕ} {E : Fin k₁ → Fin 3 → Bool} (σ : Equiv.Perm (Fin 3))
    (h : SatisfiesCutOutcome n
      (bipartiteBlockGraph G₁ c₁ sideG3_111 sideC3_111 (fun i j ↦ E i (σ j)))) :
    SatisfiesCutOutcome n (bipartiteBlockGraph G₁ c₁ sideG3_111 sideC3_111 E) :=
  iso_satisfiesCutOutcome (bipartiteBlockPermIso G₁ c₁ sideG3_111 sideC3_111 E
    (.refl _) (.refl _) σ σ
    (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
    (fun b b' ↦ by rw [sideG3_111_eq_bot]; simp) (fun _ ↦ rfl)) h

private lemma outcome_model_join44 : SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22
    sideC4_22 sideG4_22 sideC4_22 ![![true, true], ![true, true]]) :=
  Or.inr <| Or.inr <| Or.inl ⟨isoCycleComplJoinTwo (by decide)⟩

private lemma outcome_model_H44a : SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22
    sideC4_22 sideG4_22 sideC4_22 ![![true, false], ![true, true]]) :=
  Or.inr <| Or.inl <| Or.inl
    ⟨isoFinOfSumElim ![0, 4, 1, 5] ![2, 6, 3, 7] rfl (by decide) (by decide)⟩

private lemma outcome_model_H44b : SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22
    sideC4_22 sideG4_211 sideC4_211 ![![true, true, false], ![true, false, true]]) :=
  Or.inr <| Or.inl <| Or.inr <| Or.inl
    ⟨isoFinOfSumElim ![0, 4, 1, 5] ![2, 6, 3, 7] rfl (by decide) (by decide)⟩

private lemma outcome_model_H44c : SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_211
    sideC4_211 sideG4_211 sideC4_211
    ![![true, true, false], ![true, false, true], ![false, true, false]]) :=
  Or.inr <| Or.inl <| Or.inr <| Or.inr <| Or.inl
    ⟨isoFinOfSumElim ![0, 6, 1, 5] ![2, 4, 3, 7] rfl (by decide) (by decide)⟩

private lemma outcome_model_join43 : SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_22
    sideC4_22 sideG3_111 sideC3_111 ![![true, true, true], ![true, true, true]]) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨isoCycleComplJoinTwo (by decide)⟩

private lemma outcome_model_H43a : SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_22
    sideC4_22 sideG3_111 sideC3_111 ![![true, true, true], ![true, true, false]]) :=
  Or.inr <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨isoFinOfSumElim ![1, 5, 2, 6] ![3, 4, 0] rfl (by decide) (by decide)⟩

private lemma outcome_model_H43b : SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_22
    sideC4_22 sideG3_111 sideC3_111 ![![true, true, true], ![true, false, false]]) :=
  Or.inr <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨isoFinOfSumElim ![3, 0, 4, 1] ![2, 5, 6] rfl (by decide) (by decide)⟩

private lemma outcome_model_H43c : SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_211
    sideC4_211 sideG3_111 sideC3_111
    ![![true, true, true], ![true, true, false], ![false, false, true]]) :=
  Or.inr <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨isoFinOfSumElim ![2, 6, 3, 0] ![4, 5, 1] rfl (by decide) (by decide)⟩

private lemma outcome_model_H43d : SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_211
    sideC4_211 sideG3_111 sideC3_111
    ![![true, true, true], ![false, true, false], ![false, false, true]]) :=
  Or.inr <| Or.inl <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl
    ⟨isoFinOfSumElim ![1, 5, 2, 6] ![0, 3, 4] rfl (by decide) (by decide)⟩

private lemma outcome_model_C6 : SatisfiesCutOutcome 6 (bipartiteBlockGraph sideG3_111
    sideC3_111 sideG3_111 sideC3_111
    ![![false, true, true], ![true, false, true], ![true, true, false]]) :=
  Or.inl ⟨⟨3, rfl⟩, ⟨isoFinOfSumElim ![0, 4, 2] ![3, 1, 5] rfl (by decide) (by decide)⟩⟩

private lemma outcome_model_join33 : SatisfiesCutOutcome 6 (bipartiteBlockGraph sideG3_111
    sideC3_111 sideG3_111 sideC3_111
    ![![true, true, true], ![true, true, true], ![true, true, true]]) :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨isoCycleComplJoinTwo (by decide)⟩

private lemma outcome_model_H33 (b12 b10 b20 : Bool) : SatisfiesCutOutcome 6
    (bipartiteBlockGraph sideG3_111 sideC3_111 sideG3_111 sideC3_111
      ![![true, true, true], ![b10, true, b12], ![b20, true, false]]) := by
  refine Or.inr (Or.inl ?_); dsimp [IsDisconnectedExceptional]
  cases b12 <;> cases b10 <;> cases b20
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨isoFinOfSumElim ![4, 0, 3] ![1, 5, 2] rfl (by decide) (by decide)⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![4, 0, 3] ![2, 5, 1] rfl (by decide) (by decide)⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![4, 3, 0] ![2, 5, 1] rfl (by decide) (by decide)⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![4, 0, 1] ![2, 3, 5] rfl (by decide) (by decide)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![4, 3, 0] ![1, 5, 2] rfl (by decide) (by decide)⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![0, 2, 4] ![5, 3, 1] rfl (by decide) (by decide)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![2, 3, 5] ![0, 4, 1] rfl (by decide) (by decide)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨isoFinOfSumElim ![2, 4, 0] ![1, 5, 3] rfl (by decide) (by decide)⟩)))))))

/-! #### Signature Case Claims -/

private lemma claim_22_22 {G₀ : SimpleGraph (Fin 4 ⊕ Fin 4)} (h : IsSplitTwoRegular 4 4 G₀)
    (h₁ : G₀.comap Sum.inl = sideG4_22) (h₂ : G₀.comap Sum.inr = sideG4_22) :
    SatisfiesCutOutcome 8 G₀ := by
  obtain ⟨E, rfl, _, hcol, hmmL, _⟩ :=
    bipartiteBlock_properties h isSideBlock_4_22 h₁ isSideBlock_4_22 h₂
  suffices ∀ E' : Fin 2 → Fin 2 → Bool,
      E' 0 0 = true → E' 1 0 = true → (∃ i, E' i 1 = true) →
      SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22 sideC4_22 sideG4_22 sideC4_22 E') by
    obtain ⟨j₀, hj₀0, hj₀1⟩ := (hmmL 0 1 (by decide)).mp (by decide)
    fin_cases j₀
    · exact this E hj₀0 hj₀1 (hcol 1)
    · refine outcome_swap22R (this _ hj₀0 hj₀1 ?_)
      obtain ⟨i, hi⟩ := hcol 0; exact ⟨i, hi⟩
  intro E' h00 h10 ⟨i₀, hi₀⟩
  suffices ∀ E'' : Fin 2 → Fin 2 → Bool, E'' 0 0 = true → E'' 1 0 = true → E'' 1 1 = true →
      SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22 sideC4_22 sideG4_22 sideC4_22 E'') by
    fin_cases i₀
    · exact outcome_swap22L (this _ h10 h00 hi₀)
    · exact this E' h00 h10 hi₀
  intro E'' ha hb hc
  cases hd : E'' 0 1
  · convert outcome_model_H44a using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · convert outcome_model_join44 using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

private lemma claim_22_211 {G₀ : SimpleGraph (Fin 4 ⊕ Fin 4)} (h : IsSplitTwoRegular 4 4 G₀)
    (h₁ : G₀.comap Sum.inl = sideG4_22) (h₂ : G₀.comap Sum.inr = sideG4_211) :
    SatisfiesCutOutcome 8 G₀ := by
  obtain ⟨E, rfl, _, hcol, _, hmmR⟩ :=
    bipartiteBlock_properties h isSideBlock_4_22 h₁ isSideBlock_4_211 h₂
  have hno : ∀ i : Fin 2, ¬(E i 1 = true ∧ E i 2 = true) := fun i ⟨ha, hb⟩ ↦
    (by decide : ¬(cycleGraph 4).Adj (sideRep4_211 1) (sideRep4_211 2))
      ((hmmR 1 2 (by decide)).mpr ⟨i, ha, hb⟩)
  have hmm01 : ∃ i, E i 0 = true ∧ E i 1 = true := (hmmR 0 1 (by decide)).mp (by decide)
  have hmm02 : ∃ i, E i 0 = true ∧ E i 2 = true := (hmmR 0 2 (by decide)).mp (by decide)
  suffices ∀ E₁ : Fin 2 → Fin 3 → Bool, E₁ 0 0 = true →
      (∀ j, ∃ i, E₁ i j = true) → (∀ i, ¬(E₁ i 1 = true ∧ E₁ i 2 = true)) →
      (∃ i, E₁ i 0 = true ∧ E₁ i 1 = true) → (∃ i, E₁ i 0 = true ∧ E₁ i 2 = true) →
      SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22 sideC4_22 sideG4_211 sideC4_211 E₁) by
    obtain ⟨i₀, hi₀⟩ := hcol 0
    fin_cases i₀
    · exact this E hi₀ hcol hno hmm01 hmm02
    · exact outcome_swap22L (this _ hi₀
        (fun j ↦ let ⟨i, hi⟩ := hcol j; ⟨Equiv.swap 0 1 i, by simpa using hi⟩) (fun i ↦ hno _)
        (let ⟨i, ha, hb⟩ := hmm01; ⟨Equiv.swap 0 1 i, by simpa using ha, by simpa using hb⟩)
        (let ⟨i, ha, hb⟩ := hmm02; ⟨Equiv.swap 0 1 i, by simpa using ha, by simpa using hb⟩))
  intro E₁ h00 hcol₁ hno₁ hm1 hm2
  suffices ∀ E₂ : Fin 2 → Fin 3 → Bool, E₂ 0 0 = true → E₂ 0 2 = false →
      (∃ i, E₂ i 1 = true) → (∀ i, ¬(E₂ i 1 = true ∧ E₂ i 2 = true)) →
      (∃ i, E₂ i 0 = true ∧ E₂ i 2 = true) →
      SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_22 sideC4_22 sideG4_211 sideC4_211 E₂) by
    cases h02 : E₁ 0 2
    · exact this E₁ h00 h02 (hcol₁ 1) hno₁ hm2
    · exact outcome_swap211R (this _ h00 (Bool.eq_false_iff.mpr fun h01 ↦ hno₁ 0 ⟨h01, h02⟩)
        (hcol₁ 2) (fun i ⟨ha, hb⟩ ↦ hno₁ i ⟨hb, ha⟩) hm1)
  intro E₂ h00 h02 ⟨ic, hic⟩ hno₂ ⟨im, him0, him2⟩
  have him_eq : im = 1 := by fin_cases im <;> [simp [h02] at him2; rfl]
  subst him_eq
  have h11 : E₂ 1 1 = false := Bool.eq_false_iff.mpr fun h11' ↦ hno₂ 1 ⟨h11', him2⟩
  have h01 : E₂ 0 1 = true := by fin_cases ic <;> [exact hic; simp [h11] at hic]
  convert outcome_model_H44b using 2
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, him0, h11, him2]

private def Valid211Matrix (E : Fin 3 → Fin 3 → Bool) : Prop :=
  (∀ i, ¬(E i 1 = true ∧ E i 2 = true)) ∧ (∀ j, ¬(E 1 j = true ∧ E 2 j = true)) ∧
    (∃ j, E 0 j = true ∧ E 1 j = true) ∧ (∃ j, E 0 j = true ∧ E 2 j = true) ∧
    (∃ i, E i 0 = true ∧ E i 1 = true) ∧ (∃ i, E i 0 = true ∧ E i 2 = true)

private lemma claim_211_211 {G₀ : SimpleGraph (Fin 4 ⊕ Fin 4)} (h : IsSplitTwoRegular 4 4 G₀)
    (h₁ : G₀.comap Sum.inl = sideG4_211) (h₂ : G₀.comap Sum.inr = sideG4_211) :
    SatisfiesCutOutcome 8 G₀ := by
  obtain ⟨E, rfl, _, _, hmmL, hmmR⟩ :=
    bipartiteBlock_properties h isSideBlock_4_211 h₁ isSideBlock_4_211 h₂
  have hval : Valid211Matrix E :=
    ⟨fun i ⟨ha, hb⟩ ↦ (by decide : ¬(cycleGraph 4).Adj (sideRep4_211 1) (sideRep4_211 2))
        ((hmmR 1 2 (by decide)).mpr ⟨i, ha, hb⟩),
     fun j ⟨ha, hb⟩ ↦ (by decide : ¬(cycleGraph 4).Adj (sideRep4_211 1) (sideRep4_211 2))
        ((hmmL 1 2 (by decide)).mpr ⟨j, ha, hb⟩),
     (hmmL 0 1 (by decide)).mp (by decide), (hmmL 0 2 (by decide)).mp (by decide),
     (hmmR 0 1 (by decide)).mp (by decide), (hmmR 0 2 (by decide)).mp (by decide)⟩
  suffices ∀ E₁ : Fin 3 → Fin 3 → Bool, E₁ 0 2 = false → Valid211Matrix E₁ →
      SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_211 sideC4_211 sideG4_211 sideC4_211 E₁) by
    cases h02 : E 0 2
    · exact this E h02 hval
    · obtain ⟨hnoR, hnoL, hmL1, hmL2, hmR1, hmR2⟩ := hval
      exact outcome_swap211R (this _ (Bool.eq_false_iff.mpr fun h01 ↦ hnoR 0 ⟨h01, h02⟩)
        ⟨fun i ⟨ha, hb⟩ ↦ hnoR i ⟨hb, ha⟩, fun _ ↦ hnoL _,
         let ⟨j, ha, hb⟩ := hmL1; ⟨Equiv.swap 1 2 j, by simpa using ha, by simpa using hb⟩,
         let ⟨j, ha, hb⟩ := hmL2; ⟨Equiv.swap 1 2 j, by simpa using ha, by simpa using hb⟩,
         hmR2, hmR1⟩)
  intro E₁ h02 hv₁
  suffices ∀ E₂ : Fin 3 → Fin 3 → Bool, E₂ 0 2 = false → E₂ 2 0 = false → Valid211Matrix E₂ →
      SatisfiesCutOutcome 8 (bipartiteBlockGraph sideG4_211 sideC4_211 sideG4_211 sideC4_211 E₂) by
    cases h20 : E₁ 2 0
    · exact this E₁ h02 h20 hv₁
    · obtain ⟨hnoR, hnoL, hmL1, hmL2, hmR1, hmR2⟩ := hv₁
      exact outcome_swap211L (this _ h02 (Bool.eq_false_iff.mpr fun h10 ↦ hnoL 0 ⟨h10, h20⟩)
        ⟨fun _ ↦ hnoR _, fun j ⟨ha, hb⟩ ↦ hnoL j ⟨hb, ha⟩, hmL2, hmL1,
         let ⟨i, ha, hb⟩ := hmR1; ⟨Equiv.swap 1 2 i, by simpa using ha, by simpa using hb⟩,
         let ⟨i, ha, hb⟩ := hmR2; ⟨Equiv.swap 1 2 i, by simpa using ha, by simpa using hb⟩⟩)
  rintro E₂ h02 h20 ⟨hnoR₂, hnoL₂, hmL1₂, hmL2₂, hmR1₂, hmR2₂⟩
  have h01 : E₂ 0 1 = true := by
    by_contra hn01; have hf : E₂ 0 1 = false := Bool.eq_false_iff.mpr hn01
    obtain ⟨j₁, ha1, hb1⟩ := hmL1₂; obtain ⟨j₂, ha2, hb2⟩ := hmL2₂
    have hj₁ : j₁ = 0 := by fin_cases j₁ <;> [rfl; simp [hf] at ha1; simp [h02] at ha1]
    have hj₂ : j₂ = 0 := by fin_cases j₂ <;> [rfl; simp [hf] at ha2; simp [h02] at ha2]
    subst hj₁; subst hj₂; exact hnoL₂ 0 ⟨hb1, hb2⟩
  have h10 : E₂ 1 0 = true := by
    by_contra hn10; have hf : E₂ 1 0 = false := Bool.eq_false_iff.mpr hn10
    obtain ⟨i₁, ha1, hb1⟩ := hmR1₂; obtain ⟨i₂, ha2, hb2⟩ := hmR2₂
    have hi₁ : i₁ = 0 := by fin_cases i₁ <;> [rfl; simp [hf] at ha1; simp [h20] at ha1]
    have hi₂ : i₂ = 0 := by fin_cases i₂ <;> [rfl; simp [hf] at ha2; simp [h20] at ha2]
    subst hi₁; subst hi₂; exact hnoR₂ 0 ⟨hb1, hb2⟩
  obtain ⟨i₃, hi₃0, hi₃2⟩ := hmR2₂
  have hi₃ : i₃ = 1 := by fin_cases i₃ <;> [simp [h02] at hi₃2; rfl; simp [h20] at hi₃0]
  subst hi₃
  obtain ⟨j₃, hj₃0, hj₃2⟩ := hmL2₂
  have hj₃ : j₃ = 1 := by fin_cases j₃ <;> [simp [h20] at hj₃2; rfl; simp [h02] at hj₃0]
  subst hj₃
  have h11 : E₂ 1 1 = false := Bool.eq_false_iff.mpr fun hc ↦ hnoR₂ 1 ⟨hc, hi₃2⟩
  have h22 : E₂ 2 2 = false := Bool.eq_false_iff.mpr fun hc ↦ hnoR₂ 2 ⟨hj₃2, hc⟩
  obtain ⟨j₄, hj₄0, hj₄1⟩ := hmL1₂
  have hj₄ : j₄ = 0 := by fin_cases j₄ <;> [rfl; simp [h11] at hj₄1; simp [h02] at hj₄0]
  subst hj₄
  convert outcome_model_H44c using 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hj₄0, h01, h02, h10, h11, hi₃2, h20, hj₃2, h22]

private lemma claim_22_111 {G₀ : SimpleGraph (Fin 4 ⊕ Fin 3)} (h : IsSplitTwoRegular 4 3 G₀)
    (h₁ : G₀.comap Sum.inl = sideG4_22) (h₂ : G₀.comap Sum.inr = sideG3_111) :
    SatisfiesCutOutcome 7 G₀ := by
  obtain ⟨E, rfl, hrow, _, _, hmmR⟩ :=
    bipartiteBlock_properties h isSideBlock_4_22 h₁ isSideBlock_3_111 h₂
  obtain ⟨i₀₁, h01a, h01b⟩ := (hmmR 0 1 (by decide)).mp (by decide)
  obtain ⟨i₁₂, h12a, h12b⟩ := (hmmR 1 2 (by decide)).mp (by decide)
  obtain ⟨i₀₂, h02a, h02b⟩ := (hmmR 0 2 (by decide)).mp (by decide)
  have hall_row : ∃ ip : Fin 2, ∀ j : Fin 3, E ip j = true :=
    ⟨if i₀₁.val + i₁₂.val + i₀₂.val ≤ 1 then 0 else 1, fun j ↦ by
      fin_cases i₀₁ <;> fin_cases i₁₂ <;> fin_cases i₀₂ <;> fin_cases j <;> simp_all⟩
  suffices ∀ E₁ : Fin 2 → Fin 3 → Bool, (∀ j, E₁ 0 j = true) → (∃ j, E₁ 1 j = true) →
      SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_22 sideC4_22 sideG3_111 sideC3_111 E₁) by
    obtain ⟨ip, hip⟩ := hall_row
    fin_cases ip
    · exact this E hip (hrow 1)
    · exact outcome_swap22L (this _ hip (hrow 0))
  intro E₁ h0 ⟨j₀, hj₀⟩
  suffices ∀ E₂ : Fin 2 → Fin 3 → Bool, (∀ j, E₂ 0 j = true) → E₂ 1 0 = true →
      SatisfiesCutOutcome 7 (bipartiteBlockGraph sideG4_22 sideC4_22 sideG3_111 sideC3_111 E₂) from
    outcome_perm111R (Equiv.swap j₀ 0) (this _ (fun _ ↦ h0 _) (by simpa using hj₀))
  intro E₂ hE₂0 h10
  cases h11 : E₂ 1 1 <;> cases h12 : E₂ 1 2
  · convert outcome_model_H43b using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hE₂0, h10, h11, h12]
  · refine outcome_perm111R (Equiv.swap 1 2) ?_
    convert outcome_model_H43a using 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hE₂0, h10, h11, h12, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
  · convert outcome_model_H43a using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hE₂0, h10, h11, h12]
  · convert outcome_model_join43 using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hE₂0, h10, h11, h12]

private lemma claim_211_111 {G₀ : SimpleGraph (Fin 4 ⊕ Fin 3)} (h : IsSplitTwoRegular 4 3 G₀)
    (h₁ : G₀.comap Sum.inl = sideG4_211) (h₂ : G₀.comap Sum.inr = sideG3_111) :
    SatisfiesCutOutcome 7 G₀ := by
  obtain ⟨E, rfl, hrow, _, hmmL, hmmR⟩ :=
    bipartiteBlock_properties h isSideBlock_4_211 h₁ isSideBlock_3_111 h₂
  have hnoL : ∀ j : Fin 3, ¬(E 1 j = true ∧ E 2 j = true) := fun j ⟨ha, hb⟩ ↦
    (by decide : ¬(cycleGraph 4).Adj (sideRep4_211 1) (sideRep4_211 2))
      ((hmmL 1 2 (by decide)).mpr ⟨j, ha, hb⟩)
  have hmmR' : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∃ i : Fin 3, E i k₁ = true ∧ E i k₂ = true :=
    fun k₁ k₂ hne ↦ (hmmR k₁ k₂ hne).mp (by rw [cycleGraph_three_eq_top, top_adj]; exact hne)
  obtain ⟨j₁, hj₁⟩ := hrow 1; obtain ⟨j₂, hj₂⟩ := hrow 2
  have hj_ne : j₁ ≠ j₂ := fun heq ↦ hnoL j₂ ⟨heq ▸ hj₁, hj₂⟩
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 1 = j₁ ∧ σ 2 = j₂ := by
    fin_cases j₁ <;> fin_cases j₂
    · exact False.elim (hj_ne rfl)
    · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 0 1), by decide, by decide⟩
    · exact ⟨Equiv.swap 0 1, by decide, by decide⟩
    · exact ⟨Equiv.swap 0 2, by decide, by decide⟩
    · exact False.elim (hj_ne rfl)
    · exact ⟨Equiv.refl _, by decide, by decide⟩
    · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
    · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
    · exact False.elim (hj_ne rfl)
  refine outcome_perm111R σ ?_
  suffices ∀ E₁ : Fin 3 → Fin 3 → Bool, E₁ 1 1 = true → E₁ 2 2 = true →
      (∀ j : Fin 3, ¬(E₁ 1 j = true ∧ E₁ 2 j = true)) →
      (∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → ∃ i : Fin 3, E₁ i k₁ = true ∧ E₁ i k₂ = true) →
      SatisfiesCutOutcome 7
        (bipartiteBlockGraph sideG4_211 sideC4_211 sideG3_111 sideC3_111 E₁) from
    this _ (by simpa [hσ1] using hj₁) (by simpa [hσ2] using hj₂)
      (fun j ↦ hnoL (σ j)) (fun k₁ k₂ hne ↦ hmmR' (σ k₁) (σ k₂) (σ.injective.ne hne))
  intro E₁ h11 h22 hno₁ hm₁
  have h21 : E₁ 2 1 = false := Bool.eq_false_iff.mpr fun hc ↦ hno₁ 1 ⟨h11, hc⟩
  have h12 : E₁ 1 2 = false := Bool.eq_false_iff.mpr fun hc ↦ hno₁ 2 ⟨hc, h22⟩
  obtain ⟨i₁₂, h01, h02⟩ := hm₁ 1 2 (by decide)
  have hi₁₂ : i₁₂ = 0 := by fin_cases i₁₂ <;> [rfl; simp [h12] at h02; simp [h21] at h01]
  subst hi₁₂
  have h00 : E₁ 0 0 = true := by
    by_contra hn00; have hf : E₁ 0 0 = false := Bool.eq_false_iff.mpr hn00
    obtain ⟨ia, ha0, ha1⟩ := hm₁ 0 1 (by decide); obtain ⟨ib, hb0, hb2⟩ := hm₁ 0 2 (by decide)
    have hia : ia = 1 := by fin_cases ia <;> [simp [hf] at ha0; rfl; simp [h21] at ha1]
    have hib : ib = 2 := by fin_cases ib <;> [simp [hf] at hb0; simp [h12] at hb2; rfl]
    subst hia; subst hib; exact hno₁ 0 ⟨ha0, hb0⟩
  cases h20 : E₁ 2 0
  · cases h10 : E₁ 1 0
    · convert outcome_model_H43d using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    · convert outcome_model_H43c using 2
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · have h10 : E₁ 1 0 = false := Bool.eq_false_iff.mpr fun hc ↦ hno₁ 0 ⟨hc, h20⟩
    refine outcome_swap211L (outcome_perm111R (Equiv.swap 1 2) ?_)
    have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    convert outcome_model_H43c using 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hsw0, h00, h01, h02, h10, h11, h12, h20, h21, h22]

private lemma claim_111_111_row_all_true (E : Fin 3 → Fin 3 → Bool)
    (hrow0 : ∀ j : Fin 3, E 0 j = true)
    (hmmL : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ∃ j : Fin 3, E i₁ j = true ∧ E i₂ j = true) :
    SatisfiesCutOutcome 6 (bipartiteBlockGraph sideG3_111 sideC3_111 sideG3_111 sideC3_111 E) := by
  by_cases hall : ∀ i j : Fin 3, E i j = true
  · convert outcome_model_join33 using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hall]
  · push Not at hall
    obtain ⟨i₁, j₁, hij₁⟩ := hall
    have hi₁_ne0 : i₁ ≠ 0 := fun heq ↦ hij₁ (heq ▸ hrow0 j₁)
    have hf₁ : E i₁ j₁ = false := Bool.eq_false_iff.mpr hij₁
    let σL : Equiv.Perm (Fin 3) := Equiv.swap i₁ 2
    let σR₁ : Equiv.Perm (Fin 3) := Equiv.swap j₁ 2
    refine outcome_perm111L σL (outcome_perm111R σR₁ ?_)
    have hσL0 : σL 0 = 0 := Equiv.swap_apply_of_ne_of_ne hi₁_ne0.symm (by decide)
    obtain ⟨jm, hj1, hj2⟩ := hmmL (σL 1) (σL 2) (σL.injective.ne (by decide))
    obtain ⟨j', hj'_eq⟩ : ∃ j' : Fin 3, σR₁.symm jm = j' := ⟨_, rfl⟩
    suffices ∀ E₁ : Fin 3 → Fin 3 → Bool,
        (∀ j, E₁ 0 j = true) → E₁ 2 2 = false → E₁ 1 j' = true → E₁ 2 j' = true →
        SatisfiesCutOutcome 6
          (bipartiteBlockGraph sideG3_111 sideC3_111 sideG3_111 sideC3_111 E₁) by
      refine this _ (fun j ↦ by simp [hσL0, hrow0]) (by simpa [σL, σR₁] using hf₁) ?_ ?_
      · rw [← hj'_eq]; simpa using hj1
      · rw [← hj'_eq]; simpa using hj2
    intro E₁ hE₁_0 hE₁_22 hj'1 hj'2
    have hj'_ne2 : j' ≠ 2 := fun heq ↦ by rw [heq, hE₁_22] at hj'2; cases hj'2
    suffices ∀ E₂ : Fin 3 → Fin 3 → Bool,
        (∀ j, E₂ 0 j = true) → E₂ 2 2 = false → E₂ 1 1 = true → E₂ 2 1 = true →
        SatisfiesCutOutcome 6
          (bipartiteBlockGraph sideG3_111 sideC3_111 sideG3_111 sideC3_111 E₂) by
      fin_cases j'
      · exact outcome_perm111R (Equiv.swap 0 1)
          (this _ (fun _ ↦ hE₁_0 _)
            (by simpa [show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide] using hE₁_22)
            (by simpa using hj'1) (by simpa using hj'2))
      · exact this E₁ hE₁_0 hE₁_22 hj'1 hj'2
      · exact False.elim (hj'_ne2 rfl)
    intro E₂ h0 h22 h11 h21
    convert outcome_model_H33 (E₂ 1 2) (E₂ 1 0) (E₂ 2 0) using 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h22, h11, h21]

private lemma claim_111_111 {G₀ : SimpleGraph (Fin 3 ⊕ Fin 3)} (h : IsSplitTwoRegular 3 3 G₀)
    (h₁ : G₀.comap Sum.inl = sideG3_111) (h₂ : G₀.comap Sum.inr = sideG3_111) :
    SatisfiesCutOutcome 6 G₀ := by
  obtain ⟨E, rfl, hrow, _, hmmL_raw, hmmR_raw⟩ :=
    bipartiteBlock_properties h isSideBlock_3_111 h₁ isSideBlock_3_111 h₂
  have hmmL : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ → ∃ j : Fin 3, E i₁ j = true ∧ E i₂ j = true :=
    fun i₁ i₂ hne ↦ (hmmL_raw i₁ i₂ hne).mp (by rw [cycleGraph_three_eq_top, top_adj]; exact hne)
  have hmmR : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ → ∃ i : Fin 3, E i j₁ = true ∧ E i j₂ = true :=
    fun j₁ j₂ hne ↦ (hmmR_raw j₁ j₂ hne).mp (by rw [cycleGraph_three_eq_top, top_adj]; exact hne)
  by_cases hexR : ∃ i₀ : Fin 3, ∀ j : Fin 3, E i₀ j = true
  · obtain ⟨i₀, hi₀⟩ := hexR
    refine outcome_perm111L (Equiv.swap i₀ 0) ?_
    exact claim_111_111_row_all_true _ (fun j ↦ by simpa using hi₀ j)
      (fun i₁ i₂ hne ↦ hmmL _ _ ((Equiv.swap i₀ 0).injective.ne hne))
  · by_cases hexC : ∃ j₀ : Fin 3, ∀ i : Fin 3, E i j₀ = true
    · obtain ⟨j₀, hj₀⟩ := hexC
      let σ : Equiv.Perm (Fin 3) := Equiv.swap j₀ 0
      let E' : Fin 3 → Fin 3 → Bool := fun i j ↦ E j (σ i)
      have hiso : bipartiteBlockGraph sideG3_111 sideC3_111 sideG3_111 sideC3_111 E' ≃g
          bipartiteBlockGraph sideG3_111 sideC3_111 sideG3_111 sideC3_111 E :=
        { toEquiv := (σ.sumCongr (.refl _)).trans (Equiv.sumComm (Fin 3) (Fin 3))
          map_rel_iff' := by
            rintro (a | b) (a' | b') <;> simp [bipartiteBlockGraph, sideG3_111_eq_bot, E'] }
      exact iso_satisfiesCutOutcome hiso (claim_111_111_row_all_true E'
        (fun j ↦ by simpa [E', σ] using hj₀ j)
        (fun i₁ i₂ hne ↦ hmmR _ _ (σ.injective.ne hne)))
    · push Not at hexR hexC
      have huniq_false : ∀ i : Fin 3, ∃! j : Fin 3, E i j = false := by
        intro i
        obtain ⟨j₀, hj₀⟩ := hexR i
        refine ⟨j₀, Bool.eq_false_iff.mpr hj₀, fun j₁ hj₁ ↦ by_contra fun hne ↦ ?_⟩
        obtain ⟨j₂, hj₂⟩ := hrow i
        have honly : ∀ j : Fin 3, E i j = true → j = j₂ := by
          intro j hj
          have hj₀f : E i j₀ = false := Bool.eq_false_iff.mpr hj₀
          fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> fin_cases j <;> simp_all
        obtain ⟨k₀, hk₀⟩ := hexC j₂
        have hk₀_ne : k₀ ≠ i := fun heq ↦ hk₀ (heq ▸ hj₂)
        obtain ⟨jm, hjm_i, hjm_k⟩ := hmmL i k₀ hk₀_ne.symm
        exact hk₀ (honly jm hjm_i ▸ hjm_k)
      classical
      choose g hg_false hg_uniq using huniq_false
      have hg_surj : Function.Surjective g := fun j ↦
        let ⟨i, hi⟩ := hexC j; ⟨i, (hg_uniq i j (Bool.eq_false_iff.mpr hi)).symm⟩
      let σg : Equiv.Perm (Fin 3) :=
        Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg_surj, hg_surj⟩
      refine outcome_perm111R σg ?_
      convert outcome_model_C6 using 2
      ext i j
      have hiff_false : E i (σg j) = false ↔ j = i :=
        ⟨fun hf ↦ σg.injective (hg_uniq i (g j) hf), fun heq ↦ heq ▸ hg_false i⟩
      have htrue_of_ne : j ≠ i → E i (σg j) = true := fun hne ↦
        Bool.eq_true_of_not_eq_false (fun hf ↦ hne (hiff_false.mp hf))
      fin_cases i <;> fin_cases j
      all_goals first | exact hiff_false.mpr rfl | exact htrue_of_ne (by decide)

/-! ### 4. Main Disconnected-Metamour Classifications and $K_{3,3}$ Counterexample -/

private lemma outcome_swap_sides {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : SatisfiesCutOutcome (r₂ + r₁) (G₀.comap (Equiv.sumComm (Fin r₂) (Fin r₁)))) :
    SatisfiesCutOutcome (r₁ + r₂) G₀ :=
  Nat.add_comm r₂ r₁ ▸ iso_satisfiesCutOutcome (comapIso G₀ (Equiv.sumComm (Fin r₂) (Fin r₁))) h

private lemma splitTwoRegular_classification {r₁ r₂ : ℕ} {G₀ : SimpleGraph (Fin r₁ ⊕ Fin r₂)}
    (h : IsSplitTwoRegular r₁ r₂ G₀) : SatisfiesCutOutcome (r₁ + r₂) G₀ := by
  classical
  by_cases hcL : G₀.comap Sum.inl = ⊥ ∧ 4 ≤ r₁
  · exact Or.inl (even_and_iso_cycleGraph_of_comap_inl_eq_bot h hcL.2 hcL.1)
  by_cases hcR : G₀.comap Sum.inr = ⊥ ∧ 4 ≤ r₂
  · exact outcome_swap_sides
      (Or.inl (even_and_iso_cycleGraph_of_comap_inl_eq_bot (isSplitTwoRegular_swap h) hcR.2 hcR.1))
  by_cases hbot₁ : G₀.comap Sum.inl = ⊥
  · have hr₁3 : r₁ = 3 := by have := h.1; have : ¬4 ≤ r₁ := fun h4 ↦ hcL ⟨hbot₁, h4⟩; omega
    subst hr₁3
    by_cases hbot₂ : G₀.comap Sum.inr = ⊥
    · have hr₂3 : r₂ = 3 := by have := h.2.1; have : ¬4 ≤ r₂ := fun h4 ↦ hcR ⟨hbot₂, h4⟩; omega
      subst hr₂3
      exact claim_111_111 h (hbot₁.trans sideG3_111_eq_bot.symm)
        (hbot₂.trans sideG3_111_eq_bot.symm)
    · obtain ⟨x₂, y₂, hxy₂⟩ : ∃ x₂ y₂ : Fin r₂, G₀.Adj (.inr x₂) (.inr y₂) := by
        by_contra hall; push Not at hall; exact hbot₂ (by ext u v; simp [hall u v])
      have hr₂4 : r₂ = 4 :=
        (eq_four_and_antipodal_of_adj_inl (isSplitTwoRegular_swap h) hxy₂).1
      subst hr₂4
      obtain ⟨G', ⟨φ'⟩, hG', hG'_r, hnorm⟩ :=
        normalize_left_four (isSplitTwoRegular_swap h) hbot₂
      have hr_eq : G'.comap Sum.inr = sideG3_111 :=
        hG'_r.trans (hbot₁.trans sideG3_111_eq_bot.symm)
      refine outcome_swap_sides (iso_satisfiesCutOutcome φ' ?_)
      rcases hnorm with hl22 | hl211
      · exact claim_22_111 hG' hl22 hr_eq
      · exact claim_211_111 hG' hl211 hr_eq
  · obtain ⟨x₁, y₁, hxy₁⟩ : ∃ x₁ y₁ : Fin r₁, G₀.Adj (.inl x₁) (.inl y₁) := by
      by_contra hall; push Not at hall; exact hbot₁ (by ext u v; simp [hall u v])
    have hr₁4 : r₁ = 4 := (eq_four_and_antipodal_of_adj_inl h hxy₁).1
    subst hr₁4
    obtain ⟨G₁', ⟨φ₁'⟩, hG₁', hG₁'_r, hnorm₁⟩ := normalize_left_four h hbot₁
    by_cases hbot₂ : G₀.comap Sum.inr = ⊥
    · have hr₂3 : r₂ = 3 := by have := h.2.1; have : ¬4 ≤ r₂ := fun h4 ↦ hcR ⟨hbot₂, h4⟩; omega
      subst hr₂3
      have hr_eq : G₁'.comap Sum.inr = sideG3_111 :=
        hG₁'_r.trans (hbot₂.trans sideG3_111_eq_bot.symm)
      refine iso_satisfiesCutOutcome φ₁' ?_
      rcases hnorm₁ with hl22 | hl211
      · exact claim_22_111 hG₁' hl22 hr_eq
      · exact claim_211_111 hG₁' hl211 hr_eq
    · obtain ⟨x₂, y₂, hxy₂⟩ : ∃ x₂ y₂ : Fin r₂, G₀.Adj (.inr x₂) (.inr y₂) := by
        by_contra hall; push Not at hall; exact hbot₂ (by ext u v; simp [hall u v])
      have hr₂4 : r₂ = 4 :=
        (eq_four_and_antipodal_of_adj_inl (isSplitTwoRegular_swap h) hxy₂).1
      subst hr₂4
      have hbot₂' : G₁'.comap Sum.inr ≠ ⊥ := hG₁'_r.symm ▸ hbot₂
      let φswap₁ := comapIso G₁' (Equiv.sumComm (Fin 4) (Fin 4))
      obtain ⟨G₂', ⟨φ₂'⟩, hG₂', hG₂'_r, hnorm₂⟩ :=
        normalize_left_four (isSplitTwoRegular_swap hG₁') hbot₂'
      refine iso_satisfiesCutOutcome (φ₂'.trans (φswap₁.trans φ₁')) ?_
      rcases hnorm₂ with hl22 | hl211 <;> rcases hnorm₁ with hr22 | hr211
      · exact claim_22_22 hG₂' hl22 (hG₂'_r.trans hr22)
      · exact claim_22_211 hG₂' hl22 (hG₂'_r.trans hr211)
      · exact outcome_swap_sides
          (claim_22_211 (isSplitTwoRegular_swap hG₂') (hG₂'_r.trans hr22) hl211)
      · exact claim_211_211 hG₂' hl211 (hG₂'_r.trans hr211)

/-- Classification of finite connected $2$-metamour-regular graphs with disconnected metamour graph
in which every metamour-respecting cut induces a disconnected subgraph: `6 ≤ Fintype.card V` and
`G` is isomorphic to an even cycle `cycleGraph (Fintype.card V)`, one of the $12$
disconnected-metamour exceptional graphs (`graphH44a..c`, `graphH43a..d`, `graphH33a..e`), or one
of the three cycle-complement joins `cycleComplJoin ![4, 4]`, `cycleComplJoin ![4, 3]`,
`cycleComplJoin ![3, 3]`. -/
theorem disconnected_metamourGraph_cut_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : ¬(metamourGraph G).Connected)
    (hcut : ∀ U : Set V, IsMetamourCut G U → ¬(G.induce U).Connected) :
    6 ≤ Fintype.card V ∧
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        (Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
          Nonempty (G ≃g graphH43a) ∨ Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨
          Nonempty (G ≃g graphH43d) ∨ Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨
          Nonempty (G ≃g graphH33c) ∨ Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e)) ∨
        (Nonempty (G ≃g cycleComplJoin ![4, 4]) ∨
          Nonempty (G ≃g cycleComplJoin ![4, 3]) ∨
          Nonempty (G ≃g cycleComplJoin ![3, 3]))) := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨r₁, r₂, G₀, hcard, ⟨ψ⟩, hG₀⟩ := exists_isSplitTwoRegular hconn hreg hM hcut
  have hout := iso_satisfiesCutOutcome ψ (splitTwoRegular_classification hG₀)
  rw [hcard] at hout
  exact ⟨six_le_card_of_disconnected_metamourGraph_two_regular hreg hM, hout⟩

/-- Two-component formulation of the disconnected-metamour $2$-regular classification: when
`metamourGraph G` has two connected components and neither induces a connected subgraph of `G`,
`G` is an even cycle, one of the $12$ disconnected-metamour exceptional graphs, or one of the
three small cycle-complement joins. -/
theorem disconnected_metamourGraph_two_components_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (h2 : Nat.card (metamourGraph G).ConnectedComponent = 2)
    (hdisc : ∀ C : (metamourGraph G).ConnectedComponent, ¬(G.induce C.supp).Connected) :
    6 ≤ Fintype.card V ∧
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        (Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
          Nonempty (G ≃g graphH43a) ∨ Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨
          Nonempty (G ≃g graphH43d) ∨ Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨
          Nonempty (G ≃g graphH33c) ∨ Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e)) ∨
        (Nonempty (G ≃g cycleComplJoin ![4, 4]) ∨
          Nonempty (G ≃g cycleComplJoin ![4, 3]) ∨
          Nonempty (G ≃g cycleComplJoin ![3, 3]))) := by
  obtain ⟨hM, hcut⟩ :=
    (two_components_and_forall_not_connected_iff_forall_isMetamourCut hconn).mp ⟨h2, hdisc⟩
  exact disconnected_metamourGraph_cut_classification hconn hreg hM hcut

private lemma metamourGraph_eq_compl_of_iso {U V : Type*} {G : SimpleGraph U}
    {H : SimpleGraph V} (φ : G ≃g H) (hH : metamourGraph H = Hᶜ) :
    metamourGraph G = Gᶜ := by
  ext x y
  rw [← (isoMetamourGraph φ).map_adj_iff, isoMetamourGraph_apply, isoMetamourGraph_apply,
    hH, compl_adj, compl_adj, φ.injective.ne_iff, φ.map_adj_iff]

/-- Classification of finite connected $2$-metamour-regular graphs with disconnected metamour graph
satisfying `metamourGraph G ≠ Gᶜ`: `6 ≤ Fintype.card V` and `G` is isomorphic either to an even
cycle `cycleGraph (Fintype.card V)` or to one of the $12$ disconnected-metamour exceptional
graphs (`graphH44a..c`, `graphH43a..d`, `graphH33a..e`). -/
theorem disconnected_metamourGraph_ne_compl_classification {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : IsMetamourRegular G 2)
    (hM : ¬(metamourGraph G).Connected) (hne : metamourGraph G ≠ Gᶜ) :
    6 ≤ Fintype.card V ∧
      ((Even (Fintype.card V) ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
        (Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
          Nonempty (G ≃g graphH43a) ∨ Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨
          Nonempty (G ≃g graphH43d) ∨ Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨
          Nonempty (G ≃g graphH33c) ∨ Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e))) := by
  have hcut := forall_isMetamourCut_not_connected_of_metamourGraph_ne_compl hconn hne
  obtain ⟨h6, hC | hEx | hJ⟩ := disconnected_metamourGraph_cut_classification hconn hreg hM hcut
  · exact ⟨h6, Or.inl hC⟩
  · exact ⟨h6, Or.inr hEx⟩
  · exfalso
    rcases hJ with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact hne (metamourGraph_eq_compl_of_iso φ
        (metamourGraph_cycleComplJoin_of_two_le (by decide) (by decide)))
    · exact hne (metamourGraph_eq_compl_of_iso φ
        (metamourGraph_cycleComplJoin_of_two_le (by decide) (by decide)))
    · exact hne (metamourGraph_eq_compl_of_iso φ
        (metamourGraph_cycleComplJoin_of_two_le (by decide) (by decide)))

private lemma sigmaSum_walk_fst_eq {ι : Type*} {F : ι → Type*} {K : ∀ i, SimpleGraph (F i)}
    {x y : Σ i, F i} (p : (sigmaSum K).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (sigmaSum_adj.mp hadj).1.trans ih

private lemma adj_cycleGraph_bang33 (i : Fin 2) (u v : Fin (![3, 3] i)) (huv : u ≠ v) :
    (cycleGraph (![3, 3] i)).Adj u v := by
  fin_cases i <;> (dsimp at u v huv ⊢; rw [cycleGraph_three_eq_top, top_adj]; exact huv)

private lemma not_adj_compl_cycleGraph_bang33 (i : Fin 2) (u v : Fin (![3, 3] i)) :
    ¬((cycleGraph (![3, 3] i))ᶜ).Adj u v := by
  rw [compl_adj]; rintro ⟨huv, hn⟩; exact hn (adj_cycleGraph_bang33 i u v huv)

/-- Explicit counterexample on $K_{3,3} = \overline{C_3} \nabla \overline{C_3}$
(`cycleComplJoin ![3, 3]`): it is connected and $2$-metamour-regular, its metamour graph is
disconnected with exactly $2$ connected components, and every metamour component and every
metamour-respecting cut induces a disconnected subgraph, yet it is isomorphic neither to
`cycleGraph 6` nor to any of the $17$ exceptional $2$-metamour-regular graphs. -/
theorem not_literal_pro_2mmr_metamour_graph_not_cn_cycleComplJoin_three_three :
    (cycleComplJoin ![3, 3]).Connected ∧
      IsMetamourRegular (cycleComplJoin ![3, 3]) 2 ∧
      Nat.card (metamourGraph (cycleComplJoin ![3, 3])).ConnectedComponent = 2 ∧
      ¬(metamourGraph (cycleComplJoin ![3, 3])).Connected ∧
      (∀ C : (metamourGraph (cycleComplJoin ![3, 3])).ConnectedComponent,
        ¬((cycleComplJoin ![3, 3]).induce C.supp).Connected) ∧
      (∀ U : Set (Σ i : Fin 2, Fin (![3, 3] i)),
        IsMetamourCut (cycleComplJoin ![3, 3]) U →
          ¬((cycleComplJoin ![3, 3]).induce U).Connected) ∧
      ¬Nonempty (cycleComplJoin ![3, 3] ≃g
        cycleGraph (Fintype.card (Σ i : Fin 2, Fin (![3, 3] i)))) ∧
      ¬IsExceptionalTwoMetamourGraph (cycleComplJoin ![3, 3]) := by
  let K33 := cycleComplJoin ![3, 3]
  have hconn : K33.Connected := connected_cycleComplJoin_of_two_le (by decide) (by decide)
  have hreg : IsMetamourRegular K33 2 := isMetamourRegular_cycleComplJoin (by decide) (by decide)
  have hMK : metamourGraph K33 = K33ᶜ :=
    metamourGraph_cycleComplJoin_of_two_le (by decide) (by decide)
  have hM_sum : metamourGraph K33 = sigmaSum fun i : Fin 2 ↦ cycleGraph (![3, 3] i) :=
    hMK.trans (compl_cycleComplJoin ![3, 3])
  have hreach : ∀ x y : Σ i : Fin 2, Fin (![3, 3] i),
      (metamourGraph K33).Reachable x y ↔ x.1 = y.1 := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    rw [hM_sum]
    refine ⟨fun ⟨p⟩ ↦ sigmaSum_walk_fst_eq p, fun hij ↦ ?_⟩
    subst hij
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable (sigmaSum_adj.mpr ⟨rfl, adj_cycleGraph_bang33 i u v huv⟩)
  let mkC : Fin 2 → (metamourGraph K33).ConnectedComponent := fun i ↦
    (metamourGraph K33).connectedComponentMk ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
  have hmkC_bij : Function.Bijective mkC :=
    ⟨fun i j hij ↦ (hreach _ _).mp (ConnectedComponent.eq.mp hij),
     fun C ↦ C.ind fun ⟨i, _⟩ ↦ ⟨i, ConnectedComponent.eq.mpr ((hreach _ _).mpr rfl)⟩⟩
  have h2 : Nat.card (metamourGraph K33).ConnectedComponent = 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective mkC hmkC_bij), Nat.card_fin]
  have hdisc : ∀ C : (metamourGraph K33).ConnectedComponent, ¬(K33.induce C.supp).Connected := by
    intro C hc
    obtain ⟨i, rfl⟩ := hmkC_bij.2 C
    let v0 : (mkC i).supp :=
      ⟨⟨i, ⟨0, by fin_cases i <;> decide⟩⟩, ((mkC i).mem_supp_iff _).mpr rfl⟩
    let v1 : (mkC i).supp :=
      ⟨⟨i, ⟨1, by fin_cases i <;> decide⟩⟩,
        ((mkC i).mem_supp_iff _).mpr (ConnectedComponent.eq.mpr ((hreach _ _).mpr rfl))⟩
    have hv_ne : v0 ≠ v1 := fun h ↦ by
      have hv01 : (0 : ℕ) = 1 := congrArg (fun z : (mkC i).supp ↦ z.1.2.val) h
      omega
    have hno_walk : ∀ (a b : (mkC i).supp), (K33.induce (mkC i).supp).Walk a b → a = b := by
      intro a b q
      induction q with
      | nil => rfl
      | @cons x y _ hadj _ _ =>
        exfalso
        have hx_i : x.1.1 = i :=
          (hreach _ _).mp (ConnectedComponent.eq.mp (((mkC i).mem_supp_iff _).mp x.2))
        have hy_i : y.1.1 = i :=
          (hreach _ _).mp (ConnectedComponent.eq.mp (((mkC i).mem_supp_iff _).mp y.2))
        rcases cycleComplJoin_adj.mp (induce_adj.mp hadj) with hne_i | ⟨heq_i, hc_adj⟩
        · exact hne_i (hx_i.trans hy_i.symm)
        · exact not_adj_compl_cycleGraph_bang33 y.1.1 (heq_i ▸ x.1.2) y.1.2 hc_adj
    obtain ⟨p⟩ := hc v0 v1
    exact hv_ne (hno_walk v0 v1 p)
  obtain ⟨hM, hcut⟩ :=
    (two_components_and_forall_not_connected_iff_forall_isMetamourCut hconn).mp ⟨h2, hdisc⟩
  have hnot_cyc :
      ¬Nonempty (K33 ≃g cycleGraph (Fintype.card (Σ i : Fin 2, Fin (![3, 3] i)))) := by
    rintro ⟨φ⟩
    have hcard6 : Fintype.card (Σ i : Fin 2, Fin (![3, 3] i)) = 6 := by decide
    have hφ6 : K33 ≃g cycleGraph 6 := hcard6 ▸ φ
    have hC6_eq : metamourGraph (cycleGraph 6) = (cycleGraph 6)ᶜ :=
      metamourGraph_eq_compl_of_iso hφ6.symm hMK
    have h03 : ((cycleGraph 6)ᶜ).Adj 0 3 ∧ ¬(metamourGraph (cycleGraph 6)).Adj 0 3 := by decide
    exact h03.2 (hC6_eq ▸ h03.1)
  have hnot_ex : ¬IsExceptionalTwoMetamourGraph K33 :=
    fun hEx ↦ hEx.metamourGraph_ne_compl hMK
  exact ⟨hconn, hreg, h2, hM, hdisc, hcut, hnot_cyc, hnot_ex⟩

end Papers.arxiv_2005_14121
