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

public import PaperLib.Combinatorics.FlagAlgebra.Inducibility
public import Papers.arxiv_2011_10403.MinimalPrimeGraphs

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases

/-!
# Self-Complementary Minimally Connected Prime Graphs (Section 6)

This module formalizes Section 6 (*Minimally Connected Prime Graphs That Are Self-Complementary*)
of Florez, Higgins, Huang, Keller, and Shen, *Minimal Prime Graphs of Solvable Groups*
(`arXiv:2011.10403`), using PaperLib's canonical `SimpleGraph.IsSelfComplementary` and
`SimpleGraph.cliqueRamsey_three_three` ($R(3, 3) = 6$):

1. **Gibbs (1974), Observation 1 (`card_mod_four_of_isSelfComplementary`)**: every finite
   self-complementary graph has $|V| \equiv 0 \text{ or } 1 \pmod{4}$.
2. **Lemma 6.1 (`isSelfComplementary_completeBridgeGraph_two_two`,
   `iso_completeBridgeGraph_two_two_of_isMCPGBridge_isSelfComplementary`)**: $B_{2,2}$ is the
   unique self-complementary graph in $\mathcal{C}$.
3. **Lemma 6.2 (`isSelfComplementary_cycleGraph_five`,
   `iso_cycleGraph_five_of_isMPG_of_card_five`,
   `iso_cycleGraph_five_of_isMPG_isSelfComplementary`)**: $C_5$ is the unique self-complementary
   minimal prime graph in $\mathcal{G}$ (and the unique `5`-vertex MPG).
4. **Theorem 6.3 (`isSelfComplementary_iff_of_isMCPG`)**: an MCPG in $\hat{\mathcal{G}}$ is
   self-complementary if and only if it is isomorphic to $B_{2,2}$ or $C_5$.

## Source correspondence

- `Graph_Theory.tex` (`arXiv:2011.10403`), Section 6 (L790–829):
  - Gibbs 1974 Observation 1 (cited L798): `card_mod_four_of_isSelfComplementary`.
  - Lemma 6.1 (`\label{2-complete sc}`, L792–801):
    `isSelfComplementary_completeBridgeGraph_two_two`,
    `iso_completeBridgeGraph_two_two_of_isMCPGBridge_isSelfComplementary`.
  - Lemma 6.2 (`\label{MPG sc}`, L803–818): `isSelfComplementary_cycleGraph_five`,
    `iso_cycleGraph_five_of_isMPG_of_card_five`,
    `iso_cycleGraph_five_of_isMPG_isSelfComplementary`.
  - Theorem 6.3 (L822–828): `isSelfComplementary_iff_of_isMCPG`.
-/

public section

namespace Papers.arxiv_2011_10403

open SimpleGraph

/-! ### 1. Cardinality Modulo 4 for Self-Complementary Graphs (Gibbs 1974) -/

section CardinalityModFour

/-- Every finite self-complementary graph has vertex count congruent to `0` or `1` modulo `4`. -/
theorem card_mod_four_of_isSelfComplementary {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hsc : G.IsSelfComplementary) :
    Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1 := by
  classical
  obtain ⟨e⟩ := (isSelfComplementary_def G).mp hsc
  have hcard_eq : G.edgeFinset.card = Gᶜ.edgeFinset.card := by
    refine Finset.card_bij (fun x _ ↦ Sym2.map e x) ?_ ?_ ?_
    · intro x hx
      induction x using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hx
      simpa [mem_edgeFinset, mem_edgeSet] using e.map_rel_iff.mpr hx
    · intro x _ y _ hxy
      exact Sym2.map.injective e.injective hxy
    · intro y hy
      induction y using Sym2.ind with | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at hy
      refine ⟨s(e.symm u, e.symm v), ?_, ?_⟩
      · rw [mem_edgeFinset, mem_edgeSet]
        exact e.symm.map_rel_iff.mpr hy
      · simp
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    induction x using Sym2.ind with | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet] at hx1 hx2
    exact hx2.2 hx1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext x
    induction x using Sym2.ind with | _ u v =>
    simp only [Finset.mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
    exact ⟨fun h ↦ h.elim G.ne_of_adj And.left,
      fun hne ↦ (Classical.em (G.Adj u v)).elim Or.inl fun h ↦ Or.inr ⟨hne, h⟩⟩
  have hsum : G.edgeFinset.card + Gᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_edgeFinset_top_eq_card_choose_two]
  have h2e : 2 * G.edgeFinset.card = Fintype.card V * (Fintype.card V - 1) / 2 := by
    rw [← Nat.choose_two_right]
    omega
  have heven : 2 ∣ Fintype.card V * (Fintype.card V - 1) := by
    rcases Nat.even_or_odd (Fintype.card V) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (Fintype.card V - 1), by rw [hk]; ring⟩
    · exact ⟨Fintype.card V * k, by
        have hsub : Fintype.card V - 1 = 2 * k := by omega
        rw [hsub]; ring⟩
  have h4 : 4 * G.edgeFinset.card = Fintype.card V * (Fintype.card V - 1) := by
    have hmul := Nat.mul_div_cancel' heven
    omega
  set n := Fintype.card V
  set q := n / 4
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hn : n = 4 * q + 2 := by omega
    have hsub : n - 1 = 4 * q + 1 := by omega
    have hexp : n * (n - 1) = 4 * (4 * q * q + 3 * q) + 2 := by rw [hsub, hn]; ring
    omega
  · exfalso
    have hn : n = 4 * q + 3 := by omega
    have hsub : n - 1 = 4 * q + 2 := by omega
    have hexp : n * (n - 1) = 4 * (4 * q * q + 5 * q + 1) + 2 := by rw [hsub, hn]; ring
    omega

end CardinalityModFour

/-! ### 2. Lemma 6.1: Self-Complementary Graphs in $\mathcal{C}$ -/

section SelfComplementaryBridge

/-- The complete bridge graph $B_{2,2}$ is self-complementary. -/
theorem isSelfComplementary_completeBridgeGraph_two_two :
    (completeBridgeGraph 2 2).IsSelfComplementary := by
  let toFun : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
    | .inl ⟨0, _⟩ => .inr 1
    | .inl ⟨1, _⟩ => .inl 0
    | .inr ⟨0, _⟩ => .inl 1
    | .inr ⟨1, _⟩ => .inr 0
  let invFun : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
    | .inl ⟨0, _⟩ => .inl 1
    | .inl ⟨1, _⟩ => .inr 0
    | .inr ⟨0, _⟩ => .inr 1
    | .inr ⟨1, _⟩ => .inl 0
  have hleft : Function.LeftInverse invFun toFun := by
    rintro (i | i) <;> fin_cases i <;> rfl
  have hright : Function.RightInverse invFun toFun := by
    rintro (i | i) <;> fin_cases i <;> rfl
  refine (isSelfComplementary_def _).mpr ⟨⟨⟨toFun, invFun, hleft, hright⟩, fun {a b} ↦ ?_⟩⟩
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [toFun, compl_adj]

/-- Every self-complementary MCPG complete bridge graph in $\mathcal{C}$ is isomorphic to
$B_{2,2}$. -/
theorem iso_completeBridgeGraph_two_two_of_isMCPGBridge_isSelfComplementary {V : Type*}
    {G : SimpleGraph V} (hG : IsMCPGBridge G) (hsc : G.IsSelfComplementary) :
    Nonempty (G ≃g completeBridgeGraph 2 2) := by
  obtain ⟨m, n, hmn, ⟨e⟩⟩ := (isMCPGBridge_iff G).mp hG
  have hscB : (completeBridgeGraph m n).IsSelfComplementary := hsc.congr e
  have hmod := card_mod_four_of_isSelfComplementary hscB
  simp only [Fintype.card_sum, Fintype.card_fin] at hmod
  have hge : 2 ≤ n ∧ n ≤ m := by
    rcases hmn with ⟨hn, hnm⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨hn, hnm⟩
    · omega
    · omega
  obtain ⟨hn, hnm⟩ := hge
  obtain ⟨eSC⟩ := (isSelfComplementary_def _).mp hscB
  have hcf_compl : (completeBridgeGraph m n)ᶜ.CliqueFree 3 :=
    cliqueFree_three_of_colorable_two (colorable_two_compl_completeBridgeGraph m n)
  have hcf : (completeBridgeGraph m n).CliqueFree 3 :=
    (iso_cliqueFree_iff eSC).mpr hcf_compl
  have hm_lt : m < 3 := by
    by_contra hm3
    push Not at hm3
    have hnoTri := cliqueFree_three_iff_no_triangle.mp hcf
    exact hnoTri (.inl ⟨0, by omega⟩) (.inl ⟨1, by omega⟩) (.inl ⟨2, by omega⟩)
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
  have hm2 : m = 2 := by omega
  have hn2 : n = 2 := by omega
  subst hm2 hn2
  exact ⟨e⟩

end SelfComplementaryBridge

/-! ### 3. Lemma 6.2: Self-Complementary Minimal Prime Graphs -/

section SelfComplementaryMPG

/-- The `5`-cycle $C_5$ is self-complementary. -/
theorem isSelfComplementary_cycleGraph_five : (cycleGraph 5).IsSelfComplementary :=
  (isSelfComplementary_def _).mpr
    ⟨{ toEquiv :=
        { toFun := fun i ↦ 2 * i
          invFun := fun i ↦ 3 * i
          left_inv := by decide
          right_inv := by decide }
       map_rel_iff' := by decide }⟩

private lemma card_le_five_of_cliqueFree_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) (hcf_compl : Gᶜ.CliqueFree 3) :
    Fintype.card V ≤ 5 := by
  classical
  by_contra hlt
  have h6 : cliqueRamsey 3 3 ≤ Fintype.card V := by
    rw [cliqueRamsey_three_three]
    omega
  have hR : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) :=
    cliqueRamsey_le_iff.mp h6
  have hR' : (⊤ : SimpleGraph V).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) :=
    (Iso.completeGraph (Fintype.equivFin V).symm).isContained.isEdgeRamsey₂ hR
  rcases isEdgeRamsey₂_iff.mp hR' G.toTopEdgeLabeling with h0 | h1
  · rw [G.toTopEdgeLabeling_labelGraph_compl, ← not_cliqueFree_iff_top_isContained] at h0
    exact h0 hcf_compl
  · rw [G.toTopEdgeLabeling_labelGraph, ← not_cliqueFree_iff_top_isContained] at h1
    exact h1 hcf

/-- Every `5`-vertex minimal prime graph is isomorphic to `cycleGraph 5`. -/
theorem iso_cycleGraph_five_of_isMPG_of_card_five {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMPG G) (hcard : Fintype.card V = 5) :
    Nonempty (G ≃g cycleGraph 5) := by
  obtain ⟨f⟩ := exists_induced_cycleGraph_five_of_isMPG hG
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective, by rw [Fintype.card_fin, hcard]⟩
  let φ : cycleGraph 5 ≃g G := ⟨Equiv.ofBijective f hbij, fun {a b} ↦ f.map_rel_iff⟩
  exact ⟨φ.symm⟩

/-- Every self-complementary minimal prime graph in $\mathcal{G}$ is isomorphic to $C_5$. -/
theorem iso_cycleGraph_five_of_isMPG_isSelfComplementary {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : IsMPG G) (hsc : G.IsSelfComplementary) :
    Nonempty (G ≃g cycleGraph 5) := by
  obtain ⟨e⟩ := (isSelfComplementary_def G).mp hsc
  have hcf_compl : Gᶜ.CliqueFree 3 :=
    (isSolvablePrimeGraph_iff G).mp hG.isSolvablePrimeGraph |>.1
  have hcf : G.CliqueFree 3 := (iso_cliqueFree_iff e).mpr hcf_compl
  have hle : Fintype.card V ≤ 5 := card_le_five_of_cliqueFree_three hcf hcf_compl
  have hge : 5 ≤ Fintype.card V := five_le_card_of_isMPG hG
  exact iso_cycleGraph_five_of_isMPG_of_card_five hG (le_antisymm hle hge)

end SelfComplementaryMPG

/-! ### 4. Theorem 6.3: Classification of Self-Complementary MCPGs -/

section MainTheorem

/-- A minimally connected prime graph in $\hat{\mathcal{G}}$ is self-complementary if and only if
it is isomorphic to $B_{2,2}$ or $C_5$. -/
theorem isSelfComplementary_iff_of_isMCPG {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMCPG G) :
    G.IsSelfComplementary ↔
      Nonempty (G ≃g completeBridgeGraph 2 2) ∨ Nonempty (G ≃g cycleGraph 5) := by
  classical
  constructor
  · intro hsc
    by_cases hMPG : IsMPG G
    · exact Or.inr (iso_cycleGraph_five_of_isMPG_isSelfComplementary hMPG hsc)
    · exact Or.inl (iso_completeBridgeGraph_two_two_of_isMCPGBridge_isSelfComplementary
        (isMCPGBridge_of_isMCPG_not_isMPG hG hMPG) hsc)
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      exact isSelfComplementary_completeBridgeGraph_two_two.congr e.symm
    · obtain ⟨e⟩ := h
      exact isSelfComplementary_cycleGraph_five.congr e.symm

/-- Both $B_{2,2}$ and $C_5$ are self-complementary MCPGs and are non-isomorphic. -/
theorem isMCPG_and_isSelfComplementary_witnesses :
    IsMCPG (completeBridgeGraph 2 2) ∧ (completeBridgeGraph 2 2).IsSelfComplementary ∧
      IsMCPG (cycleGraph 5) ∧ (cycleGraph 5).IsSelfComplementary ∧
      IsEmpty (completeBridgeGraph 2 2 ≃g cycleGraph 5) := by
  refine ⟨(isMCPG_completeBridgeGraph_iff (by omega) le_rfl).mpr (Or.inl ⟨by omega, le_rfl⟩),
    isSelfComplementary_completeBridgeGraph_two_two,
    isMPG_cycleGraph_five.isMCPG,
    isSelfComplementary_cycleGraph_five,
    ⟨fun e ↦ ?_⟩⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

end MainTheorem

end Papers.arxiv_2011_10403
