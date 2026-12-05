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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2005_14121.ComponentTrichotomy
public import Papers.arxiv_2005_14121.Defs
public import Papers.arxiv_2005_14121.ExceptionalGraphs

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Papers.arxiv_2005_14121.DisconnectedMetamour
import Papers.arxiv_2005_14121.HamiltonianDegrees
import Papers.arxiv_2005_14121.OneRegular

/-!
# Characterization of Connected $2$-Metamour-Regular Graphs and Corollaries

Complete characterization of finite connected $2$-metamour-regular graphs, structural remarks on
cycle-complement joins and minimal order, asymptotic characterizations for $n \ge 9$, strict
complement containment and diameter equivalences, and explicit counterexamples for the literal
intermediate wording of the disconnected-metamour cut theorem, formalized under standard Lean
axioms inside `namespace Papers.arxiv_2005_14121`:

1. **Main characterization (`isMetamourRegular_two_iff`)**: a finite connected graph `G` on `V` is
   $2$-metamour-regular if and only if `5 ≤ Fintype.card V` and `G` is isomorphic to a
   cycle-complement join `cycleComplJoin ns` (`1 ≤ t`, `∀ i, 3 ≤ ns i`,
   `∑ i, ns i = Fintype.card V`), a cycle `cycleGraph (Fintype.card V)`, or one of the $17$
   exceptional graphs (`IsExceptionalTwoMetamourGraph G`).
2. **Structural remarks**:
   - Minimal vertex count `5 ≤ Fintype.card V` for any nonempty finite $2$-metamour-regular graph
     (`five_le_card_of_isMetamourRegular_two`) and uniqueness of `cycleGraph 5` on $5$ vertices
     (`nonempty_iso_cycleGraph_five_of_isMetamourRegular_two`).
   - Single-factor specialization `cycleComplJoin ![n] ≃g (cycleGraph n)ᶜ`
     (`cycleComplJoin_one_iso_compl_cycleGraph`) and metamour-graph decomposition
     `metamourGraph (cycleComplJoin ns) = sigmaSum (fun i ↦ cycleGraph (ns i))`
     (`metamourGraph_cycleComplJoin_eq_sigmaSum`).
   - Equivalence of the `cycleComplJoin` family with `(Fintype.card V - 3)`-regularity
     (`cycleComplJoin_iff_isRegularOfDegree_sub_three`) and 5-way TFAE with
     `metamourGraph G = Gᶜ`, `G.diam = 2`, and `G ≃g componentComplJoin (metamourGraph G)`
     (`cycleComplJoin_two_regular_tfae`).
3. **Asymptotic characterizations for $n \ge 9$**: elimination of the $17$ exceptional graphs
   (`isMetamourRegular_two_iff_of_nine_le`) and equivalence of $2$-metamour-regularity with
   $2$-regularity or `(Fintype.card V - 3)`-regularity
   (`isMetamourRegular_two_iff_isRegularOfDegree_of_nine_le`).
4. **Proper containment in the complement (`metamourGraph_lt_compl_two_regular_tfae`)**: on a
   finite connected $2$-metamour-regular graph, `metamourGraph G < Gᶜ`, being `cycleGraph n`
   (`n ≥ 6`) or exceptional, and `2 < G.diam` are equivalent.
5. **Explicit counterexamples**:
   - `not_literal_thm_kmmr_single_component_three_three_three` on
     $K_{3,3,3} = \mathrm{cycleComplJoin}\;![3, 3, 3]$.
   - `not_literal_thm_kmmr_adj_common_neighbor_graphH44a` on `graphH44a`.

## Main declarations

- `Papers.arxiv_2005_14121.isMetamourRegular_two_iff`
- `Papers.arxiv_2005_14121.five_le_card_of_isMetamourRegular_two`,
  `Papers.arxiv_2005_14121.nonempty_iso_cycleGraph_five_of_isMetamourRegular_two`,
  `Papers.arxiv_2005_14121.cycleComplJoin_one_iso_compl_cycleGraph`,
  `Papers.arxiv_2005_14121.metamourGraph_cycleComplJoin_eq_sigmaSum`,
  `Papers.arxiv_2005_14121.cycleComplJoin_iff_isRegularOfDegree_sub_three`,
  `Papers.arxiv_2005_14121.cycleComplJoin_two_regular_tfae`
- `Papers.arxiv_2005_14121.isMetamourRegular_two_iff_of_nine_le`,
  `Papers.arxiv_2005_14121.isMetamourRegular_two_iff_isRegularOfDegree_of_nine_le`
- `Papers.arxiv_2005_14121.metamourGraph_lt_compl_two_regular_tfae`
- `Papers.arxiv_2005_14121.not_literal_thm_kmmr_single_component_three_three_three`,
  `Papers.arxiv_2005_14121.not_literal_thm_kmmr_adj_common_neighbor_graphH44a`

## Source correspondence

Section 3.4 (`sec:results:2mr`, L1449–1646) and Section 9.3 (`metamour-graphs.tex` L6163–6240) of
Gaar–Krenn (`arXiv:2005.14121v6`): `thm:2mriff` (`isMetamourRegular_two_iff`), `rem:thm-2mmr`
items 1–5 (`five_le_card_of_isMetamourRegular_two`,
`nonempty_iso_cycleGraph_five_of_isMetamourRegular_two`,
`cycleComplJoin_one_iso_compl_cycleGraph`, `metamourGraph_cycleComplJoin_eq_sigmaSum`,
`cycleComplJoin_iff_isRegularOfDegree_sub_three`, `cycleComplJoin_two_regular_tfae`),
`cor:2mm:collect-non-standard-cases` (`isMetamourRegular_two_iff_of_nine_le`),
`cor:2mm:2mm-iff-regular` (`isMetamourRegular_two_iff_isRegularOfDegree_of_nine_le`), and
`cor:2mm:mm-ne-complement` (`metamourGraph_lt_compl_two_regular_tfae`).

## Formalization notes

All main results in this module (`thm:2mriff`, `rem:thm-2mmr`, `cor:2mm:collect-non-standard-cases`,
`cor:2mm:2mm-iff-regular`, `cor:2mm:mm-ne-complement`) hold verbatim as stated in
`arXiv:2005.14121v6`. Section 5 of this file also provides the two explicit counterexamples
(`not_literal_thm_kmmr_single_component_three_three_three` on $K_{3,3,3}$ and
`not_literal_thm_kmmr_adj_common_neighbor_graphH44a` on $H_{4,4}^a$) documenting the cut-vs.-single
component wording and non-adjacency/self-exclusion hypotheses in
`thm:kmmr:metamour-graph-not-connected` (formalized in `ComponentTrichotomy.lean`).
-/

public section

namespace Papers.arxiv_2005_14121

open SimpleGraph

/-! ### 1. Cycle-Complement Reindexing Helpers and Main Characterization -/

private def cycleComplJoinOneIso (ns : Fin 1 → ℕ) :
    cycleComplJoin ns ≃g (cycleGraph (ns 0))ᶜ where
  toFun x := (Fin.eq_zero x.1).symm ▸ x.2
  invFun v := ⟨0, v⟩
  left_inv := fun ⟨i, _⟩ ↦ by cases Fin.eq_zero i; rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨i, _⟩ ⟨j, _⟩
    cases Fin.eq_zero i; cases Fin.eq_zero j; simp [cycleComplJoin_adj]

private def isoCompl {U W : Type*} {G₁ : SimpleGraph U} {G₂ : SimpleGraph W} (φ : G₁ ≃g G₂) :
    G₁ᶜ ≃g G₂ᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    change G₂ᶜ.Adj (φ a) (φ b) ↔ G₁ᶜ.Adj a b
    rw [compl_adj, compl_adj, φ.injective.ne_iff, φ.map_adj_iff]

private def sigmaJoinReindexIso {ι κ : Type*} {F : ι → Type*} {F' : κ → Type*}
    {K : ∀ i, SimpleGraph (F i)} {K' : ∀ j, SimpleGraph (F' j)}
    (e : ι ≃ κ) (φ : ∀ i, K i ≃g K' (e i)) :
    sigmaJoin K ≃g sigmaJoin K' where
  toEquiv := Equiv.sigmaCongr e fun i ↦ (φ i).toEquiv
  map_rel_iff' := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩
    dsimp [Equiv.sigmaCongr, Equiv.sigmaCongrRight, Equiv.sigmaCongrLeft]
    simp only [sigmaJoin_adj, ne_eq, e.apply_eq_iff_eq]
    refine or_congr_right ⟨fun ⟨h, hadj⟩ ↦ ?_, fun ⟨h, hadj⟩ ↦ ?_⟩
    · subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mp hadj⟩
    · subst h; exact ⟨rfl, (φ i₁).map_adj_iff.mpr hadj⟩

private lemma exists_cycleComplJoin_iso_componentComplJoin {V : Type*} [Fintype V] [Nonempty V]
    {M : SimpleGraph V}
    (hcyc : ∀ C : M.ConnectedComponent,
      ∃ n : ℕ, 3 ≤ n ∧ Nonempty (M.induce C.supp ≃g cycleGraph n)) :
    ∃ (ns : Fin (Nat.card M.ConnectedComponent) → ℕ),
      1 ≤ Nat.card M.ConnectedComponent ∧
        (∀ i, 3 ≤ ns i) ∧
        ∑ i, ns i = Fintype.card V ∧
        Nonempty (componentComplJoin M ≃g cycleComplJoin ns) := by
  classical
  let _ : Fintype M.ConnectedComponent := Fintype.ofFinite M.ConnectedComponent
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have : Nonempty M.ConnectedComponent := ⟨M.connectedComponentMk v₀⟩
  set t := Nat.card M.ConnectedComponent
  have ht : 1 ≤ t := Nat.succ_le_of_lt Nat.card_pos
  have eC : Fin t ≃ M.ConnectedComponent := (Finite.equivFinOfCardEq rfl).symm
  let ns : Fin t → ℕ := fun i ↦ (hcyc (eC i)).choose
  have hns : ∀ i, 3 ≤ ns i := fun i ↦ (hcyc (eC i)).choose_spec.1
  let φ : ∀ i : Fin t, M.induce (eC i).supp ≃g cycleGraph (ns i) :=
    fun i ↦ (hcyc (eC i)).choose_spec.2.some
  let ψ : componentComplJoin M ≃g cycleComplJoin ns := by
    rw [componentComplJoin_def, cycleComplJoin_def]
    exact (sigmaJoinReindexIso eC fun i ↦ isoCompl (φ i).symm).symm
  have hcard : ∑ i, ns i = Fintype.card V := by
    have h1 : Fintype.card (Σ i : Fin t, Fin (ns i)) = ∑ i, ns i := by simp
    have h2 : Fintype.card (Σ i : Fin t, Fin (ns i)) = Fintype.card V :=
      Fintype.card_congr (ψ.symm.trans (componentComplJoinIsoCompl M)).toEquiv
    omega
  exact ⟨ns, ht, hns, hcard, ⟨ψ⟩⟩

private lemma not_connected_of_card_connectedComponent_eq_two {V : Type*} [Finite V]
    {H : SimpleGraph V} (h2 : Nat.card H.ConnectedComponent = 2) : ¬H.Connected := by
  intro hconn
  have hnt : Nontrivial H.ConnectedComponent := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨C₁, C₂, hne⟩ := exists_pair_ne H.ConnectedComponent
  obtain ⟨u, rfl⟩ := C₁.exists_rep
  obtain ⟨v, rfl⟩ := C₂.exists_rep
  exact hne (ConnectedComponent.eq.mpr (hconn u v))

private lemma isExceptional_of_connected_branch {V : Type*} {G : SimpleGraph V}
    (h : Nonempty (G ≃g graphH6a) ∨ Nonempty (G ≃g graphH6b) ∨ Nonempty (G ≃g graphH6c) ∨
      Nonempty (G ≃g graphH7a) ∨ Nonempty (G ≃g graphH7b)) :
    IsExceptionalTwoMetamourGraph G := by
  rw [isExceptionalTwoMetamourGraph_iff]; tauto

private lemma isExceptional_of_disconnected_branch {V : Type*} {G : SimpleGraph V}
    (h : Nonempty (G ≃g graphH44a) ∨ Nonempty (G ≃g graphH44b) ∨ Nonempty (G ≃g graphH44c) ∨
      Nonempty (G ≃g graphH43a) ∨ Nonempty (G ≃g graphH43b) ∨ Nonempty (G ≃g graphH43c) ∨
      Nonempty (G ≃g graphH43d) ∨ Nonempty (G ≃g graphH33a) ∨ Nonempty (G ≃g graphH33b) ∨
      Nonempty (G ≃g graphH33c) ∨ Nonempty (G ≃g graphH33d) ∨ Nonempty (G ≃g graphH33e)) :
    IsExceptionalTwoMetamourGraph G := by
  rw [isExceptionalTwoMetamourGraph_iff]; tauto

/-- Complete characterization of finite connected $2$-metamour-regular graphs: a finite connected
graph `G` on `V` is $2$-metamour-regular if and only if `5 ≤ Fintype.card V` and `G` is isomorphic
to a cycle-complement join `cycleComplJoin ns` (`1 ≤ t`, `∀ i, 3 ≤ ns i`,
`∑ i, ns i = Fintype.card V`), to `cycleGraph (Fintype.card V)`, or to one of the $17$ exceptional
$2$-metamour-regular graphs. -/
theorem isMetamourRegular_two_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsMetamourRegular G 2 ↔
      5 ≤ Fintype.card V ∧
        ((∃ (t : ℕ) (ns : Fin t → ℕ),
            1 ≤ t ∧ (∀ i, 3 ≤ ns i) ∧ ∑ i, ns i = Fintype.card V ∧
              Nonempty (G ≃g cycleComplJoin ns)) ∨
          Nonempty (G ≃g cycleGraph (Fintype.card V)) ∨
          IsExceptionalTwoMetamourGraph G) := by
  refine ⟨fun hreg ↦ ?_, fun ⟨hn5, hcases⟩ ↦ ?_⟩
  · have : Nonempty V := hconn.nonempty
    rcases metamourGraph_eq_compl_trichotomy hconn with hM | ⟨h2, _, ⟨φJ⟩⟩ | ⟨hne, h2, _⟩
    · obtain ⟨hn5, hbranch⟩ := connected_metamourGraph_two_regular_classification hconn hreg hM
      rcases hbranch with ⟨_, hC⟩ | hc | h5ex
      · exact ⟨hn5, Or.inr (Or.inl hC)⟩
      · obtain ⟨φc⟩ := hc
        refine ⟨hn5, Or.inl ⟨1, ![Fintype.card V], le_rfl, ?_, by simp,
          ⟨φc.trans (cycleComplJoinOneIso ![Fintype.card V]).symm⟩⟩⟩
        intro i; cases Fin.eq_zero i; dsimp; omega
      · exact ⟨hn5, Or.inr (Or.inr (isExceptional_of_connected_branch h5ex))⟩
    · obtain ⟨ns, _, hns, hsum, ⟨ψ⟩⟩ :=
        exists_cycleComplJoin_iso_componentComplJoin
          (isMetamourRegular_two_iff_components_cycle.mp hreg)
      have hge : 3 * Nat.card (metamourGraph G).ConnectedComponent ≤ ∑ i, ns i := by
        simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hns i
      exact ⟨by omega, Or.inl ⟨Nat.card (metamourGraph G).ConnectedComponent, ns,
        by omega, hns, hsum, ⟨φJ.trans ψ⟩⟩⟩
    · have hM_disc : ¬(metamourGraph G).Connected :=
        not_connected_of_card_connectedComponent_eq_two h2
      obtain ⟨hn6, hbranch⟩ :=
        disconnected_metamourGraph_ne_compl_classification hconn hreg hM_disc hne
      rcases hbranch with ⟨_, hC⟩ | h12ex
      · exact ⟨by omega, Or.inr (Or.inl hC)⟩
      · exact ⟨by omega, Or.inr (Or.inr (isExceptional_of_disconnected_branch h12ex))⟩
  · rcases hcases with ⟨t, ns, ht, hns, hsum, ⟨φ⟩⟩ | hC | hEx
    · exact (iso_isMetamourRegular_iff φ).mpr
        (isMetamourRegular_cycleComplJoin_of_sum_ge_five ht hns (hsum.symm ▸ hn5))
    · obtain ⟨φ⟩ := hC
      exact (iso_isMetamourRegular_iff φ).mpr (isMetamourRegular_cycleGraph hn5)
    · exact hEx.isMetamourRegular

/-! ### 2. Structural Remarks: Minimal Order, Single-Factor Joins, and Degree Equivalences -/

/-- Every nonempty finite $2$-metamour-regular graph has at least $5$ vertices. -/
theorem five_le_card_of_isMetamourRegular_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hreg : IsMetamourRegular G 2) :
    5 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let C := G.connectedComponentMk v₀
  have hC_conn : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  have hC_reg : IsMetamourRegular C.toSimpleGraph 2 :=
    isMetamourRegular_iff_forall_connectedComponent.mp hreg C
  have h5 : 5 ≤ Fintype.card C := ((isMetamourRegular_two_iff hC_conn).mp hC_reg).1
  exact h5.trans (Fintype.card_subtype_le _)

/-- Every $2$-metamour-regular graph on $5$ vertices is isomorphic to `cycleGraph 5`. -/
theorem nonempty_iso_cycleGraph_five_of_isMetamourRegular_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hcard : Fintype.card V = 5) (hreg : IsMetamourRegular G 2) :
    Nonempty (G ≃g cycleGraph 5) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    let Cu := G.connectedComponentMk u
    let Cv := G.connectedComponentMk v
    by_contra hnr
    have hne_C : Cu ≠ Cv := fun h ↦ hnr (ConnectedComponent.eq.mp h)
    have h5u : 5 ≤ Fintype.card Cu :=
      ((isMetamourRegular_two_iff Cu.connected_toSimpleGraph).mp
        (isMetamourRegular_iff_forall_connectedComponent.mp hreg Cu)).1
    have h5v : 5 ≤ Fintype.card Cv :=
      ((isMetamourRegular_two_iff Cv.connected_toSimpleGraph).mp
        (isMetamourRegular_iff_forall_connectedComponent.mp hreg Cv)).1
    have hinj : Function.Injective (Sum.elim (Subtype.val : Cu → V) (Subtype.val : Cv → V)) := by
      rintro (a | a) (b | b) hab <;> dsimp at hab
      · exact congrArg Sum.inl (Subtype.ext hab)
      · exfalso
        have ha : G.connectedComponentMk a.1 = Cu := a.2
        have hb : G.connectedComponentMk b.1 = Cv := b.2
        exact hne_C (ha.symm.trans (hab ▸ hb))
      · exfalso
        have ha : G.connectedComponentMk a.1 = Cv := a.2
        have hb : G.connectedComponentMk b.1 = Cu := b.2
        exact hne_C (hb.symm.trans (hab.symm ▸ ha))
      · exact congrArg Sum.inr (Subtype.ext hab)
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_sum] at hle
    omega
  obtain ⟨_, hcases⟩ := (isMetamourRegular_two_iff hconn).mp hreg
  rcases hcases with ⟨t, ns, ht, hns, hsum, ⟨φ⟩⟩ | hC | hEx
  · have hge : 3 * t ≤ ∑ i, ns i := by
      simpa [mul_comm] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hns i
    have ht1 : t = 1 := by omega
    subst ht1
    have hns0 : ns 0 = 5 := by simpa [hcard] using hsum
    obtain ⟨ψ5⟩ := nonempty_compl_cycleGraph_five_iso
    exact ⟨φ.trans ((cycleComplJoinOneIso ns).trans (hns0 ▸ ψ5))⟩
  · obtain ⟨φ⟩ := hC
    exact ⟨hcard ▸ φ⟩
  · exact False.elim (not_isExceptionalTwoMetamourGraph_of_card_le_five hcard.le hEx)

/-- For a single block (`t = 1`), `cycleComplJoin ![n]` is isomorphic to `(cycleGraph n)ᶜ`. -/
theorem cycleComplJoin_one_iso_compl_cycleGraph (n : ℕ) :
    Nonempty (cycleComplJoin ![n] ≃g (cycleGraph n)ᶜ) :=
  ⟨cycleComplJoinOneIso ![n]⟩

/-- For `1 ≤ t`, `∀ i, 3 ≤ ns i`, and `5 ≤ ∑ i, ns i`, the metamour graph of `cycleComplJoin ns`
equals the disjoint union `sigmaSum (fun i ↦ cycleGraph (ns i))`. -/
theorem metamourGraph_cycleComplJoin_eq_sigmaSum {t : ℕ} {ns : Fin t → ℕ}
    (ht : 1 ≤ t) (hns : ∀ i, 3 ≤ ns i) (hsum : 5 ≤ ∑ i, ns i) :
    metamourGraph (cycleComplJoin ns) = SimpleGraph.sigmaSum fun i ↦ cycleGraph (ns i) :=
  (metamourGraph_cycleComplJoin ht hns hsum).trans (compl_cycleComplJoin ns)

private lemma cycleGraph_degree_eq_two_of_three_le {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma isRegularOfDegree_sub_three_cycleComplJoin {t : ℕ} {ns : Fin t → ℕ}
    (hns : ∀ i, 3 ≤ ns i) :
    (cycleComplJoin ns).IsRegularOfDegree ((∑ i, ns i) - 3) := by
  classical
  have hcompl_reg : ((cycleComplJoin ns)ᶜ).IsRegularOfDegree 2 := by
    rintro ⟨i, u⟩
    rw [← ncard_neighborSet, compl_cycleComplJoin]
    have heq : (sigmaSum fun j ↦ cycleGraph (ns j)).neighborSet ⟨i, u⟩ =
        Sigma.mk i '' (cycleGraph (ns i)).neighborSet u := by
      ext ⟨j, w⟩; simp only [mem_neighborSet, sigmaSum_adj, Set.mem_image]
      exact ⟨by rintro ⟨rfl, hadj⟩; exact ⟨w, hadj, rfl⟩,
        by rintro ⟨z, hz, hmk⟩; cases hmk; exact ⟨rfl, hz⟩⟩
    rw [heq, Set.ncard_image_of_injective _ sigma_mk_injective, ncard_neighborSet]
    exact cycleGraph_degree_eq_two_of_three_le (hns i) u
  intro x
  have hd := hcompl_reg.compl x
  have hcc : ((cycleComplJoin ns)ᶜ)ᶜ.degree x = (cycleComplJoin ns).degree x := by
    rw [← ncard_neighborSet, ← ncard_neighborSet, compl_compl]
  have hcard : Fintype.card (Σ i : Fin t, Fin (ns i)) = ∑ i, ns i := by simp
  rw [hcc, hcard] at hd
  omega

private lemma degree_induce_supp_eq {V : Type*} [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (C : H.ConnectedComponent) [Fintype C.supp] (x : C.supp) :
    (H.induce C.supp).degree x = H.degree x.1 := by
  rw [← ncard_neighborSet, ← ncard_neighborSet,
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1; ext w
  simp only [Set.mem_image, mem_neighborSet, induce_adj]
  refine ⟨fun ⟨y, hadj, hy⟩ ↦ hy ▸ hadj, fun hadj ↦ ?_⟩
  have hxC : H.connectedComponentMk x.1 = C := (C.mem_supp_iff x.1).mp x.2
  exact ⟨⟨w, (C.mem_supp_iff w).mpr ((ConnectedComponent.eq.mpr hadj.symm.reachable).trans hxC)⟩,
    hadj, rfl⟩

/-- On a finite connected graph `G` with `5 ≤ Fintype.card V`, `G` is isomorphic to a
cycle-complement join `cycleComplJoin ns` (`1 ≤ t`, `∀ i, 3 ≤ ns i`,
`∑ i, ns i = Fintype.card V`) if and only if `G` is `(Fintype.card V - 3)`-regular. -/
theorem cycleComplJoin_iff_isRegularOfDegree_sub_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 5 ≤ Fintype.card V) :
    (∃ (t : ℕ) (ns : Fin t → ℕ),
        1 ≤ t ∧ (∀ i, 3 ≤ ns i) ∧ ∑ i, ns i = Fintype.card V ∧
          Nonempty (G ≃g cycleComplJoin ns)) ↔
      G.IsRegularOfDegree (Fintype.card V - 3) := by
  classical
  refine ⟨fun ⟨t, ns, _, hns, hsum, ⟨φ⟩⟩ v ↦ ?_, fun hregG ↦ ?_⟩
  · have hd := isRegularOfDegree_sub_three_cycleComplJoin hns (φ v)
    rw [hsum] at hd
    exact (φ.degree_eq v).symm.trans hd
  · have : Nonempty V := hconn.nonempty
    have hGc_reg : Gᶜ.IsRegularOfDegree 2 := by
      intro v
      have hd := hregG.compl v
      have heq : Fintype.card V - 1 - (Fintype.card V - 3) = 2 := by omega
      exact hd.trans heq
    have hcyc : ∀ C : Gᶜ.ConnectedComponent,
        ∃ n : ℕ, 3 ≤ n ∧ Nonempty (Gᶜ.induce C.supp ≃g cycleGraph n) := fun C ↦ by
      have hcreg : (Gᶜ.induce C.supp).IsRegularOfDegree 2 :=
        fun x ↦ (degree_induce_supp_eq C x).trans (hGc_reg x.1)
      exact connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mp
        ⟨C.maximal_connected_induce_supp.prop, hcreg⟩
    obtain ⟨ns, ht, hns, hsum, ⟨ψ⟩⟩ := exists_cycleComplJoin_iso_componentComplJoin hcyc
    let φcc : G ≃g Gᶜᶜ := { toEquiv := Equiv.refl V, map_rel_iff' := by simp }
    exact ⟨Nat.card Gᶜ.ConnectedComponent, ns, ht, hns, hsum,
      ⟨φcc.trans ((componentComplJoinIsoCompl Gᶜ).symm.trans ψ)⟩⟩

/-- On a finite connected $2$-metamour-regular graph `G`, the following are equivalent:
1. `G` is isomorphic to `cycleComplJoin ns` (`1 ≤ t`, `∀ i, 3 ≤ ns i`,
   `∑ i, ns i = Fintype.card V`);
2. `metamourGraph G = Gᶜ`;
3. `G.diam = 2`;
4. `G` is isomorphic to `componentComplJoin (metamourGraph G)`;
5. `G` is `(Fintype.card V - 3)`-regular. -/
theorem cycleComplJoin_two_regular_tfae {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hreg : IsMetamourRegular G 2) :
    List.TFAE
      [∃ (t : ℕ) (ns : Fin t → ℕ),
          1 ≤ t ∧ (∀ i, 3 ≤ ns i) ∧ ∑ i, ns i = Fintype.card V ∧
            Nonempty (G ≃g cycleComplJoin ns),
        metamourGraph G = Gᶜ,
        G.diam = 2,
        Nonempty (G ≃g componentComplJoin (metamourGraph G)),
        G.IsRegularOfDegree (Fintype.card V - 3)] := by
  have hn5 : 5 ≤ Fintype.card V := ((isMetamourRegular_two_iff hconn).mp hreg).1
  have hnot_top : ¬Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
    rw [isMetamourRegular_iso_top_iff_zero hconn hreg]; omega
  have htfae := isMetamourRegular_metamourGraph_eq_compl_tfae hconn hreg
  have hsub : Fintype.card V - 1 - 2 = Fintype.card V - 3 := by omega
  tfae_have 1 ↔ 5 := cycleComplJoin_iff_isRegularOfDegree_sub_three hconn hn5
  tfae_have 2 ↔ 3 := (metamourGraph_eq_compl_iff_diam hconn).trans (or_iff_left hnot_top)
  tfae_have 2 ↔ 4 := htfae.out 1 3
  tfae_have 2 ↔ 5 := hsub ▸ htfae.out 1 4
  tfae_finish

/-! ### 3. Asymptotic Characterizations for $n \ge 9$ -/

/-- A finite connected graph `G` with `9 ≤ Fintype.card V` is $2$-metamour-regular if and only if
`G` is isomorphic either to `cycleGraph (Fintype.card V)` or to `cycleComplJoin ns` with `1 ≤ t`,
`∀ i, 3 ≤ ns i`, and `∑ i, ns i = Fintype.card V`. -/
theorem isMetamourRegular_two_iff_of_nine_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 9 ≤ Fintype.card V) :
    IsMetamourRegular G 2 ↔
      Nonempty (G ≃g cycleGraph (Fintype.card V)) ∨
        ∃ (t : ℕ) (ns : Fin t → ℕ),
          1 ≤ t ∧ (∀ i, 3 ≤ ns i) ∧ ∑ i, ns i = Fintype.card V ∧
            Nonempty (G ≃g cycleComplJoin ns) := by
  rw [isMetamourRegular_two_iff hconn, and_iff_right (by omega)]
  have hno_ex : ¬IsExceptionalTwoMetamourGraph G :=
    not_isExceptionalTwoMetamourGraph_of_nine_le_card hn
  rw [or_iff_left hno_ex, or_comm]

/-- A finite connected graph `G` with `9 ≤ Fintype.card V` is $2$-metamour-regular if and only if
`G` is either $2$-regular or `(Fintype.card V - 3)`-regular. -/
theorem isMetamourRegular_two_iff_isRegularOfDegree_of_nine_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 9 ≤ Fintype.card V) :
    IsMetamourRegular G 2 ↔
      G.IsRegularOfDegree 2 ∨ G.IsRegularOfDegree (Fintype.card V - 3) := by
  rw [isMetamourRegular_two_iff_of_nine_le hconn hn]
  refine or_congr ?_ (cycleComplJoin_iff_isRegularOfDegree_sub_three hconn (by omega))
  refine ⟨fun ⟨φ⟩ v ↦ (φ.degree_eq v).symm.trans
      (cycleGraph_degree_eq_two_of_three_le (by omega) (φ v)),
    fun hreg2 ↦ (nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg2).2⟩

/-! ### 4. Proper Containment in the Complement and Diameter TFAE -/

private lemma metamourGraph_eq_compl_of_iso {U W : Type*} {G : SimpleGraph U}
    {H : SimpleGraph W} (φ : G ≃g H) (hH : metamourGraph H = Hᶜ) :
    metamourGraph G = Gᶜ := by
  ext x y
  rw [← (isoMetamourGraph φ).map_adj_iff, isoMetamourGraph_apply, isoMetamourGraph_apply,
    hH, compl_adj, compl_adj, φ.injective.ne_iff, φ.map_adj_iff]

private lemma iso_metamourGraph_lt_compl {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (φ : G ≃g H) (hlt : metamourGraph H < Hᶜ) : metamourGraph G < Gᶜ :=
  lt_of_le_of_ne (metamourGraph_le_compl G) fun heq ↦
    hlt.ne (metamourGraph_eq_compl_of_iso φ.symm heq)

private lemma metamourGraph_lt_compl_cycleGraph_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    metamourGraph (cycleGraph n) < (cycleGraph n)ᶜ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  let u3 : Fin (m + 6) := ⟨3, by omega⟩
  have hu3 : u3.val = 3 := rfl
  have h1 : (1 : Fin (m + 6)).val = 1 := by
    change 1 % (m + 6) = 1
    exact Nat.mod_eq_of_lt (by omega)
  refine lt_of_le_not_ge (metamourGraph_le_compl _) fun hle ↦ ?_
  have hc_adj : ((cycleGraph (m + 6))ᶜ).Adj 0 u3 := by
    rw [compl_adj]
    refine ⟨fun h ↦ by have := congrArg Fin.val h; rw [Fin.val_zero, hu3] at this; omega,
      fun hadj ↦ ?_⟩
    rw [cycleGraph_adj] at hadj
    rcases hadj with h03 | h30
    · have hv := congrArg Fin.val (eq_add_of_sub_eq h03)
      rw [Fin.val_zero, Fin.val_add, h1, hu3, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · have hv := congrArg Fin.val h30
      rw [sub_zero, hu3, h1] at hv
      omega
  have hnot_mm : ¬(metamourGraph (cycleGraph (m + 6))).Adj 0 u3 := by
    rw [metamourGraph_adj, isMetamour_cycleGraph_iff (by omega)]
    rintro (h03 | h30)
    · have hv := congrArg Fin.val (sub_add_cancel (0 : Fin (m + 6)) u3)
      rw [Fin.val_add, h03, hu3, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    · rw [sub_zero, hu3] at h30
      omega
  exact hnot_mm (hle hc_adj)

/-- On a finite connected $2$-metamour-regular graph `G`, the following are equivalent:
1. `metamourGraph G` is a strict subgraph of `Gᶜ`;
2. either `6 ≤ Fintype.card V` and `G ≃g cycleGraph (Fintype.card V)`, or
   `IsExceptionalTwoMetamourGraph G`;
3. `2 < G.diam`. -/
theorem metamourGraph_lt_compl_two_regular_tfae {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : IsMetamourRegular G 2) :
    List.TFAE
      [metamourGraph G < Gᶜ,
       (6 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V))) ∨
         IsExceptionalTwoMetamourGraph G,
       2 < G.diam] := by
  have hn5 : 5 ≤ Fintype.card V := ((isMetamourRegular_two_iff hconn).mp hreg).1
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hdiam_ne0 : G.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top hediam
  have hnot_top : G ≠ ⊤ := by
    intro htop
    have hz := (isMetamourRegular_iso_top_iff_zero hconn hreg).mp
      (eq_top_iff_nonempty_iso_top_fin.mp htop)
    omega
  have hdiam_ne1 : G.diam ≠ 1 := fun hd1 ↦ hnot_top (diam_eq_one.mp hd1)
  tfae_have 1 ↔ 3 := by
    rw [lt_iff_le_and_ne, and_iff_right (metamourGraph_le_compl G), ne_eq,
      metamourGraph_eq_compl_iff_diam_or_eq_top hconn, or_iff_left hnot_top]
    omega
  tfae_have 1 → 2 := fun hlt ↦ by
    obtain ⟨_, hcases⟩ := (isMetamourRegular_two_iff hconn).mp hreg
    rcases hcases with ⟨t, ns, ht, hns, hsum, ⟨φ⟩⟩ | hC | hEx
    · exfalso
      exact hlt.ne (metamourGraph_eq_compl_of_iso φ
        (metamourGraph_cycleComplJoin ht hns (hsum.symm ▸ hn5)))
    · obtain ⟨φ⟩ := hC
      by_cases h5 : Fintype.card V = 5
      · exfalso
        have hC5 : metamourGraph (cycleGraph 5) = (cycleGraph 5)ᶜ := by
          ext u v; revert u v; decide
        exact hlt.ne (metamourGraph_eq_compl_of_iso (h5 ▸ φ) hC5)
      · exact Or.inl ⟨by omega, ⟨φ⟩⟩
    · exact Or.inr hEx
  tfae_have 2 → 1 := by
    rintro (⟨hn6, ⟨φ⟩⟩ | hEx)
    · exact iso_metamourGraph_lt_compl φ (metamourGraph_lt_compl_cycleGraph_of_six_le hn6)
    · exact hEx.metamourGraph_lt_compl
  tfae_finish

/-! ### 5. Explicit Counterexamples for Literal Cut and Component-Cut Formulations -/

private lemma sigmaSum_walk_fst_eq {ι : Type*} {F : ι → Type*} {K : ∀ i, SimpleGraph (F i)}
    {x y : Σ i, F i} (p : (sigmaSum K).Walk x y) : x.1 = y.1 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (sigmaSum_adj.mp hadj).1.trans ih

private lemma adj_cycleGraph_bang333 (i : Fin 3) (u v : Fin (![3, 3, 3] i)) (huv : u ≠ v) :
    (cycleGraph (![3, 3, 3] i)).Adj u v := by
  fin_cases i <;> (dsimp at u v huv ⊢; rw [cycleGraph_three_eq_top, top_adj]; exact huv)

private lemma not_adj_compl_cycleGraph_bang333 (i : Fin 3) (u v : Fin (![3, 3, 3] i)) :
    ¬((cycleGraph (![3, 3, 3] i))ᶜ).Adj u v := by
  rw [compl_adj]; rintro ⟨huv, hn⟩; exact hn (adj_cycleGraph_bang333 i u v huv)

/-- Explicit counterexample on $K_{3,3,3} = \overline{C_3} \nabla \overline{C_3} \nabla
\overline{C_3}$ (`cycleComplJoin ![3, 3, 3]`): it is connected and $2$-metamour-regular with
`maxMetamourDegree = 2` and disconnected metamour graph, and every single connected component of
its metamour graph induces a disconnected subgraph, yet its metamour graph has `3` connected
components (not `2`) and the two-component metamour-respecting cut `{x | x.1 = 0 ∨ x.1 = 1}`
induces a connected subgraph. -/
theorem not_literal_thm_kmmr_single_component_three_three_three :
    (cycleComplJoin ![3, 3, 3]).Connected ∧
      IsMetamourRegular (cycleComplJoin ![3, 3, 3]) 2 ∧
      maxMetamourDegree (cycleComplJoin ![3, 3, 3]) = 2 ∧
      ¬(metamourGraph (cycleComplJoin ![3, 3, 3])).Connected ∧
      (∀ C : (metamourGraph (cycleComplJoin ![3, 3, 3])).ConnectedComponent,
        ¬((cycleComplJoin ![3, 3, 3]).induce C.supp).Connected) ∧
      Nat.card (metamourGraph (cycleComplJoin ![3, 3, 3])).ConnectedComponent = 3 ∧
      (∃ U : Set (Σ i : Fin 3, Fin (![3, 3, 3] i)),
        IsMetamourCut (cycleComplJoin ![3, 3, 3]) U ∧
          ((cycleComplJoin ![3, 3, 3]).induce U).Connected) := by
  let K333 := cycleComplJoin ![3, 3, 3]
  have hconn : K333.Connected := connected_cycleComplJoin_of_two_le (by decide) (by decide)
  have hreg : IsMetamourRegular K333 2 := isMetamourRegular_cycleComplJoin (by decide) (by decide)
  have : Nonempty (Σ i : Fin 3, Fin (![3, 3, 3] i)) := hconn.nonempty
  have hmax : maxMetamourDegree K333 = 2 := hreg.maxMetamourDegree_eq
  have hM_sum : metamourGraph K333 = sigmaSum fun i : Fin 3 ↦ cycleGraph (![3, 3, 3] i) :=
    metamourGraph_cycleComplJoin_eq_sigmaSum (by decide) (by decide) (by decide)
  have hreach : ∀ x y : Σ i : Fin 3, Fin (![3, 3, 3] i),
      (metamourGraph K333).Reachable x y ↔ x.1 = y.1 := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    rw [hM_sum]
    refine ⟨fun ⟨p⟩ ↦ sigmaSum_walk_fst_eq p, fun hij ↦ ?_⟩
    subst hij
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable (sigmaSum_adj.mpr ⟨rfl, adj_cycleGraph_bang333 i u v huv⟩)
  let x0 : Σ i : Fin 3, Fin (![3, 3, 3] i) := ⟨0, ⟨0, by decide⟩⟩
  let x1 : Σ i : Fin 3, Fin (![3, 3, 3] i) := ⟨1, ⟨0, by decide⟩⟩
  let x2 : Σ i : Fin 3, Fin (![3, 3, 3] i) := ⟨2, ⟨0, by decide⟩⟩
  have hM_disc : ¬(metamourGraph K333).Connected := fun hc ↦ by
    have hr : (metamourGraph K333).Reachable x0 x1 := hc _ _
    exact (by decide : (0 : Fin 3) ≠ 1) ((hreach _ _).mp hr)
  let mkC : Fin 3 → (metamourGraph K333).ConnectedComponent := fun i ↦
    (metamourGraph K333).connectedComponentMk ⟨i, ⟨0, by fin_cases i <;> decide⟩⟩
  have hmkC_bij : Function.Bijective mkC :=
    ⟨fun i j hij ↦ (hreach _ _).mp (ConnectedComponent.eq.mp hij),
     fun C ↦ C.ind fun ⟨i, _⟩ ↦ ⟨i, ConnectedComponent.eq.mpr ((hreach _ _).mpr rfl)⟩⟩
  have h3 : Nat.card (metamourGraph K333).ConnectedComponent = 3 := by
    rw [← Nat.card_congr (Equiv.ofBijective mkC hmkC_bij), Nat.card_fin]
  have hdisc : ∀ C : (metamourGraph K333).ConnectedComponent,
      ¬(K333.induce C.supp).Connected := by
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
    have hno_walk : ∀ (a b : (mkC i).supp), (K333.induce (mkC i).supp).Walk a b → a = b := by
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
        · exact not_adj_compl_cycleGraph_bang333 y.1.1 (heq_i ▸ x.1.2) y.1.2 hc_adj
    obtain ⟨p⟩ := hc v0 v1
    exact hv_ne (hno_walk v0 v1 p)
  let U : Set (Σ i : Fin 3, Fin (![3, 3, 3] i)) := {x | x.1 = 0 ∨ x.1 = 1}
  have hU_cut : IsMetamourCut K333 U := by
    refine isMetamourCut_iff.mpr ⟨⟨x0, Or.inl rfl⟩, ⟨x2, ?_⟩, fun u hu v hr ↦ ?_⟩
    · simp [U, x2]
    · have huv : u.1 = v.1 := (hreach u v).mp hr
      simpa [U, ← huv] using hu
  have hU_conn : (K333.induce U).Connected := by
    let a0 : U := ⟨x0, Or.inl rfl⟩
    let a1 : U := ⟨x1, Or.inr rfl⟩
    have : Nonempty U := ⟨a0⟩
    have hadj01 : (K333.induce U).Adj a0 a1 :=
      induce_adj.mpr (cycleComplJoin_adj.mpr (Or.inl (by decide)))
    have hreach_a0 : ∀ x : U, (K333.induce U).Reachable a0 x := fun x ↦ by
      rcases x.2 with hx0 | hx1
      · have hadj1x : (K333.induce U).Adj a1 x :=
          induce_adj.mpr (cycleComplJoin_adj.mpr (Or.inl (by dsimp [a1, x1]; rw [hx0]; decide)))
        exact hadj01.reachable.trans hadj1x.reachable
      · have hadj0x : (K333.induce U).Adj a0 x :=
          induce_adj.mpr (cycleComplJoin_adj.mpr (Or.inl (by dsimp [a0, x0]; rw [hx1]; decide)))
        exact hadj0x.reachable
    exact ⟨fun x y ↦ (hreach_a0 x).symm.trans (hreach_a0 y)⟩
  exact ⟨hconn, hreg, hmax, hM_disc, hdisc, h3, U, hU_cut, hU_conn⟩

private def isEvenBlockH44a (x : Fin 8) : Bool :=
  x.val / 2 == 0 || x.val / 2 == 2

private lemma metamourGraph_graphH44a_block_step :
    ∀ a b : Fin 8, (metamourGraph graphH44a).Adj a b →
      isEvenBlockH44a a = isEvenBlockH44a b := by
  decide

private lemma metamourGraph_graphH44a_walk_block {u v : Fin 8}
    (p : (metamourGraph graphH44a).Walk u v) :
    isEvenBlockH44a u = isEvenBlockH44a v := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (metamourGraph_graphH44a_block_step _ _ hadj).trans ih

private def witnessMetamourH44a (u : Fin 8) : Fin 8 :=
  if u.val < 2 then 4
  else if u.val < 4 then 6
  else if u.val < 6 then 0
  else 2

private lemma componentCutGraph_graphH44a_adj_aux1 :
    ∀ u v : Fin 8, graphH44a.Adj u v → isEvenBlockH44a u = isEvenBlockH44a v →
      u ≠ v ∧ u.val / 2 = v.val / 2 := by
  decide

private lemma componentCutGraph_graphH44a_adj_aux2 :
    ∀ u v : Fin 8, u ≠ v → u.val / 2 = v.val / 2 →
      graphH44a.Adj u v ∧
        (metamourGraph graphH44a).Adj u (witnessMetamourH44a u) ∧
        (metamourGraph graphH44a).Adj (witnessMetamourH44a u) v := by
  decide

private lemma componentCutGraph_graphH44a_adj_iff {u v : Fin 8} :
    (componentCutGraph graphH44a).Adj u v ↔ u ≠ v ∧ u.val / 2 = v.val / 2 := by
  rw [componentCutGraph_adj]
  refine ⟨fun ⟨hadj, ⟨p⟩⟩ ↦
    componentCutGraph_graphH44a_adj_aux1 u v hadj (metamourGraph_graphH44a_walk_block p),
    fun ⟨hne, hdiv⟩ ↦ ?_⟩
  obtain ⟨hadj, h1, h2⟩ := componentCutGraph_graphH44a_adj_aux2 u v hne hdiv
  exact ⟨hadj, h1.reachable.trans h2.reachable⟩

private lemma componentCutGraph_graphH44a_walk_div {u v : Fin 8}
    (p : (componentCutGraph graphH44a).Walk u v) : u.val / 2 = v.val / 2 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (componentCutGraph_graphH44a_adj_iff.mp hadj).2.trans ih

private lemma componentCutGraph_graphH44a_reachable_iff {u v : Fin 8} :
    (componentCutGraph graphH44a).Reachable u v ↔ u.val / 2 = v.val / 2 := by
  refine ⟨fun ⟨p⟩ ↦ componentCutGraph_graphH44a_walk_div p, fun hdiv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · exact (componentCutGraph_graphH44a_adj_iff.mpr ⟨huv, hdiv⟩).reachable

/-- Explicit counterexample on `graphH44a` ($n = 8$, $k = 2$): `graphH44a` satisfies all standing
hypotheses of the disconnected-metamour cut branch (`graphH44a.Connected`,
`IsMetamourRegular graphH44a 2`, `maxMetamourDegree graphH44a = 2`, disconnected
`metamourGraph graphH44a`, and every metamour-respecting cut inducing a disconnected subgraph), yet:
1. two distinct connected components of `componentCutGraph graphH44a` contain vertices sharing a
   common neighbor in `graphH44a` without their vertices being metamours (because those components
   are adjacent in `graphH44a`); and
2. a connected component `C₁` of `componentCutGraph graphH44a` (with an internal edge) is adjacent
   to another component `C₂` of size `2 = 2 - 0` while `SetAdj graphH44a C₁.supp C.supp` holds for
   `3 > 0 + 2` components `C` when `C = C₁` is not excluded. -/
theorem not_literal_thm_kmmr_adj_common_neighbor_graphH44a :
    (graphH44a.Connected ∧ IsMetamourRegular graphH44a 2 ∧ maxMetamourDegree graphH44a = 2) ∧
      ¬(metamourGraph graphH44a).Connected ∧
      (∀ U : Set (Fin 8), IsMetamourCut graphH44a U → ¬(graphH44a.induce U).Connected) ∧
      (∃ C₁ C₂ : (componentCutGraph graphH44a).ConnectedComponent,
        C₁ ≠ C₂ ∧
          (∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ w : Fin 8, graphH44a.Adj u w ∧ graphH44a.Adj w v) ∧
          ¬∀ x ∈ C₁.supp, ∀ y ∈ C₂.supp, IsMetamour graphH44a x y) ∧
      (∃ C₁ C₂ : (componentCutGraph graphH44a).ConnectedComponent,
        C₁ ≠ C₂ ∧ SetAdj graphH44a C₁.supp C₂.supp ∧ Nat.card C₂.supp = 2 - 0 ∧
          ¬Nat.card {C : (componentCutGraph graphH44a).ConnectedComponent |
            SetAdj graphH44a C₁.supp C.supp} ≤ 0 + 2) := by
  have hconn := connected_graphH44a
  have hreg := isMetamourRegular_graphH44a
  have hmax : maxMetamourDegree graphH44a = 2 := hreg.maxMetamourDegree_eq
  have hM_disc := not_connected_metamourGraph_graphH44a
  have hcut : ∀ U : Set (Fin 8), IsMetamourCut graphH44a U → ¬(graphH44a.induce U).Connected := by
    rcases metamourGraph_eq_compl_trichotomy hconn with hM | ⟨_, hcompl, _⟩ | ⟨_, _, hc⟩
    · exact False.elim (hM_disc hM)
    · exact False.elim (metamourGraph_lt_compl_graphH44a.ne hcompl)
    · exact hc
  let C0 := (componentCutGraph graphH44a).connectedComponentMk 0
  let C2 := (componentCutGraph graphH44a).connectedComponentMk 2
  let C4 := (componentCutGraph graphH44a).connectedComponentMk 4
  have h0_mem : (0 : Fin 8) ∈ C0.supp := (C0.mem_supp_iff _).mpr rfl
  have h2_mem : (2 : Fin 8) ∈ C2.supp := (C2.mem_supp_iff _).mpr rfl
  have h3_mem : (3 : Fin 8) ∈ C2.supp :=
    (C2.mem_supp_iff _).mpr
      (ConnectedComponent.eq.mpr (componentCutGraph_graphH44a_reachable_iff.mpr rfl))
  have h4_mem : (4 : Fin 8) ∈ C4.supp := (C4.mem_supp_iff _).mpr rfl
  have hne_02 : C0 ≠ C2 := fun h ↦ by
    have := componentCutGraph_graphH44a_reachable_iff.mp (ConnectedComponent.eq.mp h)
    omega
  have hne_04 : C0 ≠ C4 := fun h ↦ by
    have := componentCutGraph_graphH44a_reachable_iff.mp (ConnectedComponent.eq.mp h)
    omega
  have hne_24 : C2 ≠ C4 := fun h ↦ by
    have := componentCutGraph_graphH44a_reachable_iff.mp (ConnectedComponent.eq.mp h)
    omega
  have hpart1 : ∃ C₁ C₂ : (componentCutGraph graphH44a).ConnectedComponent,
      C₁ ≠ C₂ ∧
        (∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, ∃ w : Fin 8, graphH44a.Adj u w ∧ graphH44a.Adj w v) ∧
        ¬∀ x ∈ C₁.supp, ∀ y ∈ C₂.supp, IsMetamour graphH44a x y := by
    refine ⟨C0, C2, hne_02, ⟨0, h0_mem, 2, h2_mem, 1, by decide, by decide⟩, fun hall ↦ ?_⟩
    exact (by decide : ¬IsMetamour graphH44a 0 2) (hall 0 h0_mem 2 h2_mem)
  have hpart2 : ∃ C₁ C₂ : (componentCutGraph graphH44a).ConnectedComponent,
      C₁ ≠ C₂ ∧ SetAdj graphH44a C₁.supp C₂.supp ∧ Nat.card C₂.supp = 2 - 0 ∧
        ¬Nat.card {C : (componentCutGraph graphH44a).ConnectedComponent |
          SetAdj graphH44a C₁.supp C.supp} ≤ 0 + 2 := by
    have hadj_20 : SetAdj graphH44a C2.supp C0.supp :=
      setAdj_iff.mpr ⟨2, h2_mem, 0, h0_mem, by decide⟩
    have hadj_22 : SetAdj graphH44a C2.supp C2.supp :=
      setAdj_iff.mpr ⟨2, h2_mem, 3, h3_mem, by decide⟩
    have hadj_24 : SetAdj graphH44a C2.supp C4.supp :=
      setAdj_iff.mpr ⟨2, h2_mem, 4, h4_mem, by decide⟩
    have hsupp0 : C0.supp = ({0, 1} : Set (Fin 8)) := by
      ext x
      rw [C0.mem_supp_iff, ConnectedComponent.eq, componentCutGraph_graphH44a_reachable_iff]
      fin_cases x <;> decide
    have hcard0 : Nat.card C0.supp = 2 - 0 := by
      rw [hsupp0, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
    let f : Fin 3 → {C : (componentCutGraph graphH44a).ConnectedComponent |
        SetAdj graphH44a C2.supp C.supp} :=
      ![⟨C0, hadj_20⟩, ⟨C2, hadj_22⟩, ⟨C4, hadj_24⟩]
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;>
        simp [f, hne_02, hne_02.symm, hne_04, hne_04.symm, hne_24, hne_24.symm] at hval ⊢
    have hfin : Finite {C : (componentCutGraph graphH44a).ConnectedComponent |
        SetAdj graphH44a C2.supp C.supp} := Subtype.finite
    have h3_le : 3 ≤ Nat.card {C : (componentCutGraph graphH44a).ConnectedComponent |
        SetAdj graphH44a C2.supp C.supp} := by
      simpa using Nat.card_le_card_of_injective f hf_inj
    exact ⟨C2, C0, hne_02.symm, hadj_20, hcard0, by omega⟩
  exact ⟨⟨hconn, hreg, hmax⟩, hM_disc, hcut, hpart1, hpart2⟩

end Papers.arxiv_2005_14121
