module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordality of
   locally semicomplete and weakly quasi-transitive digraphs", arXiv:2008.03568,
   https://arxiv.org/abs/2008.03568, DOI: https://doi.org/10.1016/j.disc.2021.112362. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.LocalSemicomplete.Chordal
public import PaperLib.Combinatorics.Digraph.QuasiTransitive.Decomposition
public import PaperLib.Combinatorics.Digraph.WeaklyQuasiTransitive.Defs

/-!
# Section 1 Definitions, Basic Observations, Figures 1–2, and Background Theorems

This module formalizes Section 1 of `main.tex` (lines 164–399)
on canonical `Digraph` and `SimpleGraph` carriers under the standard Lean axioms:

1. **Basic definitions and Section 1 observations**:
   - Loopless digraphs (`Digraph.IsLoopless`), symmetric-arc spanning subdigraph `S(D)`
     (`Digraph.symmPart`), oriented graphs (`Digraph.IsOriented`), symmetric digraphs
     (`Digraph.IsSymmetric`), neighborhoods (`Digraph.inNeighborSet`, `Digraph.outNeighborSet`),
     di-simplicial vertices (`Digraph.IsDiSimplicial`), chordal digraphs (`Digraph.IsChordal`),
     and perfect elimination orderings (`Digraph.IsPerfectElimination`, `chordal_exists_peo`).
   - Symmetric digraphs, simplicial vertices, chordal graphs, and Golumbic's induced-cycle
     characterization (`symmetric_isDiSimplicial_iff_isSimplicial`,
     `symmetric_isChordal_iff_graph`, `symmetric_isChordal_iff_no_induced_cycle_ge_four`).
   - Transitive oriented graphs (`Digraph.IsTransitiveOriented`) and their equivalence with
     oriented graphs in which every vertex is di-simplicial
     (`oriented_isTrans_iff_forall_isDiSimplicial`).
   - Directed cycles (`directedCycle_asym_locallySemicomplete_not_chordal`) as locally
     semicomplete non-chordal digraphs (and non-semicomplete for length at least four).
   - Synchronous neighbors (`Digraph.AreSyncNeighbors`), asynchronous neighbors
     (`Digraph.AreAsyncNeighbors`), and weakly quasi-transitive digraphs
     (`Digraph.IsWeaklyQuasiTransitive`, `isSymmetric_forall_syncNeighbors`,
     `forall_syncNeighbors_implies_isWeaklyQuasiTransitive`).
2. **Figure 1 and Meister–Telle Theorem**:
   `HasForbiddenFigureOne`, `forbiddenFigureOne_semicomplete_not_chordal`, and `theorem_basic`.
3. **Figure 2 containment hierarchy and separation witnesses**:
   individual class inclusions, `containment_hierarchy_diagram`,
   `wqt_incomparable_locallySemicomplete`, and `wqt_hierarchy_strictness_witnesses`.
4. **Digraph substitution (`Digraph.subst`) and Bang–Jensen–Huang Theorem**:
   `theorem_qtd_non_strong`, `theorem_qtd_strong`, and `theorem_qtd`.
-/

public section

namespace Papers.arxiv_2008_03568

open Digraph

/-! ### 1. Basic Equivalences, Elimination Orderings, and Directed Cycles -/

section SectionOneBasic

variable {V : Type*}

/-- Every finite chordal digraph admits a perfect elimination ordering, and conversely any finite
digraph admitting a perfect elimination ordering is chordal. -/
theorem chordal_exists_peo [Fintype V] (D : Digraph V) :
    D.IsChordal ↔ ∃ σ : Fin (Fintype.card V) ≃ V, D.IsPerfectElimination σ :=
  isChordal_iff_exists_isPerfectElimination

/-- Finite (`[Finite V]`) form of `chordal_exists_peo` using `Nat.card V`. -/
theorem chordal_exists_peo_finite [Finite V] (D : Digraph V) :
    D.IsChordal ↔ ∃ σ : Fin (Nat.card V) ≃ V, D.IsPerfectElimination σ := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact isChordal_iff_exists_isPerfectElimination

/-- A finite digraph is chordal if and only if its vertices admit an ordering `v₁, ..., vₙ` such
that each `vᵢ` is di-simplicial in the subdigraph induced by `vᵢ, ..., vₙ`. -/
theorem chordal_exists_ordering_induce [Fintype V] (D : Digraph V) :
    D.IsChordal ↔ ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        (D.induce {v : V | ∃ r : Fin (Fintype.card V), i ≤ r ∧ σ r = v}).IsDiSimplicial
          ⟨σ i, ⟨i, le_rfl, rfl⟩⟩ :=
  isChordal_iff_exists_isPerfectElimination.trans
    (exists_congr fun σ ↦ isPerfectElimination_iff_forall_isDiSimplicial_induce σ)

/-- In a symmetric digraph, di-simplicial vertices coincide with simplicial vertices of its
underlying simple graph. -/
theorem symmetric_isDiSimplicial_iff_isSimplicial {D : Digraph V} (hsymm : D.IsSymmetric)
    (v : V) : D.IsDiSimplicial v ↔ D.toSimpleGraphInclusive.IsSimplicial v :=
  isDiSimplicial_iff_isSimplicial_toSimpleGraphInclusive hsymm v

/-- A finite symmetric digraph is chordal if and only if its underlying simple graph is
chordal. -/
theorem symmetric_isChordal_iff_graph [Finite V] {D : Digraph V} (hsymm : D.IsSymmetric) :
    D.IsChordal ↔ D.toSimpleGraphInclusive.IsChordal :=
  isChordal_iff_isChordal_toSimpleGraphInclusive hsymm

/-- Golumbic's cycle characterization for symmetric digraphs: a finite symmetric digraph is
chordal if and only if its underlying simple graph contains no induced cycle of length at least
four. -/
theorem symmetric_isChordal_iff_no_induced_cycle_ge_four [Finite V] {D : Digraph V}
    (hsymm : D.IsSymmetric) :
    D.IsChordal ↔
      ∀ m : ℕ, 4 ≤ m → IsEmpty (SimpleGraph.cycleGraph m ↪g D.toSimpleGraphInclusive) :=
  isChordal_iff_forall_isEmpty_cycleGraph_embedding_of_isSymmetric hsymm

/-- Induced-directed-cycle form of Golumbic's characterization for finite symmetric digraphs. -/
theorem symmetric_isChordal_iff_no_induced_directed_cycle_ge_four [Finite V] {D : Digraph V}
    (hsymm : D.IsSymmetric) :
    D.IsChordal ↔ ¬ ∃ C : List V, D.IsInducedDirectedCycle C ∧ 4 ≤ C.length :=
  isChordal_iff_not_exists_isInducedDirectedCycle_four_le_of_isSymmetric hsymm

/-- Golumbic's cycle characterization for simple graphs: a simple graph is chordal if and only if
it contains no induced cycle of length at least four. -/
theorem simpleGraph_isChordal_iff_no_induced_cycle_ge_four (G : SimpleGraph V) :
    G.IsChordal ↔ ∀ m : ℕ, 4 ≤ m → IsEmpty (SimpleGraph.cycleGraph m ↪g G) :=
  SimpleGraph.isChordal_iff_forall_isEmpty_cycleGraph_embedding

/-- An oriented graph has transitive adjacency if and only if every vertex is di-simplicial. -/
theorem oriented_isTrans_iff_forall_isDiSimplicial {D : Digraph V} (hor : D.IsOriented) :
    IsTrans V D.Adj ↔ ∀ v : V, D.IsDiSimplicial v :=
  hor.isTrans_iff_forall_isDiSimplicial

/-- A digraph is transitive oriented if and only if it is oriented and every vertex is
di-simplicial. -/
theorem isTransitiveOriented_iff_oriented_forall_isDiSimplicial (D : Digraph V) :
    D.IsTransitiveOriented ↔ D.IsOriented ∧ ∀ v : V, D.IsDiSimplicial v :=
  isTransitiveOriented_iff_isOriented_and_forall_isDiSimplicial

/-- Any directed cycle of length `n ≥ 3` consisting of non-symmetric arcs (`directedCycle n`) is
loopless, oriented, locally semicomplete, and not chordal; when `n ≥ 4`, it is also not
semicomplete. -/
theorem directedCycle_asym_locallySemicomplete_not_chordal {n : ℕ} (hn : 3 ≤ n) :
    (directedCycle n).IsLoopless ∧
      (directedCycle n).IsOriented ∧
      (directedCycle n).IsLocallySemicomplete ∧
      ¬ (directedCycle n).IsChordal ∧
      (4 ≤ n → ¬ (directedCycle n).IsSemicomplete) := by
  have hL : (directedCycle n).IsLoopless := isLoopless_directedCycle (by omega)
  have hor : (directedCycle n).IsOriented := by
    intro u v huv hvu
    rw [directedCycle_adj] at huv hvu
    by_cases hu : u.val + 1 < n <;> by_cases hv : v.val + 1 < n
    · rw [Nat.mod_eq_of_lt hu] at huv
      rw [Nat.mod_eq_of_lt hv] at hvu
      omega
    · rw [Nat.mod_eq_of_lt hu] at huv
      rw [show v.val + 1 = n by omega, Nat.mod_self] at hvu
      omega
    · rw [show u.val + 1 = n by omega, Nat.mod_self] at huv
      rw [Nat.mod_eq_of_lt hv] at hvu
      omega
    · rw [show u.val + 1 = n by omega, Nat.mod_self] at huv
      rw [show v.val + 1 = n by omega, Nat.mod_self] at hvu
      omega
  have hlsc : (directedCycle n).IsLocallySemicomplete :=
    (isLocallySemicomplete_iff_of_isLoopless hL).mpr
      ⟨fun v u w hne huv hwv ↦ by
        rw [directedCycle_adj] at huv hwv
        by_cases hu : u.val + 1 < n <;> by_cases hw : w.val + 1 < n
        · rw [Nat.mod_eq_of_lt hu] at huv
          rw [Nat.mod_eq_of_lt hw] at hwv
          exact (hne (Fin.ext (by omega))).elim
        · rw [Nat.mod_eq_of_lt hu] at huv
          rw [show w.val + 1 = n by omega, Nat.mod_self] at hwv
          omega
        · rw [show u.val + 1 = n by omega, Nat.mod_self] at huv
          rw [Nat.mod_eq_of_lt hw] at hwv
          omega
        · exact (hne (Fin.ext (by omega))).elim,
      fun v u w hne hvu hvw ↦ by
        rw [directedCycle_adj] at hvu hvw
        exact (hne (Fin.ext (hvu.symm.trans hvw))).elim⟩
  have hnc : ¬ (directedCycle n).IsChordal := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    refine not_isChordal_of_forall_not_isDiSimplicial fun v hv ↦ ?_
    let uVal : ℕ := if v.val = 0 then n - 1 else v.val - 1
    let wVal : ℕ := if v.val + 1 < n then v.val + 1 else 0
    have huLt : uVal < n := by dsimp only [uVal]; split_ifs <;> omega
    have hwLt : wVal < n := by dsimp only [wVal]; split_ifs <;> omega
    let u : Fin n := ⟨uVal, huLt⟩
    let w : Fin n := ⟨wVal, hwLt⟩
    have huv : (directedCycle n).Adj u v := by
      rw [directedCycle_adj]
      change (uVal + 1) % n = v.val
      dsimp only [uVal]
      split_ifs with h
      · rw [show n - 1 + 1 = n by omega, Nat.mod_self, h]
      · rw [show v.val - 1 + 1 = v.val by omega, Nat.mod_eq_of_lt v.isLt]
    have hvw : (directedCycle n).Adj v w := by
      rw [directedCycle_adj]
      change (v.val + 1) % n = wVal
      dsimp only [wVal]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [show v.val + 1 = n by omega, Nat.mod_self]
    have hne : u ≠ w := by
      intro heq
      have hval : uVal = wVal := congrArg Fin.val heq
      dsimp only [uVal, wVal] at hval
      split_ifs at hval <;> omega
    have huw : (directedCycle n).Adj u w := hv huv hvw hne
    rw [directedCycle_adj] at huv huw
    have hvw_eq : v.val = wVal := huv.symm.trans huw
    dsimp only [wVal] at hvw_eq
    split_ifs at hvw_eq <;> omega
  have hns : 4 ≤ n → ¬ (directedCycle n).IsSemicomplete := by
    intro h4 hsemi
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
    rcases hsemi.adj_or_adj hne with h02 | h20
    · rw [directedCycle_adj] at h02
      dsimp at h02
      rw [Nat.mod_eq_of_lt (by omega)] at h02
      omega
    · rw [directedCycle_adj] at h20
      dsimp at h20
      rw [Nat.mod_eq_of_lt (by omega)] at h20
      omega
  exact ⟨hL, hor, hlsc, hnc, hns⟩

/-- In a symmetric digraph, every pair of neighbors of any vertex is synchronous. -/
theorem isSymmetric_forall_syncNeighbors {D : Digraph V} (hsymm : D.IsSymmetric) :
    ∀ ⦃v u w : V⦄,
      D.toSimpleGraphInclusive.Adj v u → D.toSimpleGraphInclusive.Adj v w →
        D.AreSyncNeighbors v u w := by
  intro v u w hvu hvw
  have hu := ((toSimpleGraphInclusive_adj D v u).mp hvu).2
  have hw := ((toSimpleGraphInclusive_adj D v w).mp hvw).2
  rw [areSyncNeighbors_iff_adj]
  exact ⟨hu.symm,
    ⟨fun _ ↦ hw.elim (@hsymm v w) id, fun _ ↦ hu.elim (@hsymm v u) id⟩,
    ⟨fun _ ↦ hw.elim id (@hsymm w v), fun _ ↦ hu.elim id (@hsymm u v)⟩⟩

/-- Any digraph in which every pair of neighbors of any vertex is synchronous is weakly
quasi-transitive. -/
theorem forall_syncNeighbors_implies_isWeaklyQuasiTransitive {D : Digraph V}
    (h : ∀ ⦃v u w : V⦄,
      D.toSimpleGraphInclusive.Adj v u → D.toSimpleGraphInclusive.Adj v w →
        D.AreSyncNeighbors v u w) :
    D.IsWeaklyQuasiTransitive := by
  intro v u w ha
  rw [areAsyncNeighbors_iff] at ha
  exact (ha.2.2 (h ha.1 ha.2.1)).elim

end SectionOneBasic

/-! ### 2. Figure 1 Forbidden Subdigraphs and Meister–Telle Theorem -/

section FigureOneAndMeisterTelle

variable {V : Type*}

/-- A digraph `D` contains one of the four forbidden semicomplete subdigraphs
(`forbiddenSemA`, `forbiddenSemB`, `forbiddenSemC`, `cycTournamentFinThree`) as an induced
subdigraph. -/
def HasForbiddenFigureOne (D : Digraph V) : Prop :=
  Nonempty (forbiddenSemA.Embedding D) ∨ Nonempty (forbiddenSemB.Embedding D) ∨
    Nonempty (forbiddenSemC.Embedding D) ∨ Nonempty (cycTournamentFinThree.Embedding D)

/-- Definitional unfolding of `HasForbiddenFigureOne`. -/
lemma hasForbiddenFigureOne_def (D : Digraph V) :
    HasForbiddenFigureOne D =
      (Nonempty (forbiddenSemA.Embedding D) ∨ Nonempty (forbiddenSemB.Embedding D) ∨
        Nonempty (forbiddenSemC.Embedding D) ∨ Nonempty (cycTournamentFinThree.Embedding D)) := by
  rw [HasForbiddenFigureOne]

/-- Equivalence unfolding `HasForbiddenFigureOne`. -/
theorem hasForbiddenFigureOne_iff {D : Digraph V} :
    HasForbiddenFigureOne D ↔
      Nonempty (forbiddenSemA.Embedding D) ∨ Nonempty (forbiddenSemB.Embedding D) ∨
        Nonempty (forbiddenSemC.Embedding D) ∨ Nonempty (cycTournamentFinThree.Embedding D) := by
  rw [HasForbiddenFigureOne]

/-- Absence of the forbidden semicomplete induced subdigraphs coincides with
`Digraph.IsForbiddenSemicompleteFree`. -/
@[simp] theorem not_hasForbiddenFigureOne_iff {D : Digraph V} :
    ¬ HasForbiddenFigureOne D ↔ D.IsForbiddenSemicompleteFree := by
  rw [hasForbiddenFigureOne_iff, isForbiddenSemicompleteFree_iff]
  simp only [not_or, not_nonempty_iff]

/-- Containing one of the four forbidden semicomplete induced subdigraphs is equivalent to not
being `IsForbiddenSemicompleteFree`. -/
theorem hasForbiddenFigureOne_iff_not_isForbiddenSemicompleteFree {D : Digraph V} :
    HasForbiddenFigureOne D ↔ ¬ D.IsForbiddenSemicompleteFree := by
  rw [← not_hasForbiddenFigureOne_iff, not_not]

/-- Each of the four forbidden semicomplete digraphs (`forbiddenSemA`, `forbiddenSemB`,
`forbiddenSemC`, and `cycTournamentFinThree`) is loopless, semicomplete, and not chordal. -/
theorem forbiddenFigureOne_semicomplete_not_chordal :
    (forbiddenSemA.IsLoopless ∧ forbiddenSemA.IsSemicomplete ∧ ¬ forbiddenSemA.IsChordal) ∧
      (forbiddenSemB.IsLoopless ∧ forbiddenSemB.IsSemicomplete ∧ ¬ forbiddenSemB.IsChordal) ∧
      (forbiddenSemC.IsLoopless ∧ forbiddenSemC.IsSemicomplete ∧ ¬ forbiddenSemC.IsChordal) ∧
      (cycTournamentFinThree.IsLoopless ∧ cycTournamentFinThree.IsSemicomplete ∧
        ¬ cycTournamentFinThree.IsChordal) :=
  ⟨⟨isLoopless_forbiddenSemA, isSemicomplete_forbiddenSemA, not_isChordal_forbiddenSemA⟩,
   ⟨isLoopless_forbiddenSemB, isSemicomplete_forbiddenSemB, not_isChordal_forbiddenSemB⟩,
   ⟨isLoopless_forbiddenSemC, isSemicomplete_forbiddenSemC, not_isChordal_forbiddenSemC⟩,
   ⟨isTournament_cycTournamentFinThree.isLoopless,
     isTournament_cycTournamentFinThree.isSemicomplete, not_isChordal_cycTournamentFinThree⟩⟩

/-- **Meister–Telle Theorem**: a finite semicomplete digraph `D` is chordal if and only
if its symmetric arc subdigraph `D.symmPart` is chordal and `D` contains none of the four
forbidden semicomplete digraphs as an induced subdigraph. -/
theorem theorem_basic [Finite V] {D : Digraph V} (hsemi : D.IsSemicomplete) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne D :=
  (hsemi.isChordal_iff).trans (and_congr_right fun _ ↦ not_hasForbiddenFigureOne_iff.symm)

end FigureOneAndMeisterTelle

/-! ### 3. Figure 2 Containment Hierarchy and Separation Witnesses -/

section HierarchyDiagram

variable {V : Type*} {D : Digraph V}

/-- Every transitive oriented graph is chordal. -/
theorem transitiveOriented_isChordal (hD : D.IsTransitiveOriented) : D.IsChordal :=
  hD.isChordal

/-- Every transitive oriented graph is quasi-transitive. -/
theorem transitiveOriented_isQuasiTransitive (hD : D.IsTransitiveOriented) :
    D.IsQuasiTransitive :=
  hD.isQuasiTransitive

/-- Every semicomplete digraph is locally semicomplete. -/
theorem semicomplete_isLocallySemicomplete (hD : D.IsSemicomplete) : D.IsLocallySemicomplete :=
  hD.isLocallySemicomplete

/-- Every semicomplete digraph is quasi-transitive. -/
theorem semicomplete_isQuasiTransitive (hD : D.IsSemicomplete) : D.IsQuasiTransitive :=
  hD.isQuasiTransitive

/-- Every semicomplete digraph is extended semicomplete. -/
theorem semicomplete_isExtendedSemicomplete (hD : D.IsSemicomplete) :
    D.IsExtendedSemicomplete :=
  hD.isExtendedSemicomplete

/-- Substituting an independent set for each vertex of a weakly quasi-transitive digraph yields
a weakly quasi-transitive digraph. -/
theorem subst_bot_isWeaklyQuasiTransitive {I : Type*} {W : I → Type*} {D : Digraph I}
    (hD : D.IsWeaklyQuasiTransitive) :
    (D.subst fun i ↦ (⊥ : Digraph (W i))).IsWeaklyQuasiTransitive :=
  subst_isWeaklyQuasiTransitive hD fun _ ↦ isWeaklyQuasiTransitive_bot

/-- Every quasi-transitive digraph is weakly quasi-transitive. -/
theorem quasiTransitive_isWeaklyQuasiTransitive (hD : D.IsQuasiTransitive) :
    D.IsWeaklyQuasiTransitive :=
  hD.isWeaklyQuasiTransitive

/-- Every extended semicomplete digraph is weakly quasi-transitive. -/
theorem extendedSemicomplete_isWeaklyQuasiTransitive (hD : D.IsExtendedSemicomplete) :
    D.IsWeaklyQuasiTransitive :=
  hD.isWeaklyQuasiTransitive

/-- Every symmetric digraph is weakly quasi-transitive. -/
theorem symmetric_isWeaklyQuasiTransitive (hD : D.IsSymmetric) : D.IsWeaklyQuasiTransitive :=
  hD.isWeaklyQuasiTransitive

/-- **Containment Hierarchy**: all inclusions among chordal, locally semicomplete, weakly
quasi-transitive, quasi-transitive, extended semicomplete, symmetric, transitive oriented, and
semicomplete digraphs. -/
theorem containment_hierarchy_diagram (D : Digraph V) :
    (D.IsTransitiveOriented → D.IsChordal ∧ D.IsQuasiTransitive) ∧
      (D.IsSemicomplete → D.IsLocallySemicomplete ∧ D.IsQuasiTransitive ∧
        D.IsExtendedSemicomplete) ∧
      (D.IsQuasiTransitive → D.IsWeaklyQuasiTransitive) ∧
      (D.IsExtendedSemicomplete → D.IsWeaklyQuasiTransitive) ∧
      (D.IsSymmetric → D.IsWeaklyQuasiTransitive) :=
  ⟨fun h ↦ ⟨h.isChordal, h.isQuasiTransitive⟩,
   fun h ↦ ⟨h.isLocallySemicomplete, h.isQuasiTransitive, h.isExtendedSemicomplete⟩,
   IsQuasiTransitive.isWeaklyQuasiTransitive,
   IsExtendedSemicomplete.isWeaklyQuasiTransitive,
   IsSymmetric.isWeaklyQuasiTransitive⟩

/-- The class of weakly quasi-transitive digraphs is incomparable with the class of locally
semicomplete digraphs, separated by `wqtStrictFinFive` and `directedCycle 4`. -/
theorem wqt_incomparable_locallySemicomplete :
    (wqtStrictFinFive.IsLoopless ∧ wqtStrictFinFive.IsWeaklyQuasiTransitive ∧
      ¬ wqtStrictFinFive.IsLocallySemicomplete) ∧
      ((directedCycle 4).IsLoopless ∧ (directedCycle 4).IsLocallySemicomplete ∧
        ¬ (directedCycle 4).IsWeaklyQuasiTransitive) := by
  obtain ⟨hw1, _, hw3⟩ := exists_wqt_hierarchy_witnesses
  exact ⟨⟨hw1.1, hw1.2.1, hw1.2.2.2.2.2⟩,
    ⟨isLoopless_directedCycle (by decide), hw3.1, hw3.2⟩⟩

/-- Strictness and separation witnesses for the weakly quasi-transitive containment hierarchy
among loopless digraphs. -/
theorem wqt_hierarchy_strictness_witnesses :
    (wqtStrictFinFive.IsLoopless ∧ wqtStrictFinFive.IsWeaklyQuasiTransitive ∧
      ¬ wqtStrictFinFive.IsQuasiTransitive ∧ ¬ wqtStrictFinFive.IsSymmetric ∧
      ¬ wqtStrictFinFive.IsExtendedSemicomplete ∧ ¬ wqtStrictFinFive.IsLocallySemicomplete) ∧
      ((SimpleGraph.cycleGraph 5).toDigraph.IsLoopless ∧
        (SimpleGraph.cycleGraph 5).toDigraph.IsSymmetric ∧
        (SimpleGraph.cycleGraph 5).toDigraph.IsWeaklyQuasiTransitive ∧
        ¬ (SimpleGraph.cycleGraph 5).toDigraph.IsQuasiTransitive ∧
        ¬ (SimpleGraph.cycleGraph 5).toDigraph.IsExtendedSemicomplete) ∧
      ((directedCycle 4).IsLoopless ∧ (directedCycle 4).IsLocallySemicomplete ∧
        ¬ (directedCycle 4).IsWeaklyQuasiTransitive) := by
  obtain ⟨hw1, hw2, hw3⟩ := exists_wqt_hierarchy_witnesses
  exact ⟨hw1,
    ⟨(SimpleGraph.cycleGraph 5).isLoopless_toDigraph, hw2⟩,
    ⟨isLoopless_directedCycle (by decide), hw3⟩⟩

end HierarchyDiagram

/-! ### 4. Bang–Jensen–Huang Decomposition of Quasi-Transitive Digraphs -/

section BangJensenHuang

/-- **Bang–Jensen–Huang Theorem (non-strong case)**: every finite loopless non-strong
quasi-transitive digraph `D` decomposes as a substitution `T[H₀, ..., H_{n-1}]` (`n ≥ 2`) where
`T` is a transitive oriented graph and each `Hᵢ` is a nonempty loopless strongly connected
quasi-transitive digraph. -/
theorem theorem_qtd_non_strong.{u} {V : Type u} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hqt : D.IsQuasiTransitive) (hns : ¬ D.IsStronglyConnected) :
    ∃ (n : ℕ) (W : Fin n → Type u) (_ : ∀ i, Fintype (W i)) (T : Digraph (Fin n))
      (H : ∀ i, Digraph (W i)),
      2 ≤ n ∧ T.IsTransitiveOriented ∧
        (∀ i, Nonempty (W i) ∧ (H i).IsLoopless ∧ (H i).IsStronglyConnected ∧
          (H i).IsQuasiTransitive) ∧
        Nonempty (D.Iso (T.subst H)) := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨n, W, instW, T, H, hn, hT, hH, ⟨φ⟩⟩ :=
    hqt.exists_subst_of_not_isStronglyConnected hns
  have hHL : ∀ i, (H i).IsLoopless :=
    (subst_isLoopless T H).mp (φ.isLoopless_iff.mp hL)
  exact ⟨n, W, instW, T, H, hn, hT,
    fun i ↦ ⟨(hH i).1, hHL i, (hH i).2.1, (hH i).2.2.1⟩, ⟨φ⟩⟩

/-- **Bang–Jensen–Huang Theorem (strong case)**: every finite loopless strongly connected
quasi-transitive digraph `D` decomposes as a substitution `S[H₀, ..., H_{n-1}]` (`1 ≤ n` when
nonempty, `2 ≤ n` when nontrivial) where `S` is a loopless strongly connected semicomplete digraph
and each `Hᵢ` is a nonempty loopless quasi-transitive digraph that is either a single vertex or
non-strong. -/
theorem theorem_qtd_strong.{u} {V : Type u} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hqt : D.IsQuasiTransitive) (hsc : D.IsStronglyConnected) :
    ∃ (n : ℕ) (W : Fin n → Type u) (_ : ∀ i, Fintype (W i)) (S : Digraph (Fin n))
      (H : ∀ i, Digraph (W i)),
      (Nonempty V → 1 ≤ n) ∧ (Nontrivial V → 2 ≤ n) ∧
        S.IsLoopless ∧ S.IsStronglyConnected ∧ S.IsSemicomplete ∧
        (∀ i, Nonempty (W i) ∧ (H i).IsLoopless ∧ (H i).IsQuasiTransitive ∧
          (Subsingleton (W i) ∨ ¬ (H i).IsStronglyConnected)) ∧
        Nonempty (D.Iso (S.subst H)) := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hnt : Nontrivial V
  · obtain ⟨n, W, instW, S, H, hn, hSL, hSsc, hSsem, hH, _, ⟨φ⟩⟩ :=
      hqt.exists_subst_of_isStronglyConnected hsc
    have hHL : ∀ i, (H i).IsLoopless :=
      (subst_isLoopless S H).mp (φ.isLoopless_iff.mp hL)
    exact ⟨n, W, instW, S, H, fun _ ↦ by omega, fun _ ↦ hn, hSL, hSsc, hSsem,
      fun i ↦ ⟨(hH i).1, hHL i, (hH i).2.1, (hH i).2.2.1⟩, ⟨φ⟩⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    by_cases hne : Nonempty V
    · refine ⟨1, fun _ ↦ V, fun _ ↦ inferInstance, (⊥ : Digraph (Fin 1)), fun _ ↦ D,
        fun _ ↦ le_rfl, fun hn ↦ absurd hn (not_nontrivial_iff_subsingleton.mpr hnt),
        isLoopless_bot, fun i j ↦ by rw [Subsingleton.elim i j],
        ⟨isLoopless_bot, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩,
        fun _ ↦ ⟨hne, hL, hqt, .inl hnt⟩, ⟨⟨⟨fun v ↦ ⟨0, v⟩, fun p ↦ p.2, fun _ ↦ rfl,
          fun ⟨i, v⟩ ↦ by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl⟩, ?_⟩⟩⟩
      intro a b
      rw [Subsingleton.elim a b]
      simp [hL.not_adj_self, isLoopless_bot.not_adj_self]
    · rw [not_nonempty_iff] at hne
      refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ⊥, fun i ↦ Fin.elim0 i,
        fun h ↦ (hne.false h.some).elim, fun h ↦ (hne.false h.exists_pair_ne.choose).elim,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩, fun i ↦ Fin.elim0 i,
        ⟨⟨⟨fun v ↦ (hne.false v).elim, fun p ↦ Fin.elim0 p.1, fun v ↦ (hne.false v).elim,
          fun p ↦ Fin.elim0 p.1⟩, fun {a} ↦ (hne.false a).elim⟩⟩⟩

/-- **Bang–Jensen–Huang Decomposition Theorem**: combined non-strong and strong structural
decomposition for finite loopless quasi-transitive digraphs. -/
theorem theorem_qtd.{u} {V : Type u} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hqt : D.IsQuasiTransitive) :
    (¬ D.IsStronglyConnected →
      ∃ (n : ℕ) (W : Fin n → Type u) (_ : ∀ i, Fintype (W i)) (T : Digraph (Fin n))
        (H : ∀ i, Digraph (W i)),
        2 ≤ n ∧ T.IsTransitiveOriented ∧
          (∀ i, Nonempty (W i) ∧ (H i).IsLoopless ∧ (H i).IsStronglyConnected ∧
            (H i).IsQuasiTransitive) ∧
          Nonempty (D.Iso (T.subst H))) ∧
      (D.IsStronglyConnected →
        ∃ (n : ℕ) (W : Fin n → Type u) (_ : ∀ i, Fintype (W i)) (S : Digraph (Fin n))
          (H : ∀ i, Digraph (W i)),
          (Nonempty V → 1 ≤ n) ∧ (Nontrivial V → 2 ≤ n) ∧
            S.IsLoopless ∧ S.IsStronglyConnected ∧ S.IsSemicomplete ∧
            (∀ i, Nonempty (W i) ∧ (H i).IsLoopless ∧ (H i).IsQuasiTransitive ∧
              (Subsingleton (W i) ∨ ¬ (H i).IsStronglyConnected)) ∧
            Nonempty (D.Iso (S.subst H))) :=
  ⟨theorem_qtd_non_strong hL hqt, theorem_qtd_strong hL hqt⟩

end BangJensenHuang

end Papers.arxiv_2008_03568
