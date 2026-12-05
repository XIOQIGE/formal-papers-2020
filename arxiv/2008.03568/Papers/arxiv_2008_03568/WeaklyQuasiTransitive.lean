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

public import PaperLib.Combinatorics.Digraph.WeaklyQuasiTransitive.Chordal
public import Papers.arxiv_2008_03568.Defs

import Mathlib.Tactic.FinCases

/-!
# Section 3: Weakly Quasi-Transitive Chordal Digraphs

This module formalizes Section 3 of `main.tex` (lines 690–1002)
on canonical `Digraph` and `SimpleGraph` carriers under the standard Lean axioms:

1. **Class `Q` and Corollary `\ref{Q}` (`main.tex:692–714`)**:
   - `ClassQ`, closure lemmas (`classQ_of_isTransitiveOriented`, `classQ_of_isSemicomplete`,
     `classQ_subst`, `classQ_of_iso`), `classQ_sound`, `corollary_Q`, and the infinite boundary
     example `infinite_qt_not_classQ`.
2. **Class `W`, modules, oriented paths, and Theorem `\ref{wqtd}` (`main.tex:719–962`)**:
   - `ClassW`, closure lemmas (`classW_of_isTransitiveOriented`, `classW_of_isSemicomplete`,
     `classW_of_isSymmetric`, `classW_subst`, `classW_of_iso`).
   - `IsOrientedPath` (`isOrientedPath_def`, `isOrientedPath_iff`,
     `exists_isOrientedPath_iff_reachable`), `isModule_iff_sync`,
     `module_substitution_decomposition`, `exists_nontrivialModule_of_not_qt_not_symm`,
     `classW_sound`, and `theorem_wqtd`.
3. **Substitution di-simpliciality counterexample and sharp repair (`main.tex:986–989`)**:
   - `counterexample_subst_diSimplicial_step`: a 4-vertex chordal weakly quasi-transitive
     substitution `D'.subst H` where `D'` and every `H i` are strictly smaller and chordal, `1`
     is di-simplicial in `D'`, and `0` is di-simplicial in `H 1`, yet `⟨1, 0⟩` fails to be
     di-simplicial in `D'.subst H`.
   - `subst_diSimplicial_sharpness_semicomplete_fiber`: 3-vertex sharpness example with a
     semicomplete oriented symmetric-neighbor fiber.
   - `subst_isDiSimplicial_repaired` and `exists_isDiSimplicial_of_moduleContract`: the repaired
     inductive substitution step avoiding symmetric neighbors of the non-complete module fiber.
4. **Theorem `\ref{ng}`, Ye's corollary, Golumbic recovery, and witnesses (`main.tex:964–1002`)**:
   - `strict_hierarchy_section3`, `theorem_ng_exists_isDiSimplicial`, `theorem_ng`,
     `corollary_ye_quasiTransitive`, `corollary_ye_extendedSemicomplete`, `corollary_ye`,
     `forbiddenFigureOne_not_symmetric`, `isSymmetric_not_hasForbiddenFigureOne`,
     `chordal_graph_recovery_via_ng`, and `exists_wqt_chordal_and_non_chordal_witnesses`.
-/

public section

namespace Papers.arxiv_2008_03568

open Digraph

/-! ### 1. Class `Q` and Corollary `\ref{Q}` -/

section ClassQSection
universe u

/-- The Bang–Jensen–Huang generative class `Q` of digraphs built from transitive oriented graphs
and semicomplete digraphs by generalized substitution (with single-vertex fibers at vertices
incident to symmetric arcs) and isomorphism. -/
abbrev ClassQ {V : Type u} (D : Digraph V) : Prop := QuasiTransitiveGen D

/-- Every transitive oriented graph belongs to `ClassQ`. -/
theorem classQ_of_isTransitiveOriented {V : Type u} {D : Digraph V}
    (hD : D.IsTransitiveOriented) : ClassQ D :=
  QuasiTransitiveGen.of_isTransitiveOriented hD

/-- Every semicomplete digraph belongs to `ClassQ`. -/
theorem classQ_of_isSemicomplete {V : Type u} {D : Digraph V}
    (hD : D.IsSemicomplete) : ClassQ D :=
  QuasiTransitiveGen.of_isSemicomplete hD

/-- Substitution closure for `ClassQ` when every vertex `i` incident to a symmetric arc receives a
single-vertex fiber `W i`. -/
theorem classQ_subst {I : Type u} {W : I → Type u} {D : Digraph I}
    {H : ∀ i, Digraph (W i)} (hD : ClassQ D) (hH : ∀ i, ClassQ (H i))
    (hne : ∀ i, Nonempty (W i))
    (hsymm : ∀ i j : I, i ≠ j → D.Adj i j → D.Adj j i → Subsingleton (W i)) :
    ClassQ (D.subst H) :=
  QuasiTransitiveGen.subst hD hH hne hsymm

/-- Isomorphism invariance of `ClassQ`. -/
theorem classQ_of_iso {V W : Type u} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (hD : ClassQ D) : ClassQ E :=
  QuasiTransitiveGen.of_iso φ hD

/-- Every digraph in `ClassQ` (possibly infinite) is loopless and quasi-transitive. -/
theorem classQ_sound {V : Type u} {D : Digraph V} (hD : ClassQ D) :
    D.IsLoopless ∧ D.IsQuasiTransitive :=
  ⟨hD.isLoopless, hD.isQuasiTransitive⟩

/-- **Corollary `\ref{Q}`**: on finite vertex types, `ClassQ` coincides with loopless
quasi-transitive digraphs. -/
theorem corollary_Q {V : Type u} [Finite V] {D : Digraph V} :
    ClassQ D ↔ D.IsLoopless ∧ D.IsQuasiTransitive :=
  quasiTransitiveGen_iff_isLoopless_and_isQuasiTransitive

/-- Finiteness is essential in `corollary_Q`: `infStrongQt` is loopless, strongly connected, and
quasi-transitive, yet does not belong to `ClassQ`. -/
theorem infinite_qt_not_classQ :
    infStrongQt.IsLoopless ∧ infStrongQt.IsStronglyConnected ∧
      infStrongQt.IsQuasiTransitive ∧ ¬ ClassQ infStrongQt :=
  let h := exists_infStrongQt_connected_compl_not_gen
  ⟨h.1.isLoopless, h.2.1, h.2.2.1, h.2.2.2.2⟩

end ClassQSection

/-! ### 2. Class `W`, Modules, Oriented Paths, and Theorem `\ref{wqtd}` -/

section ClassWSection
universe u

/-- The Huang–Ye generative class `W` of digraphs obtained from transitive oriented graphs,
semicomplete digraphs, and symmetric digraphs by closing under unrestricted substitution and
isomorphism. -/
abbrev ClassW {V : Type u} (D : Digraph V) : Prop := WeaklyQuasiTransitiveGen D

/-- Every transitive oriented graph belongs to `ClassW`. -/
theorem classW_of_isTransitiveOriented {V : Type u} {D : Digraph V}
    (hD : D.IsTransitiveOriented) : ClassW D :=
  WeaklyQuasiTransitiveGen.of_isTransitiveOriented hD

/-- Every semicomplete digraph belongs to `ClassW`. -/
theorem classW_of_isSemicomplete {V : Type u} {D : Digraph V}
    (hD : D.IsSemicomplete) : ClassW D :=
  WeaklyQuasiTransitiveGen.of_isSemicomplete hD

/-- Every symmetric digraph belongs to `ClassW`. -/
theorem classW_of_isSymmetric {V : Type u} {D : Digraph V}
    (hD : D.IsSymmetric) : ClassW D :=
  WeaklyQuasiTransitiveGen.of_isSymmetric hD

/-- Unconditional substitution closure for `ClassW`. -/
theorem classW_subst {I : Type u} {W : I → Type u} {D : Digraph I}
    {H : ∀ i, Digraph (W i)} (hD : ClassW D) (hH : ∀ i, ClassW (H i)) :
    ClassW (D.subst H) :=
  WeaklyQuasiTransitiveGen.subst hD hH

/-- Isomorphism invariance of `ClassW`. -/
theorem classW_of_iso {V W : Type u} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (hD : ClassW D) : ClassW E :=
  WeaklyQuasiTransitiveGen.of_iso φ hD

/-- An *oriented path* in `D` is a nonempty sequence of vertices `p : List V` in which every pair
of consecutive vertices is joined by a non-symmetric arc of `D`. -/
def IsOrientedPath {V : Type*} (D : Digraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.IsChain D.asymPart.toSimpleGraphInclusive.Adj

/-- Definitional unfolding of `IsOrientedPath`. -/
lemma isOrientedPath_def {V : Type*} (D : Digraph V) (p : List V) :
    IsOrientedPath D p = (p ≠ [] ∧ p.IsChain D.asymPart.toSimpleGraphInclusive.Adj) := by
  rw [IsOrientedPath]

/-- Characterization of `IsOrientedPath`. -/
@[simp, grind =] theorem isOrientedPath_iff {V : Type*} {D : Digraph V} {p : List V} :
    IsOrientedPath D p ↔ p ≠ [] ∧ p.IsChain D.asymPart.toSimpleGraphInclusive.Adj := by
  rw [IsOrientedPath]

/-- Two vertices `u` and `v` are connected by an oriented path in `D` if and only if they are
reachable in the underlying simple graph of non-symmetric arcs `D.asymPart.toSimpleGraphInclusive`.
-/
theorem exists_isOrientedPath_iff_reachable {V : Type*} {D : Digraph V} {u v : V} :
    (∃ p : List V, IsOrientedPath D p ∧ p.head? = some u ∧ p.getLast? = some v) ↔
      D.asymPart.toSimpleGraphInclusive.Reachable u v := by
  constructor
  · rintro ⟨p, ⟨hne, hchain⟩, hhead, hlast⟩
    induction p generalizing u with
    | nil => exact (hne rfl).elim
    | cons a t ih =>
      have hau : a = u := by simpa using hhead
      subst hau
      cases t with
      | nil =>
        have hav : a = v := by simpa using hlast
        subst hav
        exact SimpleGraph.Reachable.refl a
      | cons b t' =>
        have hstep : D.asymPart.toSimpleGraphInclusive.Adj a b ∧
            (b :: t').IsChain D.asymPart.toSimpleGraphInclusive.Adj := by
          simpa [List.isChain_cons_cons] using hchain
        have hlast' : (b :: t').getLast? = some v := by
          simpa [List.getLast?_cons_cons] using hlast
        exact hstep.1.reachable.trans (ih (List.cons_ne_nil b t') hstep.2 rfl hlast')
  · rintro ⟨w⟩
    induction w with
    | nil => exact ⟨[_], ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩, rfl, rfl⟩
    | @cons a b c hab q ih =>
      obtain ⟨p, ⟨hne, hchain⟩, hhead, hlast⟩ := ih
      cases p with
      | nil => exact (hne rfl).elim
      | cons x xs =>
        have hbx : x = b := by simpa using hhead
        subst hbx
        refine ⟨a :: x :: xs, ⟨List.cons_ne_nil _ _, ?_⟩, rfl, ?_⟩
        · simpa [List.isChain_cons_cons] using ⟨hab, hchain⟩
        · simpa [List.getLast?_cons_cons] using hlast

/-- A nonempty vertex subset `S` is a module of `D` if and only if every external vertex `x ∉ S`
either has no neighbor in `S` or has all pairs of vertices in `S` as synchronous neighbors. -/
theorem isModule_iff_sync {V : Type*} {D : Digraph V} {S : Set V} (hS : S.Nonempty) :
    D.IsModule S ↔ ∀ ⦃x : V⦄, x ∉ S →
      (∀ ⦃y : V⦄, y ∈ S → ¬ D.toSimpleGraphInclusive.Adj x y) ∨
        (∀ ⦃y₁ y₂ : V⦄, y₁ ∈ S → y₂ ∈ S → D.AreSyncNeighbors x y₁ y₂) :=
  isModule_iff_syncNeighbors hS

/-- Any nontrivial module `S` of a finite digraph `D` yields a quotient-fiber substitution
decomposition `D ≃ D'[H_u]` with representative `s₀ ∈ S`, where both `D'` and every fiber `H_u`
have strictly fewer vertices than `D` and every fiber outside `s₀` is a single vertex. -/
theorem module_substitution_decomposition {V : Type*} [Finite V] {D : Digraph V}
    {S : Set V} (hS : D.IsNontrivialModule S) :
    ∃ s₀ ∈ S,
      Nonempty (D.Iso ((D.induce (insert s₀ Sᶜ)).subst
        (fun u ↦ D.induce (moduleFiber S s₀ u)))) ∧
      Nat.card ↥(insert s₀ Sᶜ) < Nat.card V ∧
      (∀ u : ↥(insert s₀ Sᶜ), Nat.card ↥(moduleFiber S s₀ u) < Nat.card V) ∧
      (∀ u : ↥(insert s₀ Sᶜ), u.1 ≠ s₀ →
        Subsingleton ↥(moduleFiber S s₀ u) ∧ Nat.card ↥(moduleFiber S s₀ u) = 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  let _ : Fintype ↥(insert s₀ Sᶜ) := Fintype.ofFinite _
  let _ : ∀ u : ↥(insert s₀ Sᶜ), Fintype ↥(moduleFiber S s₀ u) := fun _ ↦ Fintype.ofFinite _
  refine ⟨s₀, hs₀, ⟨D.moduleContractIso hS.1 hs₀⟩, ?_, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · simpa only [Nat.card_eq_fintype_card] using card_quotient_lt_of_isNontrivialModule hS s₀
  · simpa only [Nat.card_eq_fintype_card] using card_moduleFiber_lt_of_isNontrivialModule hS s₀ u
  · have hsub : Subsingleton ↥(moduleFiber S s₀ u) := by
      rw [moduleFiber_of_ne hu]
      infer_instance
    have hne : Nonempty ↥(moduleFiber S s₀ u) :=
      ⟨⟨u.1, (moduleFiber_of_ne hu).symm ▸ Set.mem_singleton u.1⟩⟩
    exact ⟨hsub, Nat.card_eq_one_iff_unique.mpr ⟨hsub, hne⟩⟩

/-- Every weakly quasi-transitive digraph (possibly infinite) that is neither quasi-transitive
nor symmetric admits a nontrivial module. -/
theorem exists_nontrivialModule_of_not_qt_not_symm {V : Type*} {D : Digraph V}
    (hwqt : D.IsWeaklyQuasiTransitive) (hnqt : ¬ D.IsQuasiTransitive)
    (hns : ¬ D.IsSymmetric) : ∃ S : Set V, D.IsNontrivialModule S :=
  hwqt.exists_isNontrivialModule hnqt hns

/-- Every digraph in `ClassW` (possibly infinite) is weakly quasi-transitive. -/
theorem classW_sound {V : Type u} {D : Digraph V} (hD : ClassW D) :
    D.IsWeaklyQuasiTransitive :=
  hD.isWeaklyQuasiTransitive

/-- **Theorem `\ref{wqtd}`**: on finite vertex types, `ClassW` coincides with weakly
quasi-transitive digraphs. -/
theorem theorem_wqtd {V : Type u} [Finite V] {D : Digraph V} :
    ClassW D ↔ D.IsWeaklyQuasiTransitive :=
  weaklyQuasiTransitiveGen_iff_isWeaklyQuasiTransitive

end ClassWSection

/-! ### 3. Counterexample to Unrestricted Substitution Lifting and Sharp Repair -/

section SubstDiSimplicialAndRepair

/-- Counterexample showing that di-simpliciality does not lift unconditionally from `v` in `D'`
and `x` in `H_j` to `⟨v, x⟩` in `D'.subst H`, even when `D'.subst H` is loopless, weakly
quasi-transitive, chordal, non-quasi-transitive, non-symmetric, `D'` and all fibers `H i` are
chordal with strictly fewer vertices, `v = 1` is di-simplicial in `D'`, and `0` is di-simplicial
in `H 1`. -/
theorem counterexample_subst_diSimplicial_step :
    let W : Fin 3 → Type := fun i ↦ match i with | 0 => Fin 2 | 1 => Fin 1 | 2 => Fin 1
    let D' : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 0), (0, 2), (1, 2)}
    let H : ∀ i : Fin 3, Digraph (W i) := fun _ ↦ ⊥
    let D := D'.subst H
    D.IsLoopless ∧ D.IsWeaklyQuasiTransitive ∧ ¬ D.IsTransitiveOriented ∧
      ¬ D.IsSemicomplete ∧ ¬ D.IsSymmetric ∧ ¬ D.IsQuasiTransitive ∧
      D.symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne D ∧ D.IsChordal ∧
      D'.IsChordal ∧ Nat.card (Fin 3) < Nat.card (Σ i, W i) ∧
      (∀ i : Fin 3, (H i).IsChordal ∧ Nat.card (W i) < Nat.card (Σ j, W j)) ∧
      D'.IsDiSimplicial 1 ∧ (H 1).IsDiSimplicial (0 : Fin 1) ∧
      ¬ D.IsDiSimplicial ⟨1, (0 : Fin 1)⟩ := by
  intro W D' H D
  have hD'_adj : ∀ u v : Fin 3, D'.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) := by
    intro u v
    simp only [D', ofArcSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  let _ : DecidableRel D'.Adj := fun u v ↦ decidable_of_iff' _ (hD'_adj u v)
  let _ : ∀ i : Fin 3, Fintype (W i) := fun i ↦ match i with
    | 0 => inferInstance | 1 => inferInstance | 2 => inferInstance
  have hcard_tot : Nat.card (Σ i, W i) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    decide
  have hDL : D.IsLoopless :=
    (subst_isLoopless D' H).mpr fun i ↦ by fin_cases i <;> exact isLoopless_bot
  have hD'S : D'.IsSemicomplete := by decide
  have hDWQT : D.IsWeaklyQuasiTransitive :=
    subst_isWeaklyQuasiTransitive hD'S.isWeaklyQuasiTransitive
      fun _ ↦ isWeaklyQuasiTransitive_bot
  have h01 : D.Adj ⟨0, (0 : Fin 2)⟩ ⟨1, (0 : Fin 1)⟩ :=
    (subst_adj_of_ne D' H (by decide)).mpr (by decide)
  have h10 : D.Adj ⟨1, (0 : Fin 1)⟩ ⟨0, (0 : Fin 2)⟩ :=
    (subst_adj_of_ne D' H (by decide)).mpr (by decide)
  have h10' : D.Adj ⟨1, (0 : Fin 1)⟩ ⟨0, (1 : Fin 2)⟩ :=
    (subst_adj_of_ne D' H (by decide)).mpr (by decide)
  have h12 : D.Adj ⟨1, (0 : Fin 1)⟩ ⟨2, (0 : Fin 1)⟩ :=
    (subst_adj_of_ne D' H (by decide)).mpr (by decide)
  have h21 : ¬ D.Adj ⟨2, (0 : Fin 1)⟩ ⟨1, (0 : Fin 1)⟩ := by
    rw [subst_adj_of_ne D' H (by decide)]; decide
  have h00_01 : ¬ D.Adj ⟨0, (0 : Fin 2)⟩ ⟨0, (1 : Fin 2)⟩ := by
    rw [subst_adj_same]; exact id
  have h01_00 : ¬ D.Adj ⟨0, (1 : Fin 2)⟩ ⟨0, (0 : Fin 2)⟩ := by
    rw [subst_adj_same]; exact id
  have hne_0 : (⟨0, (0 : Fin 2)⟩ : Σ i, W i) ≠ ⟨0, (1 : Fin 2)⟩ := by
    intro heq; exact absurd (eq_of_heq (Sigma.ext_iff.mp heq).2) (by decide)
  have hDntrans : ¬ D.IsTransitiveOriented := fun h ↦ h.1 h01 h10
  have hDns : ¬ D.IsSemicomplete := fun h ↦
    (h.adj_or_adj hne_0).elim h00_01 h01_00
  have hDnsym : ¬ D.IsSymmetric := fun h ↦ h21 (h h12)
  have hDnqt : ¬ D.IsQuasiTransitive := fun h ↦
    (h h01 h10' hne_0).elim h00_01 h01_00
  let σ : Fin 4 ≃ Σ i, W i :=
    { toFun := ![⟨0, (0 : Fin 2)⟩, ⟨0, (1 : Fin 2)⟩, ⟨1, (0 : Fin 1)⟩, ⟨2, (0 : Fin 1)⟩]
      invFun := fun p ↦ match p with
        | ⟨0, ⟨0, _⟩⟩ => 0
        | ⟨0, ⟨1, _⟩⟩ => 1
        | ⟨1, ⟨0, _⟩⟩ => 2
        | ⟨2, ⟨0, _⟩⟩ => 3
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨i, x⟩ ↦ by fin_cases i <;> fin_cases x <;> rfl }
  have hDadj : ∀ p q : Σ i, W i, D.Adj p q ↔ p.1 ≠ q.1 ∧ D'.Adj p.1 q.1 := by
    intro p q
    rw [subst_adj]
    refine ⟨?_, fun h ↦ .inr h⟩
    rintro (⟨_, hadj⟩ | h)
    · exact False.elim hadj
    · exact h
  have hDch : D.IsChordal := by
    refine IsPerfectElimination.isChordal (σ := σ) ?_
    rw [isPerfectElimination_iff]
    simp only [hDadj, hD'_adj]
    decide
  have hD'ch : D'.IsChordal :=
    IsPerfectElimination.isChordal (σ := Equiv.refl (Fin 3))
      (by rw [isPerfectElimination_iff]; decide)
  have hD'ds : D'.IsDiSimplicial 1 := by decide
  have hH1ds : (H 1).IsDiSimplicial (0 : Fin 1) := isDiSimplicial_bot 0
  have hnDs : ¬ D.IsDiSimplicial ⟨1, (0 : Fin 1)⟩ := fun hds ↦ h00_01 (hds h01 h10' hne_0)
  refine ⟨hDL, hDWQT, hDntrans, hDns, hDnsym, hDnqt, hDch.isChordal_symmPart,
    not_hasForbiddenFigureOne_iff.mpr hDch.isForbiddenSemicompleteFree, hDch, hD'ch, ?_,
    fun i ↦ ⟨isChordal_bot, ?_⟩, hD'ds, hH1ds, hnDs⟩
  · rw [hcard_tot, Nat.card_fin]; decide
  · rw [hcard_tot, Nat.card_eq_fintype_card]; fin_cases i <;> decide

/-- Sharpness witness on `Fin 3` (`K₂[T₂, K₁]`): even when the symmetric-neighbor fiber `H 0`
is semicomplete and oriented (`T₂`), a di-simplicial vertex of `H 1` substituted for a
di-simplicial vertex `1` of `K₂` need not remain di-simplicial in `D'.subst H`. -/
theorem subst_diSimplicial_sharpness_semicomplete_fiber :
    let W : Fin 2 → Type := fun i ↦ match i with | 0 => Fin 2 | 1 => Fin 1
    let D' : Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
    let H : ∀ i : Fin 2, Digraph (W i) := fun i ↦ match i with
      | 0 => ofLinearOrder (inferInstance : LinearOrder (Fin 2))
      | 1 => ⊥
    D'.IsLoopless ∧ D'.IsSemicomplete ∧ (∀ i, (H i).IsSemicomplete) ∧
      (H 0).IsOriented ∧ D'.IsDiSimplicial 1 ∧ (H 1).IsDiSimplicial (0 : Fin 1) ∧
      ¬ (D'.subst H).IsDiSimplicial ⟨1, (0 : Fin 1)⟩ := by
  intro W D' H
  have hDL : D'.IsLoopless := SimpleGraph.isLoopless_toDigraph _
  have hDS : D'.IsSemicomplete := ⟨hDL, fun u v huv ↦ .inl huv⟩
  have hHS : ∀ i, (H i).IsSemicomplete := fun i ↦ by
    fin_cases i
    · exact (isTournament_ofLinearOrder _).isSemicomplete
    · exact ⟨isLoopless_bot, fun u v huv ↦ (huv (Subsingleton.elim u v)).elim⟩
  have hH0or : (H 0).IsOriented := (isTournament_ofLinearOrder _).isOriented
  have hDds : D'.IsDiSimplicial 1 := by
    rw [isDiSimplicial_iff]
    intro u w _ _ huw
    fin_cases u <;> fin_cases w <;> simp_all [D']
  have hH1ds : (H 1).IsDiSimplicial (0 : Fin 1) := isDiSimplicial_bot 0
  have hn : ¬ (D'.subst H).IsDiSimplicial ⟨1, (0 : Fin 1)⟩ := by
    intro hds
    have h1 : (D'.subst H).Adj ⟨0, (1 : Fin 2)⟩ ⟨1, (0 : Fin 1)⟩ :=
      (subst_adj_of_ne D' H (by decide)).mpr (by simp [D'])
    have h2 : (D'.subst H).Adj ⟨1, (0 : Fin 1)⟩ ⟨0, (0 : Fin 2)⟩ :=
      (subst_adj_of_ne D' H (by decide)).mpr (by simp [D'])
    have hne : (⟨0, (1 : Fin 2)⟩ : Σ i, W i) ≠ ⟨0, (0 : Fin 2)⟩ := by
      intro heq; exact absurd (eq_of_heq (Sigma.ext_iff.mp heq).2) (by decide)
    have h10 := hds h1 h2 hne
    rw [subst_adj_same] at h10
    change (ofLinearOrder (inferInstance : LinearOrder (Fin 2))).Adj 1 0 at h10
    rw [ofLinearOrder_adj] at h10
    exact absurd h10 (by decide)
  exact ⟨hDL, hDS, hHS, hH0or, hDds, hH1ds, hn⟩

/-- **Repaired substitution di-simpliciality lemma**: if `j` is di-simplicial in `D`, `x` is
di-simplicial in `H j`, and every neighbor `i ≠ j` joined to `j` by a symmetric arc of `D` has
complete fiber `H i` (modulo loops), then `⟨j, x⟩` is di-simplicial in `D.subst H`. -/
theorem subst_isDiSimplicial_repaired {I : Type*} {W : I → Type*}
    {D : Digraph I} {H : ∀ i : I, Digraph (W i)}
    {j : I} (hj : D.IsDiSimplicial j) {x : W j} (hx : (H j).IsDiSimplicial x)
    (hsymm : ∀ ⦃i : I⦄, i ≠ j → D.symmPart.Adj i j →
      ∀ ⦃a b : W i⦄, a ≠ b → (H i).Adj a b) :
    (D.subst H).IsDiSimplicial ⟨j, x⟩ :=
  hj.subst_of_forall_symm_complete hx hsymm

/-- **Repaired modular inductive step**: given a nontrivial module `S` of a loopless weakly
quasi-transitive digraph `D` whose symmetric part is chordal, if the contracted quotient
`D.induce (insert s₀ Sᶜ)` and every fiber `D.induce (moduleFiber S s₀ u)` are chordal, then `D`
possesses a di-simplicial vertex. -/
theorem exists_isDiSimplicial_of_moduleContract {V : Type*} {D : Digraph V}
    (hL : D.IsLoopless) (hwqt : D.IsWeaklyQuasiTransitive) (hS : D.symmPart.IsChordal)
    {S : Set V} (hM : D.IsNontrivialModule S) {s₀ : V} (hs₀ : s₀ ∈ S)
    (hD' : (D.induce (insert s₀ Sᶜ)).IsChordal)
    (hH : ∀ u : ↥(insert s₀ Sᶜ), (D.induce (moduleFiber S s₀ u)).IsChordal) :
    ∃ v : V, D.IsDiSimplicial v := by
  let u₀ : ↥(insert s₀ Sᶜ) := ⟨s₀, Set.mem_insert s₀ Sᶜ⟩
  let D' := D.induce (insert s₀ Sᶜ)
  let H : ∀ u : ↥(insert s₀ Sᶜ), Digraph ↥(moduleFiber S s₀ u) :=
    fun u ↦ D.induce (moduleFiber S s₀ u)
  let φ := D.moduleContractIso hM.1 hs₀
  have hneH : ∀ u : ↥(insert s₀ Sᶜ), Nonempty ↥(moduleFiber S s₀ u) := fun u ↦ by
    by_cases hu : u.1 = s₀
    · exact ⟨⟨s₀, (moduleFiber_eq_of_eq hu).symm ▸ hs₀⟩⟩
    · exact ⟨⟨u.1, (moduleFiber_of_ne hu).symm ▸ Set.mem_singleton u.1⟩⟩
  have hsub_ne : ∀ u : ↥(insert s₀ Sᶜ), u ≠ u₀ → Subsingleton ↥(moduleFiber S s₀ u) := by
    intro u hu
    have hu_ne : u.1 ≠ s₀ := fun h ↦ hu (Subtype.ext h)
    rw [moduleFiber_of_ne hu_ne]
    infer_instance
  have : Nonempty ↥(insert s₀ Sᶜ) := ⟨u₀⟩
  by_cases hall : ∀ ⦃a b : ↥(moduleFiber S s₀ u₀)⦄, a ≠ b → (H u₀).Adj a b
  · obtain ⟨j, hj⟩ := hD'.exists_isDiSimplicial
    have : Nonempty ↥(moduleFiber S s₀ j) := hneH j
    obtain ⟨x, hx⟩ := (hH j).exists_isDiSimplicial
    have hds := subst_isDiSimplicial_repaired hj hx fun i _ _ a b hab ↦ by
      by_cases hi : i = u₀
      · subst hi; exact hall hab
      · exact (hab ((hsub_ne i hi).elim a b)).elim
    exact ⟨φ.symm ⟨j, x⟩, (φ.isDiSimplicial_iff (φ.symm ⟨j, x⟩)).mp (by simpa using hds)⟩
  · push Not at hall
    obtain ⟨a, b, hab, hnab⟩ := hall
    have hsub_symm_ch : (D'.subst H).symmPart.IsChordal := (φ.symmPart.isChordal_iff).mp hS
    have hu₀_symm : D'.symmPart.IsDiSimplicial u₀ :=
      symmPart_isDiSimplicial_of_subst_isChordal_symmPart hsub_symm_ch hneH
        ⟨a, b, hab, fun h ↦ hnab h.1⟩
    obtain ⟨j, hj, hnadj⟩ :=
      (hwqt.induce _).exists_isDiSimplicial_not_symmPart_adj (hL.induce _) hD' hu₀_symm
    have : Nonempty ↥(moduleFiber S s₀ j) := hneH j
    obtain ⟨x, hx⟩ := (hH j).exists_isDiSimplicial
    have hds := subst_isDiSimplicial_repaired (D := D') (H := H) hj hx fun i _ hij a b hab ↦
      (hab ((hsub_ne i fun hiu ↦ hnadj (hiu ▸ hij)).elim a b)).elim
    exact ⟨φ.symm ⟨j, x⟩, (φ.isDiSimplicial_iff (φ.symm ⟨j, x⟩)).mp (by simpa using hds)⟩

end SubstDiSimplicialAndRepair

/-! ### 4. Theorem `\ref{ng}`, Ye's Corollary, Golumbic Recovery, and Witnesses -/

section TheoremNgAndCorollaries

/-- Strict containment hierarchy of Section 3:
`Semicomplete ⊂ QuasiTransitive ⊂ WeaklyQuasiTransitive` and
`Semicomplete ⊂ ExtendedSemicomplete ⊂ WeaklyQuasiTransitive`, separated by
`(⊥ : Digraph (Fin 2))` and `wqtStrictFinFive`. -/
theorem strict_hierarchy_section3.{u} :
    (∀ {W : Type u} (E : Digraph W),
      (E.IsSemicomplete → E.IsQuasiTransitive) ∧
      (E.IsSemicomplete → E.IsExtendedSemicomplete) ∧
      (E.IsQuasiTransitive → E.IsWeaklyQuasiTransitive) ∧
      (E.IsExtendedSemicomplete → E.IsWeaklyQuasiTransitive)) ∧
    ((⊥ : Digraph (Fin 2)).IsLoopless ∧ (⊥ : Digraph (Fin 2)).IsQuasiTransitive ∧
      (⊥ : Digraph (Fin 2)).IsExtendedSemicomplete ∧ ¬ (⊥ : Digraph (Fin 2)).IsSemicomplete) ∧
    (wqtStrictFinFive.IsLoopless ∧ wqtStrictFinFive.IsWeaklyQuasiTransitive ∧
      ¬ wqtStrictFinFive.IsQuasiTransitive ∧ ¬ wqtStrictFinFive.IsExtendedSemicomplete) := by
  have hbot_ext : (⊥ : Digraph (Fin 2)).IsExtendedSemicomplete := by
    rw [isExtendedSemicomplete_iff_isLoopless_and_forall_adj]
    exact ⟨isLoopless_bot, fun _ _ _ _ _ _ ↦ ⟨Iff.rfl, Iff.rfl⟩⟩
  have hbot_ns : ¬ (⊥ : Digraph (Fin 2)).IsSemicomplete := fun h ↦ by
    rcases h.adj_or_adj (by decide : (0 : Fin 2) ≠ 1) with h0 | h0 <;> exact h0
  have hw := exists_wqt_hierarchy_witnesses.1
  refine ⟨fun E ↦ ⟨IsSemicomplete.isQuasiTransitive, IsSemicomplete.isExtendedSemicomplete,
      IsQuasiTransitive.isWeaklyQuasiTransitive, IsExtendedSemicomplete.isWeaklyQuasiTransitive⟩,
    ⟨isLoopless_bot, isQuasiTransitive_bot, hbot_ext, hbot_ns⟩,
    ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1⟩⟩

/-- Every nonempty finite loopless weakly quasi-transitive digraph whose symmetric part is chordal
and which contains none of the four Figure 1 forbidden semicomplete subdigraphs possesses a
di-simplicial vertex. -/
theorem theorem_ng_exists_isDiSimplicial {V : Type*} [Finite V] [Nonempty V] {D : Digraph V}
    (hL : D.IsLoopless) (hwqt : D.IsWeaklyQuasiTransitive) (hS : D.symmPart.IsChordal)
    (hnforb : ¬ HasForbiddenFigureOne D) : ∃ v : V, D.IsDiSimplicial v :=
  hwqt.exists_isDiSimplicial hL hS (not_hasForbiddenFigureOne_iff.mp hnforb)

/-- **Theorem `\ref{ng}` (Huang–Ye)**: a finite loopless weakly quasi-transitive digraph `D` is
chordal if and only if `D.symmPart` is chordal and `D` contains none of the four Figure 1
forbidden semicomplete subdigraphs. -/
theorem theorem_ng {V : Type*} [Finite V] {D : Digraph V} (hL : D.IsLoopless)
    (hwqt : D.IsWeaklyQuasiTransitive) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne D :=
  (hwqt.isChordal_iff hL).trans (and_congr_right fun _ ↦ not_hasForbiddenFigureOne_iff.symm)

/-- **Ye's Corollary (quasi-transitive case)**: a finite loopless quasi-transitive digraph `D` is
chordal if and only if `D.symmPart` is chordal and `D` contains none of the four Figure 1
forbidden semicomplete subdigraphs. -/
theorem corollary_ye_quasiTransitive {V : Type*} [Finite V] {D : Digraph V}
    (hL : D.IsLoopless) (hqt : D.IsQuasiTransitive) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne D :=
  theorem_ng hL hqt.isWeaklyQuasiTransitive

/-- **Ye's Corollary (extended semicomplete case)**: a finite extended semicomplete digraph `D` is
chordal if and only if `D.symmPart` is chordal and `D` contains none of the four Figure 1
forbidden semicomplete subdigraphs. -/
theorem corollary_ye_extendedSemicomplete {V : Type*} [Finite V] {D : Digraph V}
    (hext : D.IsExtendedSemicomplete) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne D :=
  theorem_ng hext.isLoopless hext.isWeaklyQuasiTransitive

/-- **Ye's Corollary (`\cite{ye}`, combined statement)**: any finite loopless digraph `D` that is
either quasi-transitive or extended semicomplete is chordal if and only if `D.symmPart` is
chordal and `D` contains none of the four Figure 1 forbidden semicomplete subdigraphs. -/
theorem corollary_ye {V : Type*} [Finite V] {D : Digraph V} (hL : D.IsLoopless)
    (hD : D.IsQuasiTransitive ∨ D.IsExtendedSemicomplete) :
    D.IsChordal ↔ D.symmPart.IsChordal ∧ ¬ HasForbiddenFigureOne D :=
  hD.elim (corollary_ye_quasiTransitive hL) fun hext ↦
    corollary_ye_extendedSemicomplete hext

/-- None of the four Figure 1 forbidden semicomplete digraphs is symmetric. -/
theorem forbiddenFigureOne_not_symmetric :
    ¬ forbiddenSemA.IsSymmetric ∧ ¬ forbiddenSemB.IsSymmetric ∧
      ¬ forbiddenSemC.IsSymmetric ∧ ¬ cycTournamentFinThree.IsSymmetric :=
  ⟨not_isSymmetric_forbiddenSemA, not_isSymmetric_forbiddenSemB,
   not_isSymmetric_forbiddenSemC, not_isSymmetric_cycTournamentFinThree⟩

/-- Every symmetric digraph is free of all four Figure 1 forbidden semicomplete subdigraphs. -/
theorem isSymmetric_not_hasForbiddenFigureOne {V : Type*} {D : Digraph V}
    (hsymm : D.IsSymmetric) : ¬ HasForbiddenFigureOne D :=
  not_hasForbiddenFigureOne_iff.mpr hsymm.isForbiddenSemicompleteFree

/-- **Golumbic's Chordal Graph Characterization via Theorem `\ref{ng}`**: viewing a finite
simple graph `G` as the symmetric (hence weakly quasi-transitive) digraph `G.toDigraph`,
`isSymmetric_not_hasForbiddenFigureOne` removes the Figure 1 obstruction in `theorem_ng` and
recovers the characterization of chordal graphs by absence of induced cycles of length at least
`4`. -/
theorem chordal_graph_recovery_via_ng {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsChordal ↔ ∀ m : ℕ, 4 ≤ m → IsEmpty (SimpleGraph.cycleGraph m ↪g G) := by
  rw [← isChordal_toDigraph_iff G,
    theorem_ng G.isLoopless_toDigraph G.isSymmetric_toDigraph.isWeaklyQuasiTransitive,
    and_iff_left (isSymmetric_not_hasForbiddenFigureOne G.isSymmetric_toDigraph),
    symmPart_of_isSymmetric G.isSymmetric_toDigraph,
    symmetric_isChordal_iff_no_induced_cycle_ge_four G.isSymmetric_toDigraph,
    G.toSimpleGraphInclusive_toDigraph]

/-- Positive and negative chordality witnesses for non-semicomplete weakly quasi-transitive
digraphs:
1. `wqtStrictFinFive` is loopless, weakly quasi-transitive, and chordal, while failing to be
   quasi-transitive, symmetric, extended semicomplete, or locally semicomplete.
2. `(SimpleGraph.cycleGraph 4).toDigraph` is loopless, weakly quasi-transitive, non-semicomplete,
   and Figure-1-free, yet fails chordality because its symmetric part is not chordal.
3. Adding an isolated vertex to `cycTournamentFinThree` on `Fin 4` yields a loopless, weakly
   quasi-transitive, non-semicomplete digraph whose symmetric part is chordal, yet which contains
   a Figure 1 forbidden subdigraph and fails chordality. -/
theorem exists_wqt_chordal_and_non_chordal_witnesses :
    (wqtStrictFinFive.IsLoopless ∧ wqtStrictFinFive.IsWeaklyQuasiTransitive ∧
      wqtStrictFinFive.IsChordal ∧ ¬ wqtStrictFinFive.IsQuasiTransitive ∧
      ¬ wqtStrictFinFive.IsSymmetric ∧ ¬ wqtStrictFinFive.IsExtendedSemicomplete ∧
      ¬ wqtStrictFinFive.IsLocallySemicomplete) ∧
    ((SimpleGraph.cycleGraph 4).toDigraph.IsLoopless ∧
      (SimpleGraph.cycleGraph 4).toDigraph.IsWeaklyQuasiTransitive ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsSemicomplete ∧
      ¬ HasForbiddenFigureOne (SimpleGraph.cycleGraph 4).toDigraph ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.symmPart.IsChordal ∧
      ¬ (SimpleGraph.cycleGraph 4).toDigraph.IsChordal) ∧
    (∃ E : Digraph (Fin 4), E.IsLoopless ∧ E.IsWeaklyQuasiTransitive ∧
      ¬ E.IsSemicomplete ∧ E.symmPart.IsChordal ∧
      HasForbiddenFigureOne E ∧ ¬ E.IsChordal) := by
  obtain ⟨h1, ⟨hc4L, hc4W, hc4ns, hc4free, hc4sc, hc4nc⟩, ⟨E, hEL, hEW, hEns, hES, hEnfree,
    hEnc⟩⟩ :=
    Digraph.exists_wqt_chordal_and_non_chordal_witnesses
  refine ⟨h1, ⟨hc4L, hc4W, hc4ns, not_hasForbiddenFigureOne_iff.mpr hc4free, hc4sc, hc4nc⟩,
    ⟨E, hEL, hEW, hEns, hES, hasForbiddenFigureOne_iff_not_isForbiddenSemicompleteFree.mpr hEnfree,
      hEnc⟩⟩

end TheoremNgAndCorollaries

end Papers.arxiv_2008_03568
