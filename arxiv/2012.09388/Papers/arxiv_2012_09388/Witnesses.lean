module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiatu Li, "Formalization of PAL$\cdot$S5 in
   Proof Assistant", arXiv:2012.09388, https://arxiv.org/abs/2012.09388. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Modal.Unimodal.Cube
public import Papers.arxiv_2012_09388.Completeness

/-!
# Intended-Domain Witnesses and Cslib Unimodal S5 Bridge

This module provides:
1. Non-degenerate intended-domain witnesses for the PAL·S5 definitions and main theorems in
   `arXiv:2012.09388`, including a 2-agent, 3-world Muddy Children S5 model (cited in Section 2.2)
   exhibiting genuine epistemic knowledge gain under public announcement, non-triviality of
   `Provable`/`Tautology`, distinct maximal consistent sets in `henkinWorlds`, and a concrete
   instantiation of `dcomplete_extension_lindenbaum` (Section 5.2).
2. A semantic bridge connecting unimodal static PAL·S5 validity and provability to upstream
   `Cslib.Logic.Modal.Unimodal.S5`.

## Main definitions

* `Papers.arxiv_2012_09388.muddyModel` — 2-agent, 3-world S5 Kripke model for the two-child
  Muddy Children scenario after the announcement that at least one child is muddy.
* `Papers.arxiv_2012_09388.toCslibStatic` and `Papers.arxiv_2012_09388.Worlds.toCslibUnimodal`
  — translation between unimodal PAL·S5 and `Cslib.Logic.Modal.Unimodal`.

## Main results

* `Papers.arxiv_2012_09388.muddy_announcement_knowledge_gain` — in `muddyModel` at world `2`
  (both muddy), Alice initially does not know `p`, yet after Bob publicly announces `¬□_Bob q`,
  Alice knows `p`, and the static reduction `reduce` agrees with the dynamic formula.
* `Papers.arxiv_2012_09388.exists_two_distinct_deciderWorlds` — non-degeneracy of the Henkin
  model carrier `DeciderWorld Bool Bool`.
* `Papers.arxiv_2012_09388.provable_iff_mem_cslib_S5` — equivalence between provability in the
  unimodal Hilbert S5 system and membership in `Cslib.Logic.Modal.Unimodal.S5` over all world
  types at the atom universe level.
-/

public section

namespace Papers.arxiv_2012_09388

universe u w

section MuddyChildrenWitness

/-- The two agents in the two-child Muddy Children witness (`arXiv:2012.09388`, Section 2.2). -/
inductive MuddyAgent : Type
  /-- Agent Alice. -/
  | alice : MuddyAgent
  /-- Agent Bob. -/
  | bob : MuddyAgent
  deriving DecidableEq

/-- The two atomic propositions in the two-child Muddy Children witness
(`arXiv:2012.09388`, Section 2.2). -/
inductive MuddyAtom : Type
  /-- Atomic proposition "Alice's forehead is muddy". -/
  | aliceMuddy : MuddyAtom
  /-- Atomic proposition "Bob's forehead is muddy". -/
  | bobMuddy : MuddyAtom
  deriving DecidableEq

/-- Two-agent, three-world S5 epistemic model for the Muddy Children puzzle after the public
announcement that at least one child is muddy (`arXiv:2012.09388`, Section 2.2):
* world `0`: Alice muddy (`p`), Bob clean (`¬q`);
* world `1`: Alice clean (`¬p`), Bob muddy (`q`);
* world `2`: both muddy (`p ∧ q`).
Alice observes `q` (partition `{0} | {1, 2}`), while Bob observes `p` (partition `{1} | {0, 2}`).
-/
def muddyModel : Worlds MuddyAtom MuddyAgent (Fin 3) where
  f s a :=
    match a with
    | .aliceMuddy => s ≠ 1
    | .bobMuddy => s ≠ 0
  view ag s t :=
    match ag with
    | .alice => (s ≠ 0) ↔ (t ≠ 0)
    | .bob => (s ≠ 1) ↔ (t ≠ 1)
  equiv ag := by
    cases ag with
    | alice => exact ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
    | bob => exact ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- In `muddyModel` at world `2` (both muddy), Alice does not initially know `p`, Bob's
announcement `¬□_Bob q` holds, after Bob announces `¬□_Bob q` Alice knows `p`, and `reduce`
eliminates the announcement into a static formula true at `(muddyModel, 2)`. -/
theorem muddy_announcement_knowledge_gain :
    let p : Sentence MuddyAtom MuddyAgent := .atomProp .aliceMuddy
    let q : Sentence MuddyAtom MuddyAgent := .atomProp .bobMuddy
    let bobIgnorant : Sentence MuddyAtom MuddyAgent := (Sentence.box .bob q).neg
    let afterAnnounce : Sentence MuddyAtom MuddyAgent := .announce bobIgnorant (.box .alice p)
    ¬ evaluate muddyModel 2 (.box .alice p) ∧
      evaluate muddyModel 2 bobIgnorant ∧
      evaluate muddyModel 2 afterAnnounce ∧
      Sentence.Static (reduce afterAnnounce) ∧
      evaluate muddyModel 2 (reduce afterAnnounce) := by
  dsimp only
  have hNotKnow : ¬ evaluate muddyModel 2 (.box .alice (.atomProp .aliceMuddy)) := by
    rw [evaluate_box]
    intro h
    have h1 := h 1 (by simp [muddyModel])
    rw [evaluate_atomProp] at h1
    simp [muddyModel] at h1
  have hBobIgnorant2 : evaluate muddyModel 2 (Sentence.box .bob (.atomProp .bobMuddy)).neg := by
    rw [evaluate_neg, evaluate_box]
    intro h
    have h0 := h 0 (by simp [muddyModel])
    rw [evaluate_atomProp] at h0
    simp [muddyModel] at h0
  have hBobKnows1 : evaluate muddyModel 1 (.box .bob (.atomProp .bobMuddy)) := by
    rw [evaluate_box]
    intro t ht
    rw [evaluate_atomProp]
    have ht1 : t = 1 := by
      have : (1 : Fin 3) ≠ 1 ↔ t ≠ 1 := ht
      by_contra hne
      exact (this.mpr hne) rfl
    subst ht1
    simp [muddyModel]
  have hAfter :
      evaluate muddyModel 2
        (.announce (Sentence.box .bob (.atomProp .bobMuddy)).neg
          (.box .alice (.atomProp .aliceMuddy))) := by
    rw [evaluate_announce]
    intro hAnn
    rw [evaluate_box]
    intro t ht
    obtain ⟨hview, hPredT⟩ := (muddyModel.restrict_view_of_pred hAnn .alice t).mp ht
    rw [evaluate_atomProp, Worlds.restrict_f]
    match t with
    | ⟨0, _⟩ => simp [muddyModel] at hview
    | ⟨1, _⟩ =>
      rw [evaluate_neg] at hPredT
      exact False.elim (hPredT hBobKnows1)
    | ⟨2, _⟩ => simp [muddyModel]
  exact ⟨hNotKnow, hBobIgnorant2, hAfter, static_reduce _,
    (evaluate_reduce _ muddyModel 2).mp hAfter⟩

/-- Non-triviality of provability: an atomic proposition is not provable in S5. -/
theorem not_provable_atomProp_muddy :
    ¬ Provable (Sentence.atomProp .aliceMuddy : Sentence MuddyAtom MuddyAgent) := by
  intro hprov
  have hval := soundness_model muddyModel 1 hprov
  rw [evaluate_atomProp] at hval
  simp [muddyModel] at hval

/-- Joint non-vacuity and non-degeneracy of `DeciderWorld`: there exist two distinct maximal
consistent sets in `henkinWorlds MuddyAtom MuddyAgent`, one deciding `aliceMuddy` and the other
deciding `¬aliceMuddy`. -/
theorem exists_two_distinct_deciderWorlds :
    ∃ w₁ w₂ : DeciderWorld MuddyAtom MuddyAgent,
      w₁ ≠ w₂ ∧
      decides w₁ (.atomProp .aliceMuddy) ∧
      decides w₂ (Sentence.atomProp .aliceMuddy).neg := by
  have hnp1 : ¬ Provable (Sentence.atomProp .aliceMuddy : Sentence MuddyAtom MuddyAgent) :=
    not_provable_atomProp_muddy
  have hnp2 : ¬ Provable (Sentence.atomProp .aliceMuddy : Sentence MuddyAtom MuddyAgent).neg := by
    intro hprov
    have hval := soundness_model muddyModel 2 hprov
    rw [evaluate_neg, evaluate_atomProp] at hval
    exact hval (by simp [muddyModel])
  obtain ⟨w₂, hw₂⟩ := dcomplete_extension _ (consistentSet_singleton_neg_of_not_provable hnp1)
  obtain ⟨w₁, hw₁⟩ := dcomplete_extension _ (consistentSet_singleton_neg_of_not_provable hnp2)
  have hw₁p : decides w₁ (.atomProp .aliceMuddy) := by
    have hnn : decides w₁ (Sentence.atomProp .aliceMuddy).neg.neg := hw₁ _ rfl
    exact w₁.mp (w₁.decides_of_provable ((provable_iff _).mpr ⟨.ax3 _, .ax3 _⟩)) hnn
  have hw₂np : decides w₂ (Sentence.atomProp .aliceMuddy).neg := hw₂ _ rfl
  refine ⟨w₁, w₂, ?_, hw₁p, hw₂np⟩
  intro heq
  subst heq
  exact w₁.not_and_neg (.atomProp .aliceMuddy) ⟨hw₁p, hw₂np⟩

end MuddyChildrenWitness

section LindenbaumWitness

/-- Concrete non-vacuity witness of the Lindenbaum extension theorem
`dcomplete_extension_lindenbaum` on `Sentence Bool Bool`. -/
theorem lindenbaum_extension_witness :
    ∃ d' : DeciderWorld Bool Bool, decides d' (.atomProp true) := by
  have hnp : ¬ Provable (Sentence.atomProp true : Sentence Bool Bool).neg := by
    intro hprov
    let M : Worlds Bool Bool Unit :=
      { f := fun _ b ↦ b = true
        view := fun _ _ _ ↦ True
        equiv := fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩ }
    have hval := soundness_model M () hprov
    rw [evaluate_neg, evaluate_atomProp] at hval
    exact hval rfl
  obtain ⟨d', hd'⟩ :=
    dcomplete_extension_lindenbaum _ (consistentSet_singleton_neg_of_not_provable hnp)
  have hnn : decides d' (Sentence.atomProp true).neg.neg := hd' _ rfl
  exact ⟨d', d'.mp (d'.decides_of_provable ((provable_iff _).mpr ⟨.ax3 _, .ax3 _⟩)) hnn⟩

end LindenbaumWitness

section CslibBridge

open Cslib.Logic.Modal

variable {α : Type u} {W : Type w}

/-- Translates a static unimodal PAL sentence (`agent = Unit`) into a
`Cslib.Logic.Modal.Unimodal.Proposition α`. -/
def toCslibStatic : Sentence α Unit → Unimodal.Proposition α
  | .atomProp p => .atom p
  | .perp => .false
  | .imply φ ψ => Proposition.imp (toCslibStatic φ) (toCslibStatic ψ)
  | .box _ φ => Cslib.Logic.HasBox.box (toCslibStatic φ)
  | .announce _ _ => .false

/-- Converts a unimodal S5 model `Worlds α Unit W` into a `Cslib.Logic.Modal.Unimodal.Model W α`.
-/
def Worlds.toCslibUnimodal (M : Worlds α Unit W) : Unimodal.Model W α where
  r _ s ws := M.view () s (ws PUnit.unit)
  v := M.f

/-- The Cslib model `M.toCslibUnimodal` satisfies the Cslib S5 frame conditions (reflexivity,
transitivity, and right-Euclideaness). -/
theorem Worlds.toCslibUnimodal_s5 (M : Worlds α Unit W) :
    Std.Refl M.toCslibUnimodal.rel ∧
      IsTrans W M.toCslibUnimodal.rel ∧
      Relation.RightEuclidean M.toCslibUnimodal.rel := by
  refine ⟨⟨fun s ↦ M.refl () s⟩, ⟨fun _ _ _ h₁ h₂ ↦ M.trans h₁ h₂⟩,
    ⟨fun h₁ h₂ ↦ M.trans (M.symm h₁) h₂⟩⟩

/-- Converts a `Cslib.Logic.Modal.Unimodal.Model W α` satisfying the Cslib S5 frame conditions
into a unimodal `Worlds α Unit W`. -/
def worldsOfCslib (m : Unimodal.Model W α)
    (hm : Std.Refl m.rel ∧ IsTrans W m.rel ∧ Relation.RightEuclidean m.rel) :
    Worlds α Unit W where
  f := m.v
  view _ := m.rel
  equiv _ :=
    { refl := fun s ↦ hm.1.refl s
      symm := fun {s _} hst ↦ hm.2.2.rightEuclidean hst (hm.1.refl s)
      trans := fun {s t r} hst htr ↦ hm.2.1.trans s t r hst htr }

/-- Semantic agreement between `evaluate` on `M` and `Cslib.Logic.Modal.Satisfies` on
`M.toCslibUnimodal` for every static unimodal sentence. -/
theorem evaluate_iff_cslib_satisfies_toCslibUnimodal (M : Worlds α Unit W)
    {φ : Sentence α Unit} (hStatic : Sentence.Static φ) :
    ∀ s : W, evaluate M s φ ↔ Satisfies M.toCslibUnimodal s (toCslibStatic φ) := by
  induction hStatic with
  | atomProp p =>
    intro s
    rw [evaluate_atomProp]
    exact Iff.rfl
  | perp =>
    intro s
    rw [evaluate_perp]
    exact Iff.rfl
  | imply _ _ ihφ ihψ =>
    intro s
    rw [evaluate_imply, ihφ s, ihψ s]
    exact (Satisfies.imp_iff_imp (m := M.toCslibUnimodal) (w := s)).symm
  | @box i ψ _ ih =>
    intro s
    cases i
    rw [evaluate_box]
    change (∀ t : W, M.view () s t → evaluate M t ψ) ↔
      Satisfies M.toCslibUnimodal s (Cslib.Logic.HasBox.box (toCslibStatic ψ))
    rw [derivation_def, Satisfies.box_iff_forall]
    exact forall₂_congr fun t _ ↦ ih t

/-- Semantic agreement between `evaluate` on `worldsOfCslib m hm` and
`Cslib.Logic.Modal.Satisfies` on `m` for every static unimodal sentence. -/
theorem evaluate_worldsOfCslib_iff_cslib_satisfies (m : Unimodal.Model W α)
    (hm : Std.Refl m.rel ∧ IsTrans W m.rel ∧ Relation.RightEuclidean m.rel)
    {φ : Sentence α Unit} (hStatic : Sentence.Static φ) :
    ∀ s : W, evaluate (worldsOfCslib m hm) s φ ↔ Satisfies m s (toCslibStatic φ) := by
  induction hStatic with
  | atomProp p =>
    intro s
    rw [evaluate_atomProp]
    exact Iff.rfl
  | perp =>
    intro s
    rw [evaluate_perp]
    exact Iff.rfl
  | imply _ _ ihφ ihψ =>
    intro s
    rw [evaluate_imply, ihφ s, ihψ s]
    exact (Satisfies.imp_iff_imp (m := m) (w := s)).symm
  | @box i ψ _ ih =>
    intro s
    cases i
    rw [evaluate_box]
    change (∀ t : W, m.rel s t → evaluate (worldsOfCslib m hm) t ψ) ↔
      Satisfies m s (Cslib.Logic.HasBox.box (toCslibStatic ψ))
    rw [derivation_def, Satisfies.box_iff_forall]
    exact forall₂_congr fun t _ ↦ ih t

/-- **Cslib Unimodal S5 Soundness & Completeness Bridge**: a static unimodal sentence `φ` is
provable in the Hilbert-style S5 system of `arXiv:2012.09388` iff its translation `toCslibStatic φ`
belongs to `Cslib.Logic.Modal.Unimodal.S5 W α` for every world type `W : Type u`. -/
theorem provable_iff_mem_cslib_S5 (φ : Sentence α Unit) (hStatic : Sentence.Static φ) :
    Provable φ ↔ ∀ (W : Type u), toCslibStatic φ ∈ Unimodal.S5 W α := by
  rw [← tautology_iff_provable φ hStatic, tautology_iff]
  constructor
  · intro hTaut W m hm s
    exact (evaluate_worldsOfCslib_iff_cslib_satisfies m hm hStatic s).mp
      (hTaut W (worldsOfCslib m hm) s)
  · intro hS5 W M s
    have hmem := hS5 W M.toCslibUnimodal M.toCslibUnimodal_s5 s
    exact (evaluate_iff_cslib_satisfies_toCslibUnimodal M hStatic s).mpr hmem

end CslibBridge

end Papers.arxiv_2012_09388

end
