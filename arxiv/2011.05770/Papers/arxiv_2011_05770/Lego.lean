module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05770.GraphJacobi
public import Papers.arxiv_2011_05770.Operators
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Combinatorics.Graph.Serre.Path.SpanningTree
import TauCeti.GroupTheory.GraphOfGroups.PathGroup
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# Lego Block Representation of Periodic Jacobi Matrices on Graphs and Trees

Formalizes the lego block representation from Section 1 of `arXiv:2011.05770v1`, identifying a
Jacobi operator on a cover (or universal cover) of any finite Serre graph $\calG$ with a
matrix-valued period-1 block Jacobi operator on a cover (or Cayley tree) of the $\ell$-petal rose:

* `dartStep`, `chordShift`, `legoCover`, `legoCoverProj`, `isCovering_legoCoverProj`,
  `connected_legoCover`, `isTree_legoCover_cayleyPerm`: given a spanning tree `T` and orientation
  `O` of `Γ` with `ℓ` non-tree chords indexed by `ch : ↥(O \ T.darts) ≃ Fin ℓ`, any permutation
  action `σ : Fin ℓ → Equiv.Perm V` yields a cover `legoCover Γ T O hO ch σ` of `Γ`. For
  `σ = cayleyPerm ℓ`, this is the universal covering tree $\calT$.
* `legoBlockParams`, `legoL2Equiv`, `legoL2Equiv_graphJacobiOp`, `graphDOSMeasure`,
  `graphDOSMeasure_eq_average`, `graphDOSMeasure_eq_dosMeasure`,
  `graphJacobiMatrix_legoCover_eq_reindex`, `graphEigenvalueCountingMeasure_legoCover`,
  `tendsto_graphEigenvalueCountingMeasure_of_tendsto_block`: unitary intertwining between the
  scalar graph Jacobi operator on `legoCover ... σ` and `blockJacobiOp σ (legoBlockParams ...)`,
  yielding the density of states identification `(1.1)`, finite-cover eigenvalue counting measure
  identification, and weak convergence transfer.

## Source correspondence

* Section 1: `legoCover`, `isTree_legoCover_cayleyPerm`, `legoBlockParams`,
  `legoL2Equiv_graphJacobiOp`, `graphDOSMeasure_eq_average` (`(1.1)`),
  `graphDOSMeasure_eq_dosMeasure`, `graphEigenvalueCountingMeasure_legoCover`,
  `tendsto_graphEigenvalueCountingMeasure_of_tendsto_block`.

## Formalization notes

None in the definitions and results below.
-/

public section

open MeasureTheory Filter Topology TauCeti
open scoped ENNReal InnerProduct InnerProductSpace lp Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_05770

section LegoCoverConstruction

/-- Rose-step label associated to a dart `e` relative to spanning tree `T`, orientation `O`,
and chord indexing `ch : ↥(O \ T.darts) ≃ Fin ℓ`: `none` on tree darts, `some (j, true)` on
positively oriented chords, and `some (j, false)` on their reverses. -/
noncomputable def dartStep (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (_hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (e : Γ.E) :
    Option (Fin ℓ × Bool) :=
  let _ := Classical.propDecidable
  if he : e ∈ O \ T.darts then some (ch ⟨e, he⟩, true)
  else if hr : Γ.rev e ∈ O \ T.darts then some (ch ⟨Γ.rev e, hr⟩, false)
  else none

private lemma dartStep_eq_ite (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (e : Γ.E) :
    dartStep Γ T hO ch e =
      let _ := Classical.propDecidable
      if he : e ∈ O \ T.darts then some (ch ⟨e, he⟩, true)
      else if hr : Γ.rev e ∈ O \ T.darts then some (ch ⟨Γ.rev e, hr⟩, false)
      else none := rfl

/-- Value of `dartStep` on a positively oriented chord dart. -/
theorem dartStep_of_mem_chord (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {e : Γ.E}
    (he : e ∈ O \ T.darts) :
    dartStep Γ T hO ch e = some (ch ⟨e, he⟩, true) := by
  classical
  rw [dartStep_eq_ite, dite_eq_left he]

/-- Value of `dartStep` on the reverse of a positively oriented chord dart. -/
theorem dartStep_of_rev_mem_chord (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {e : Γ.E}
    (hr : Γ.rev e ∈ O \ T.darts) :
    dartStep Γ T hO ch e = some (ch ⟨Γ.rev e, hr⟩, false) := by
  classical
  have hne : e ∉ O \ T.darts := fun he ↦
    SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e he.1 hr.1
  rw [dartStep_eq_ite, dite_eq_right hne, dite_eq_left hr]

/-- `dartStep` vanishes (`none`) on darts of the spanning tree `T`. -/
theorem dartStep_of_mem_tree (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {e : Γ.E}
    (he : e ∈ T.darts) :
    dartStep Γ T hO ch e = none := by
  classical
  have h1 : e ∉ O \ T.darts := fun h ↦ h.2 he
  have h2 : Γ.rev e ∉ O \ T.darts := fun h ↦ h.2 (T.rev_mem e he)
  rw [dartStep_eq_ite, dite_eq_right h1, dite_eq_right h2]

/-- A dart has `dartStep = none` if and only if it belongs to `T.darts`. -/
theorem dartStep_eq_none_iff (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (e : Γ.E) :
    dartStep Γ T hO ch e = none ↔ e ∈ T.darts := by
  refine ⟨fun h ↦ ?_, fun he ↦ dartStep_of_mem_tree Γ T hO ch he⟩
  by_contra hnot
  by_cases heO : e ∈ O
  · rw [dartStep_of_mem_chord Γ T hO ch ⟨heO, hnot⟩] at h; cases h
  · have hrO : Γ.rev e ∈ O := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).2 heO
    have hrnot : Γ.rev e ∉ T.darts := fun hr ↦
      hnot (by simpa [Γ.rev_rev] using T.rev_mem (Γ.rev e) hr)
    rw [dartStep_of_rev_mem_chord Γ T hO ch ⟨hrO, hrnot⟩] at h; cases h

/-- Reversing a dart negates its `dartStep` label via `revStep`. -/
@[simp] theorem dartStep_rev (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (e : Γ.E) :
    dartStep Γ T hO ch (Γ.rev e) = revStep (dartStep Γ T hO ch e) := by
  by_cases he : e ∈ O \ T.darts
  · have hrev : Γ.rev (Γ.rev e) ∈ O \ T.darts := by simpa [Γ.rev_rev] using he
    rw [dartStep_of_mem_chord Γ T hO ch he, dartStep_of_rev_mem_chord Γ T hO ch hrev, revStep_some]
    have hsub : (⟨Γ.rev (Γ.rev e), hrev⟩ : ↥(O \ T.darts)) = ⟨e, he⟩ :=
      Subtype.ext (Γ.rev_rev e)
    rw [hsub, Bool.not_true]
  · by_cases hr : Γ.rev e ∈ O \ T.darts
    · rw [dartStep_of_mem_chord Γ T hO ch hr, dartStep_of_rev_mem_chord Γ T hO ch hr, revStep_some]
      rfl
    · have heT : e ∈ T.darts := (dartStep_eq_none_iff Γ T hO ch e).mp (by
        by_contra hnot
        by_cases heO : e ∈ O
        · exact he ⟨heO, fun hT ↦ hnot (dartStep_of_mem_tree Γ T hO ch hT)⟩
        · have hrO := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).2 heO
          exact hr ⟨hrO, fun hT ↦ hnot (dartStep_of_mem_tree Γ T hO ch
            (by simpa [Γ.rev_rev] using T.rev_mem _ hT))⟩)
      rw [dartStep_of_mem_tree Γ T hO ch (T.rev_mem e heT),
        dartStep_of_mem_tree Γ T hO ch heT, revStep_none]

/-- Fiber permutation induced by traversing a single dart `e` of `Γ`. -/
noncomputable def chordShift (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (e : Γ.E) : Equiv.Perm V :=
  match dartStep Γ T hO ch e with
  | none => 1
  | some (j, true) => σ j
  | some (j, false) => (σ j)⁻¹

/-- `chordShift` acts on fiber element `v` by `stepTarget σ v (dartStep ...)`. -/
theorem chordShift_apply_eq_stepTarget (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (e : Γ.E) (v : V) :
    chordShift Γ T hO ch σ e v = stepTarget σ v (dartStep Γ T hO ch e) := by
  dsimp only [chordShift]
  cases dartStep Γ T hO ch e with
  | none => rw [stepTarget_none]; rfl
  | some jb => rcases jb with ⟨j, b⟩; cases b <;> simp

/-- `chordShift` on the reversed dart `Γ.rev e` is the inverse permutation. -/
@[simp] theorem chordShift_rev (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (e : Γ.E) :
    chordShift Γ T hO ch σ (Γ.rev e) = (chordShift Γ T hO ch σ e)⁻¹ := by
  dsimp only [chordShift]
  rw [dartStep_rev]
  cases dartStep Γ T hO ch e with
  | none => simp
  | some jb => rcases jb with ⟨j, b⟩; cases b <;> simp

/-- The lego cover of `Γ` obtained by placing copies of the spanning tree `T` at each vertex of
`coverOfPerm ℓ σ` and gluing the cut chords via `σ`. -/
@[expose, instance_reducible]
noncomputable def legoCover (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) : SerreGraph where
  V := V × Γ.V
  E := V × Γ.E
  src d := (d.1, Γ.src d.2)
  rev d := (chordShift Γ T hO ch σ d.2 d.1, Γ.rev d.2)
  rev_rev d := by rcases d with ⟨v, e⟩; simp
  rev_ne d hd := Γ.rev_ne d.2 (congrArg Prod.snd hd)

/-- Definitional unfolding of `legoCover`. -/
theorem legoCover_def (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) :
    legoCover Γ T O hO ch σ =
      { V := V × Γ.V
        E := V × Γ.E
        src := fun d ↦ (d.1, Γ.src d.2)
        rev := fun d ↦ (chordShift Γ T hO ch σ d.2 d.1, Γ.rev d.2)
        rev_rev := fun ⟨v, e⟩ ↦ by simp
        rev_ne := fun d hd ↦ Γ.rev_ne d.2 (congrArg Prod.snd hd) } := rfl

/-- Source vertex of a dart in `legoCover`. -/
@[simp] theorem legoCover_src (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (d : V × Γ.E) :
    (legoCover Γ T O hO ch σ).src d = (d.1, Γ.src d.2) := rfl

/-- Reverse dart in `legoCover`. -/
@[simp] theorem legoCover_rev (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (d : V × Γ.E) :
    (legoCover Γ T O hO ch σ).rev d = (chordShift Γ T hO ch σ d.2 d.1, Γ.rev d.2) := rfl

/-- Target vertex of a dart in `legoCover`. -/
@[simp] theorem legoCover_tgt (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (d : V × Γ.E) :
    (legoCover Γ T O hO ch σ).tgt d =
      (stepTarget σ d.1 (dartStep Γ T hO ch d.2), Γ.tgt d.2) := by
  rw [SerreGraph.tgt_def, legoCover_rev, legoCover_src, chordShift_apply_eq_stepTarget, Γ.src_rev]

/-- Vertex equality on `legoCover` is decidable when vertex equality on `V` and `Γ.V` is. -/
noncomputable instance legoCover_decidableEqV (Γ : SerreGraph) (T : Γ.SpanningTree)
    (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) [DecidableEq V] [DecidableEq Γ.V] :
    DecidableEq (legoCover Γ T O hO ch σ).V :=
  inferInstanceAs (DecidableEq (V × Γ.V))

/-- `legoCover` has finite vertex set when `V` and `Γ.V` are finite. -/
noncomputable instance legoCover_fintypeV (Γ : SerreGraph) (T : Γ.SpanningTree)
    (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) [Fintype V] [Fintype Γ.V] :
    Fintype (legoCover Γ T O hO ch σ).V :=
  inferInstanceAs (Fintype (V × Γ.V))

/-- `legoCover` has finite dart set when `V` and `Γ.E` are finite. -/
noncomputable instance legoCover_fintypeE (Γ : SerreGraph) (T : Γ.SpanningTree)
    (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) [Fintype V] [Fintype Γ.E] :
    Fintype (legoCover Γ T O hO ch σ).E :=
  inferInstanceAs (Fintype (V × Γ.E))

/-- `legoCover` has nonempty vertex set when `V` and `Γ.V` are nonempty. -/
noncomputable instance legoCover_nonemptyV (Γ : SerreGraph) (T : Γ.SpanningTree)
    (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) [Nonempty V] [Nonempty Γ.V] :
    Nonempty (legoCover Γ T O hO ch σ).V :=
  inferInstanceAs (Nonempty (V × Γ.V))

/-- Canonical projection morphism from `legoCover Γ T O hO ch σ` onto `Γ`. -/
@[expose] noncomputable def legoCoverProj (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) :
    (legoCover Γ T O hO ch σ).Hom Γ where
  mapV := Prod.snd
  mapE := Prod.snd
  map_src _ := rfl
  map_rev _ := rfl

/-- Vertex map of `legoCoverProj` forgets the fiber coordinate. -/
@[simp] theorem legoCoverProj_mapV (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (x : V × Γ.V) :
    (legoCoverProj Γ T O hO ch σ).mapV x = x.2 := rfl

/-- Dart map of `legoCoverProj` forgets the fiber coordinate. -/
@[simp] theorem legoCoverProj_mapE (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (d : V × Γ.E) :
    (legoCoverProj Γ T O hO ch σ).mapE d = d.2 := rfl

/-- `legoCoverProj` is a covering map onto `Γ`. -/
theorem isCovering_legoCoverProj (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) :
    IsCovering (legoCoverProj Γ T O hO ch σ) := by
  rw [isCovering_iff]
  intro ⟨v, u⟩
  refine ⟨fun d₁ d₂ h ↦ Subtype.ext ?_, fun e ↦ ⟨⟨(v, e.1), by simp [e.2]⟩, Subtype.ext rfl⟩⟩
  have h1 := d₁.2
  have h2 := d₂.2
  rw [legoCover_src] at h1 h2
  have hfst : d₁.1.1 = d₂.1.1 := (congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm
  have hsnd : d₁.1.2 = d₂.1.2 := by
    have h' := congrArg (fun e ↦ e.1) h
    rw [starMap_val, starMap_val, legoCoverProj_mapE, legoCoverProj_mapE] at h'
    exact h'
  exact Prod.ext hfst hsnd

/-- `legoCover` preserves leaflessness. -/
theorem isLeafless_legoCover (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (hΓ : IsLeafless Γ) :
    IsLeafless (legoCover Γ T O hO ch σ) :=
  (isCovering_legoCoverProj Γ T O hO ch σ).isLeafless hΓ

/-- Fiber endpoint tracking along any path in `legoCover`. -/
theorem walkEnd_darts_mapPath_legoCoverProj {Γ : SerreGraph} {T : Γ.SpanningTree} {O : Set Γ.E}
    {hO : Γ.IsOrientation O} {ℓ : ℕ} {ch : ↥(O \ T.darts) ≃ Fin ℓ} {V : Type*}
    {σ : Fin ℓ → Equiv.Perm V} {a b : (legoCover Γ T O hO ch σ).V}
    (q : (legoCover Γ T O hO ch σ).Path a b) :
    b.1 = walkEnd σ a.1
      ((SerreGraph.Path.darts Γ ((legoCoverProj Γ T O hO ch σ).toPrefunctor.mapPath q)).map
        (dartStep Γ T hO ch)) := by
  induction q with
  | nil => simp
  | @cons x y q d ih =>
    have hs : d.1.1 = x.1 := by simpa [legoCover_src] using congrArg Prod.fst d.2.1
    have ht : y.1 = stepTarget σ d.1.1 (dartStep Γ T hO ch d.1.2) := by
      simpa [legoCover_tgt] using (congrArg Prod.fst d.2.2).symm
    rw [Prefunctor.mapPath_cons, SerreGraph.Path.darts_cons, List.map_append, List.map_singleton,
      walkEnd_append, SerreGraph.Hom.toPrefunctor_map_val, legoCoverProj_mapE, ← ih,
      walkEnd_cons, walkEnd_nil, ← hs]
    exact ht

private lemma walkWord_dartStep_singleton_rev (Γ : SerreGraph) (T : Γ.SpanningTree)
    {O : Set Γ.E} (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ)
    (e : Γ.E) :
    walkWord [dartStep Γ T hO ch (Γ.rev e)] = (walkWord [dartStep Γ T hO ch e])⁻¹ := by
  rw [dartStep_rev]
  cases dartStep Γ T hO ch e with
  | none => simp
  | some jb =>
    rcases jb with ⟨j, b⟩
    rw [revStep_some, walkWord_cons_some, walkWord_cons_some, walkWord_nil, mul_one, mul_one]
    rw [FreeGroup.inv_mk]; cases b <;> rfl

private lemma weight_dartStep_eq (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {a b : Γ.V}
    (p : Γ.Path a b) :
    p.weight (fun {i j} (e : @Quiver.Hom Γ.V Γ.toQuiver i j) ↦ walkWord [dartStep Γ T hO ch e.1]) =
      walkWord ((SerreGraph.Path.darts Γ p).map (dartStep Γ T hO ch)) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Quiver.Path.weight_cons, ih, SerreGraph.Path.darts_cons, List.map_append,
      List.map_singleton, walkWord_append]

private lemma walkWord_darts_map_dartStep_eq (Γ : SerreGraph) (T : Γ.SpanningTree)
    {O : Set Γ.E} (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ)
    {u : Γ.V} (p : Γ.Path u u) :
    walkWord ((SerreGraph.Path.darts Γ p).map (dartStep Γ T hO ch)) =
      FreeGroup.map ch (T.pathGroupEquivFreeGroup u hO (SerreGraph.PathGroup.ofPath p)) := by
  let f₁ : SerreGraph.PathGroup Γ u →* FreeGroup (Fin ℓ) :=
    SerreGraph.PathGroup.lift (fun e ↦ walkWord [dartStep Γ T hO ch e])
      (walkWord_dartStep_singleton_rev Γ T hO ch)
  let f₂ : SerreGraph.PathGroup Γ u →* FreeGroup (Fin ℓ) :=
    (FreeGroup.map ch).comp (T.pathGroupEquivFreeGroup u hO).toMonoidHom
  have hcomp : f₁.comp (T.pathGroupEquivFreeGroup u hO).symm.toMonoidHom =
      f₂.comp (T.pathGroupEquivFreeGroup u hO).symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun x ↦ ?_
    have htree : ∀ {a b : Γ.V} (t : Γ.Path a b), (∀ e ∈ SerreGraph.Path.darts Γ t, e ∈ T.darts) →
        t.weight (fun {i j} (e : @Quiver.Hom Γ.V Γ.toQuiver i j) ↦
          walkWord [dartStep Γ T hO ch e.1]) = 1 := fun t ht ↦ by
      rw [weight_dartStep_eq]
      induction t with
      | nil => simp
      | cons t e ih =>
        rw [SerreGraph.Path.darts_cons, List.map_append, List.map_singleton, walkWord_append,
          ih fun d hd ↦ ht d (by simp [hd]),
          dartStep_of_mem_tree Γ T hO ch (ht e.1 (by simp)), walkWord_cons_none, walkWord_nil,
          mul_one]
    have hx₁ :
        f₁ ((T.pathGroupEquivFreeGroup u hO).symm (FreeGroup.of x)) = FreeGroup.of (ch x) := by
      rw [SerreGraph.SpanningTree.pathGroupEquivFreeGroup_symm_of,
        SerreGraph.SpanningTree.loop_def, SerreGraph.PathGroup.lift_ofPath,
        Quiver.Path.weight_comp, Quiver.Path.weight_cons,
        htree _ (fun _ ↦ T.mem_of_mem_darts_path), htree _ (fun _ ↦ T.mem_of_mem_darts_path),
        one_mul, mul_one, SerreGraph.dart_val, dartStep_of_mem_chord Γ T hO ch x.2,
        walkWord_cons_some, walkWord_nil, mul_one, FreeGroup.of]
    have hx₂ :
        f₂ ((T.pathGroupEquivFreeGroup u hO).symm (FreeGroup.of x)) = FreeGroup.of (ch x) := by
      simp [f₂, FreeGroup.map.of]
    exact hx₁.trans hx₂.symm
  have hhom : f₁ = f₂ := MonoidHom.ext fun g ↦ by
    simpa using DFunLike.congr_fun hcomp (T.pathGroupEquivFreeGroup u hO g)
  have hval := DFunLike.congr_fun hhom (SerreGraph.PathGroup.ofPath p)
  dsimp only [f₁, f₂, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe] at hval
  rw [SerreGraph.PathGroup.lift_ofPath, weight_dartStep_eq] at hval
  exact hval

private def liftTreePath (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (v : V) :
    ∀ {u₁ u₂ : Γ.V} (p : Γ.Path u₁ u₂), (∀ e ∈ SerreGraph.Path.darts Γ p, e ∈ T.darts) →
      (legoCover Γ T O hO ch σ).Path (v, u₁) (v, u₂)
  | _, _, .nil, _ => .nil
  | _, _, .cons p e, hp =>
    let ih := liftTreePath Γ T O hO ch σ v p fun d hd ↦ hp d (by simp [hd])
    have heT : e.1 ∈ T.darts := hp e.1 (by simp)
    have htgt : (legoCover Γ T O hO ch σ).tgt (v, e.1) = (v, _) := by
      rw [legoCover_tgt, dartStep_of_mem_tree Γ T hO ch heT, stepTarget_none]
      exact Prod.ext rfl e.2.2
    ih.cons ⟨(v, e.1), by rw [legoCover_src]; exact Prod.ext rfl e.2.1, htgt⟩

private noncomputable def liftChordStep (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (v : V) (u : Γ.V) (j : Fin ℓ) (b : Bool) :
    (legoCover Γ T O hO ch σ).Path (v, u) (stepTarget σ v (some (j, b)), u) :=
  let c := ch.symm j
  let e : Γ.E := if b then c.1 else Γ.rev c.1
  let v' : V := stepTarget σ v (some (j, b))
  have hstep : dartStep Γ T hO ch e = some (j, b) := by
    cases b
    · have hrev : Γ.rev e ∈ O \ T.darts := by simp [e, Γ.rev_rev]
      rw [dartStep_of_rev_mem_chord Γ T hO ch hrev]
      congr 2
      have hc : (⟨Γ.rev e, hrev⟩ : ↥(O \ T.darts)) = c := Subtype.ext (by simp [e])
      rw [hc, ch.apply_symm_apply]
    · have he : e ∈ O \ T.darts := by simp [e]
      rw [dartStep_of_mem_chord Γ T hO ch he]
      congr 2
      have hc : (⟨e, he⟩ : ↥(O \ T.darts)) = c := Subtype.ext rfl
      rw [hc, ch.apply_symm_apply]
  let p₁ : (legoCover Γ T O hO ch σ).Path (v, u) (v, Γ.src e) :=
    liftTreePath Γ T O hO ch σ v (T.path u (Γ.src e)) fun _ ↦ T.mem_of_mem_darts_path
  let d : @Quiver.Hom (legoCover Γ T O hO ch σ).V (legoCover Γ T O hO ch σ).toQuiver
      (v, Γ.src e) (v', Γ.tgt e) :=
    ⟨(v, e), rfl, by rw [legoCover_tgt, hstep]⟩
  let p₂ : (legoCover Γ T O hO ch σ).Path (v', Γ.tgt e) (v', u) :=
    liftTreePath Γ T O hO ch σ v' (T.path (Γ.tgt e) u) fun _ ↦ T.mem_of_mem_darts_path
  (p₁.cons d).comp p₂

private noncomputable def liftWordPath (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (u : Γ.V) :
    ∀ (v : V) (L : List (Fin ℓ × Bool)),
      (legoCover Γ T O hO ch σ).Path (v, u) (walkEnd σ v (L.map some), u)
  | _, [] => .nil
  | v, (j, b) :: L =>
    (liftChordStep Γ T O hO ch σ v u j b).comp
      (liftWordPath Γ T O hO ch σ u (stepTarget σ v (some (j, b))) L)

/-- `legoCover Γ T O hO ch σ` is connected whenever `coverOfPerm ℓ σ` is connected. -/
theorem connected_legoCover (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (hcov : (coverOfPerm ℓ σ).Connected) :
    (legoCover Γ T O hO ch σ).Connected := by
  obtain ⟨⟨v₀⟩, hpre⟩ := (coverOfPerm ℓ σ).connected_iff.mp hcov
  obtain ⟨⟨u₀⟩, _⟩ := (Γ.restrict T.darts T.rev_mem).connected_iff.mp T.isTree.connected
  rw [(legoCover Γ T O hO ch σ).connected_iff, (legoCover Γ T O hO ch σ).preconnected_iff]
  refine ⟨⟨(v₀, u₀)⟩, fun ⟨v₁, u₁⟩ ⟨v₂, u₂⟩ ↦ ?_⟩
  obtain ⟨pv⟩ := ((coverOfPerm ℓ σ).preconnected_iff).mp hpre v₁ v₂
  have h1 := liftTreePath Γ T O hO ch σ v₁ (T.path u₁ u₂) fun _ ↦ T.mem_of_mem_darts_path
  have h2 := (liftWordPath Γ T O hO ch σ u₂ v₁ (wordOfPath pv)).cast rfl
    (by rw [walkEnd_wordOfPath])
  exact ⟨h1.comp h2⟩

/-- For `σ = cayleyPerm ℓ`, `legoCover Γ T O hO ch (cayleyPerm ℓ)` is a Serre tree (the universal
cover of `Γ`). -/
theorem isTree_legoCover_cayleyPerm (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) :
    (legoCover Γ T O hO ch (cayleyPerm ℓ)).IsTree := by
  rw [SerreGraph.isTree_iff]
  refine ⟨connected_legoCover Γ T O hO ch (cayleyPerm ℓ) (isTree_cayleyTree ℓ).connected, ?_⟩
  rw [SerreGraph.isAcyclic_iff]
  intro ⟨g, u⟩ q hq
  let p : Γ.Path u u := (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).toPrefunctor.mapPath q
  have hp_red : SerreGraph.Path.IsReduced Γ p :=
    isReduced_mapPath_of_isLocallyInjective
      (isCovering_legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).isLocallyInjective hq
  have hwe := walkEnd_darts_mapPath_legoCoverProj q
  change g = walkEnd (cayleyPerm ℓ) g ((SerreGraph.Path.darts Γ p).map (dartStep Γ T hO ch)) at hwe
  rw [walkEnd_cayleyPerm, walkWord_def, List.filterMap_map] at hwe
  have hw1 : walkWord ((SerreGraph.Path.darts Γ p).map (dartStep Γ T hO ch)) = 1 := by
    rw [walkWord_def, List.filterMap_map]; exact mul_eq_left.mp hwe.symm
  rw [walkWord_darts_map_dartStep_eq] at hw1
  have hch_inj : Function.Injective (FreeGroup.map ch) := fun x y hxy ↦ by
    have hcomp : (FreeGroup.map ch.symm).comp (FreeGroup.map ch) = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun z ↦ by simp
    have h1 := DFunLike.congr_fun hcomp x
    have h2 := DFunLike.congr_fun hcomp y
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, hxy] at h1
    exact h1.symm.trans h2
  have hw2 : FreeGroup.map ch (T.pathGroupEquivFreeGroup u hO (SerreGraph.PathGroup.ofPath p)) =
      FreeGroup.map ch (T.pathGroupEquivFreeGroup u hO 1) := by
    rw [hw1, map_one, map_one]
  have hp1 := (T.pathGroupEquivFreeGroup u hO).injective (hch_inj hw2)
  have hred_nil : SerreGraph.Path.reduce Γ p = Quiver.Path.nil := by
    have htp := congrArg SerreGraph.PathGroup.toPath hp1
    rw [SerreGraph.PathGroup.toPath_ofPath, SerreGraph.PathGroup.toPath_one] at htp
    exact htp
  have hp_nil : p = Quiver.Path.nil := by
    rwa [SerreGraph.Path.reduce_eq_self_of_isReduced Γ p hp_red] at hred_nil
  have hlen : q.length = 0 := by
    have hl := congrArg Quiver.Path.length hp_nil
    change ((legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).toPrefunctor.mapPath q).length = 0 at hl
    rwa [Prefunctor.length_mapPath] at hl
  exact Quiver.Path.eq_nil_of_length_zero q hlen

end LegoCoverConstruction

section LegoBlockRepresentation

/-- Block Jacobi parameters `(P.b, P.a)` in `BlockJacobiParams ℓ p` extracted from a finite
Serre graph `Γ` with spanning tree `T`, orientation `O`, chord bijection `ch`, vertex bijection
`eV : Γ.V ≃ Fin p`, and Jacobi parameters `J`. -/
@[expose] noncomputable def legoBlockParams (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) {O : Set Γ.E} (_hO : Γ.IsOrientation O) {ℓ p : ℕ}
    (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ) :
    BlockJacobiParams ℓ p where
  b := Matrix.of fun i j ↦
    (if i = j then (J.b (eV.symm i) : ℂ) else 0) +
      ∑ e : Γ.E, T.darts.indicator
        (fun e ↦ if Γ.src e = eV.symm i ∧ Γ.tgt e = eV.symm j then
          (J.a (Γ.toGeomEdge e) : ℂ) else 0) e
  hb := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    · let revEquiv : Γ.E ≃ Γ.E := ⟨Γ.rev, Γ.rev, Γ.rev_rev, Γ.rev_rev⟩
      rw [← Equiv.sum_comp revEquiv]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      dsimp only [revEquiv, Equiv.coe_fn_mk]
      by_cases hT : e ∈ T.darts
      · have hrT : Γ.rev e ∈ T.darts := T.rev_mem e hT
        rw [Set.indicator_of_mem hrT, Set.indicator_of_mem hT]
        simp only [Γ.src_rev, Γ.tgt_rev, Γ.toGeomEdge_rev]
        by_cases h1 : Γ.src e = eV.symm i <;> by_cases h2 : Γ.tgt e = eV.symm j <;> simp [h1, h2]
      · have hrT : Γ.rev e ∉ T.darts := fun hr ↦
          hT (by simpa [Γ.rev_rev] using T.rev_mem _ hr)
        rw [Set.indicator_of_notMem hrT, Set.indicator_of_notMem hT, star_zero]
  a := fun k ↦
    let ek := (ch.symm k).1
    Matrix.of fun i j ↦
      if eV (Γ.src ek) = i ∧ eV (Γ.tgt ek) = j then (J.a (Γ.toGeomEdge ek) : ℂ) else 0

/-- Entrywise formula for the diagonal block `(legoBlockParams ...).b`. -/
theorem legoBlockParams_b (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) {O : Set Γ.E} (hO : Γ.IsOrientation O) {ℓ p : ℕ}
    (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ)
    (i j : Fin p) :
    (legoBlockParams Γ T hO ch eV J).b i j =
      (if i = j then (J.b (eV.symm i) : ℂ) else 0) +
        ∑ e : Γ.E, T.darts.indicator
          (fun e ↦ if Γ.src e = eV.symm i ∧ Γ.tgt e = eV.symm j then
            (J.a (Γ.toGeomEdge e) : ℂ) else 0) e := rfl

/-- Entrywise formula for the `k`-th hopping block `(legoBlockParams ...).a k`. -/
theorem legoBlockParams_a (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) {O : Set Γ.E} (hO : Γ.IsOrientation O) {ℓ p : ℕ}
    (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ)
    (k : Fin ℓ) (i j : Fin p) :
    (legoBlockParams Γ T hO ch eV J).a k i j =
      if eV (Γ.src (ch.symm k).1) = i ∧ eV (Γ.tgt (ch.symm k).1) = j then
        (J.a (Γ.toGeomEdge (ch.symm k).1) : ℂ) else 0 := rfl

/-- Benchmark check: for the `ℓ`-petal rose, `legoBlockParams` reduces to `scalarJacobiParams`. -/
theorem legoBlockParams_rose_eq_scalarJacobiParams (ℓ : ℕ)
    (J : GraphJacobiParams (SerreGraph.rose (Fin ℓ))) :
    have _ : Fintype (SerreGraph.rose (Fin ℓ)).E := inferInstanceAs (Fintype (Fin ℓ × Bool))
    let Γ := SerreGraph.rose (Fin ℓ)
    let T := SerreGraph.roseTree (Fin ℓ)
    let O : Set Γ.E := {e | e.2 = true}
    let ch : ↥(O \ T.darts) ≃ Fin ℓ :=
      { toFun := fun x ↦ x.1.1
        invFun := fun k ↦
          ⟨(k, true), ⟨rfl, by rw [SerreGraph.roseTree_darts]; exact Set.notMem_empty _⟩⟩
        left_inv := fun ⟨⟨_, b⟩, hb, _⟩ ↦ Subtype.ext (Prod.ext rfl (Eq.symm (hb : b = true)))
        right_inv := fun _ ↦ rfl }
    let eV : Γ.V ≃ Fin 1 :=
      { toFun := fun _ ↦ 0
        invFun := fun _ ↦ PUnit.unit
        left_inv := fun _ ↦ rfl
        right_inv := fun i ↦ (Fin.eq_zero i).symm }
    legoBlockParams Γ T (SerreGraph.rose_isOrientation (Fin ℓ)) ch eV J =
      scalarJacobiParams (J.b PUnit.unit) (fun k ↦ J.a (Γ.toGeomEdge (k, true))) := by
  intro _ Γ T O ch eV
  refine BlockJacobiParams.ext (Matrix.ext fun i j ↦ ?_) (funext fun k ↦ Matrix.ext fun i j ↦ ?_)
  · fin_cases i; fin_cases j
    rw [legoBlockParams_b, scalarJacobiParams_b]
    simp [T, SerreGraph.roseTree_darts]
    rfl
  · fin_cases i; fin_cases j
    rw [legoBlockParams_a, scalarJacobiParams_a]
    dsimp only [ch, eV]
    simp only [Fin.isValue, Equiv.symm_mk, Equiv.coe_fn_mk, Fin.zero_eta]
    rw [ite_eq_left_iff]
    intro h
    exact False.elim (h ⟨rfl, rfl⟩)

/-- Canonical unitary equivalence `ℓ²(V × Γ.V, ℂ) ≃ₗᵢ[ℂ] VecL2 V p` induced by `eV : Γ.V ≃ Fin p`.
-/
@[expose] noncomputable def legoL2Equiv (V : Type*) {Γ : SerreGraph} {p : ℕ} (eV : Γ.V ≃ Fin p) :
    ℓ²(V × Γ.V, ℂ) ≃ₗᵢ[ℂ] VecL2 V p where
  toFun f := ⟨(fun v ↦ WithLp.toLp 2 fun i : Fin p ↦ f (v, eV.symm i) :
      PreLp fun _ : V ↦ EuclideanSpace ℂ (Fin p)),
    memℓp_gen (by
      have hf : Summable (fun x : V × Γ.V ↦ ‖f x‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
          (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      let eProd : V × Fin p ≃ V × Γ.V := Equiv.prodCongrRight fun _ ↦ eV.symm
      have hf' : Summable (fun x : V × Fin p ↦ ‖f (eProd x)‖ ^ 2) :=
        eProd.summable_iff.2 hf
      have hsum := ((summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).1 hf').2
      refine Summable.congr hsum fun v ↦ ?_
      have hn : ‖WithLp.toLp 2 (fun i : Fin p ↦ f (v, eV.symm i))‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ i : Fin p, ‖f (v, eV.symm i)‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
          EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun i : Fin p ↦ f (v, eV.symm i)))
      rw [hn, tsum_fintype]; rfl)⟩
  invFun g := ⟨(fun x : V × Γ.V ↦ (g x.1).ofLp (eV x.2) : PreLp fun _ : V × Γ.V ↦ ℂ),
    memℓp_gen (by
      have hg : Summable (fun v : V ↦ ‖g v‖ ^ 2) := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
          (lp.memℓp g).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      let eProd : V × Γ.V ≃ V × Fin p := Equiv.prodCongrRight fun _ ↦ eV
      have hsig : Summable (fun q : V × Fin p ↦ ‖(g q.1).ofLp q.2‖ ^ 2) :=
        (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).2
          ⟨fun _ ↦ (hasSum_fintype _).summable, by
            simp only [tsum_fintype]
            exact Summable.congr hg fun v ↦ EuclideanSpace.norm_sq_eq (g v)⟩
      refine Summable.congr (eProd.summable_iff.2 hsig) fun ⟨v, u⟩ ↦ ?_
      simp [eProd, ENNReal.toReal_ofNat])⟩
  left_inv f := lp.ext (funext fun ⟨v, u⟩ ↦ by simp)
  right_inv g := lp.ext (funext fun v ↦ PiLp.ext fun i ↦ by simp)
  map_add' _ _ := lp.ext (funext fun _ ↦ PiLp.ext fun _ ↦ rfl)
  map_smul' _ _ := lp.ext (funext fun _ ↦ PiLp.ext fun _ ↦ rfl)
  norm_map' f := by
    refine Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only
    have h2 : (2 : ℝ) = (2 : ℝ≥0∞).toReal := by norm_num
    rw [h2, lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    have hn1 : ∑' v : V, ‖WithLp.toLp 2 (fun i : Fin p ↦ f (v, eV.symm i))‖ ^
        (2 : ℝ≥0∞).toReal = ∑' v : V, ∑ i : Fin p, ‖f (v, eV.symm i)‖ ^ 2 :=
      tsum_congr fun v ↦ by
        simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
          EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (fun i : Fin p ↦ f (v, eV.symm i)))
    have hn2 : ∑' x : V × Γ.V, ‖f x‖ ^ (2 : ℝ≥0∞).toReal = ∑' x : V × Γ.V, ‖f x‖ ^ 2 := by
      simp [ENNReal.toReal_ofNat]
    let eProd : V × Fin p ≃ V × Γ.V := Equiv.prodCongrRight fun _ ↦ eV.symm
    have hf : Summable (fun x : V × Γ.V ↦ ‖f x‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_natCast] using
        (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hf' : Summable (fun x : V × Fin p ↦ ‖f (eProd x)‖ ^ 2) :=
      eProd.summable_iff.2 hf
    have hprod : ∑' v : V, ∑ i : Fin p, ‖f (v, eV.symm i)‖ ^ 2 =
        ∑' x : V × Γ.V, ‖f x‖ ^ 2 := by
      rw [← eProd.tsum_eq (fun x ↦ ‖f x‖ ^ 2), hf'.tsum_prod]
      exact tsum_congr fun v ↦ (tsum_fintype _).symm
    exact hn1.trans (hprod.trans hn2.symm)

/-- Pointwise evaluation of `legoL2Equiv`. -/
@[simp] theorem legoL2Equiv_apply {V : Type*} {Γ : SerreGraph} {p : ℕ} (eV : Γ.V ≃ Fin p)
    (f : ℓ²(V × Γ.V, ℂ)) (v : V) (i : Fin p) :
    (legoL2Equiv V eV f v).ofLp i = f (v, eV.symm i) := rfl

/-- Pointwise evaluation of `(legoL2Equiv V eV).symm`. -/
@[simp] theorem legoL2Equiv_symm_apply {V : Type*} {Γ : SerreGraph} {p : ℕ} (eV : Γ.V ≃ Fin p)
    (g : VecL2 V p) (v : V) (u : Γ.V) :
    (legoL2Equiv V eV).symm g (v, u) = (g v).ofLp (eV u) := rfl

/-- `legoL2Equiv` maps `lp.single 2 (v, u) 1` to `lp.single 2 v (EuclideanSpace.single (eV u) 1)`.
-/
@[simp] theorem legoL2Equiv_single {V : Type*} [DecidableEq V] {Γ : SerreGraph} [DecidableEq Γ.V]
    {p : ℕ} (eV : Γ.V ≃ Fin p) (v : V) (u : Γ.V) :
    legoL2Equiv V eV (lp.single 2 (v, u) (1 : ℂ)) =
      lp.single 2 v (EuclideanSpace.single (eV u) (1 : ℂ)) := by
  ext w i
  rw [legoL2Equiv_apply, lp.single_apply, lp.single_apply]
  by_cases hv : v = w
  · subst hv
    by_cases hi : eV u = i
    · have hu : u = eV.symm i := by rw [← hi, eV.symm_apply_apply]
      simp [hu, EuclideanSpace.single]
    · have hu : u ≠ eV.symm i := fun h ↦ hi (by rw [h, eV.apply_symm_apply])
      simp [hi, hu, EuclideanSpace.single]
  · simp [Ne.symm hv]

private noncomputable def legoStarEquiv (Γ : SerreGraph) (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) {V : Type*}
    (σ : Fin ℓ → Equiv.Perm V) (v : V) (u : Γ.V) :
    {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = (v, u)} ≃
      {e : Γ.E // Γ.src e = u} :=
  Equiv.ofBijective (starMap (legoCoverProj Γ T O hO ch σ) (v, u))
    ((isCovering_iff _).mp (isCovering_legoCoverProj Γ T O hO ch σ) (v, u))

private lemma sum_chord_rev_eq (Γ : SerreGraph) (T : Γ.SpanningTree) {O : Set Γ.E}
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) [Fintype Γ.E]
    (F : Γ.E → ℂ) :
    (∑ e : Γ.E, T.darts.indicator F e) +
      (∑ k : Fin ℓ, F (ch.symm k).1) +
      (∑ k : Fin ℓ, F (Γ.rev (ch.symm k).1)) =
      ∑ e : Γ.E, F e := by
  classical
  have hpart : ∀ e : Γ.E,
      T.darts.indicator F e +
        (O \ T.darts).indicator F e +
        (if Γ.rev e ∈ O \ T.darts then F e else 0) = F e := fun e ↦ by
    by_cases hT : e ∈ T.darts
    · have h1 : e ∉ O \ T.darts := fun h ↦ h.2 hT
      have h2 : Γ.rev e ∉ O \ T.darts := fun h ↦ h.2 (T.rev_mem e hT)
      simp [Set.indicator_of_mem hT, Set.indicator_of_notMem h1, h2]
    · by_cases heO : e ∈ O
      · have h1 : e ∈ O \ T.darts := ⟨heO, hT⟩
        have h2 : Γ.rev e ∉ O \ T.darts := fun h ↦
          SerreGraph.IsOrientation.rev_notMem_of_mem Γ hO e heO h.1
        simp [Set.indicator_of_notMem hT, Set.indicator_of_mem h1, h2]
      · have hrO : Γ.rev e ∈ O := (SerreGraph.IsOrientation.mem_rev_iff Γ hO e).2 heO
        have hrT : Γ.rev e ∉ T.darts := fun hr ↦
          hT (by simpa [Γ.rev_rev] using T.rev_mem _ hr)
        have h1 : e ∉ O \ T.darts := fun h ↦ heO h.1
        have h2 : Γ.rev e ∈ O \ T.darts := ⟨hrO, hrT⟩
        simp [Set.indicator_of_notMem hT, Set.indicator_of_notMem h1, h2]
  have hsum_all : (∑ e : Γ.E, T.darts.indicator F e) +
      (∑ e : Γ.E, (O \ T.darts).indicator F e) +
      (∑ e : Γ.E, if Γ.rev e ∈ O \ T.darts then F e else 0) = ∑ e : Γ.E, F e := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ hpart e
  have hch1 : ∑ k : Fin ℓ, F (ch.symm k).1 = ∑ e : Γ.E, (O \ T.darts).indicator F e := by
    let F₀ : ↥(O \ T.darts) → ℂ := fun x ↦ F x.1
    calc ∑ k : Fin ℓ, F (ch.symm k).1
        = ∑ k : Fin ℓ, F₀ (ch.symm k) := rfl
      _ = ∑ x : ↥(O \ T.darts), F x.1 := Equiv.sum_comp ch.symm F₀
      _ = ∑ e ∈ Finset.univ.filter (· ∈ O \ T.darts), F e :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ O \ T.darts))
            (p := (· ∈ O \ T.darts)) (fun _ ↦ by simp) F).symm
      _ = ∑ e : Γ.E, (O \ T.darts).indicator F e := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun e _ ↦ by simp [Set.indicator_apply]
  have hch2 : ∑ k : Fin ℓ, F (Γ.rev (ch.symm k).1) =
      ∑ e : Γ.E, if Γ.rev e ∈ O \ T.darts then F e else 0 := by
    let revEquiv : Γ.E ≃ Γ.E := ⟨Γ.rev, Γ.rev, Γ.rev_rev, Γ.rev_rev⟩
    let G₀ : ↥(O \ T.darts) → ℂ := fun x ↦ F (Γ.rev x.1)
    calc ∑ k : Fin ℓ, F (Γ.rev (ch.symm k).1)
        = ∑ k : Fin ℓ, G₀ (ch.symm k) := rfl
      _ = ∑ x : ↥(O \ T.darts), F (Γ.rev x.1) := Equiv.sum_comp ch.symm G₀
      _ = ∑ e ∈ Finset.univ.filter (· ∈ O \ T.darts), F (Γ.rev e) :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ O \ T.darts))
            (p := (· ∈ O \ T.darts)) (fun _ ↦ by simp) (fun e ↦ F (Γ.rev e))).symm
      _ = ∑ e : Γ.E, if e ∈ O \ T.darts then F (Γ.rev e) else 0 := Finset.sum_filter _ _
      _ = ∑ e : Γ.E, if Γ.rev e ∈ O \ T.darts then F e else 0 := by
          rw [← Equiv.sum_comp revEquiv]
          exact Finset.sum_congr rfl fun e _ ↦ by simp [revEquiv, Γ.rev_rev]
  rw [hch1, hch2]
  exact hsum_all

/-- Main intertwining theorem: the scalar graph Jacobi operator on `legoCover Γ T O hO ch σ` is
unitarily equivalent via `legoL2Equiv` to `blockJacobiOp σ (legoBlockParams ...)`. -/
theorem legoL2Equiv_graphJacobiOp (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ p : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ)
    {V : Type*} (σ : Fin ℓ → Equiv.Perm V)
    (hfin : ∀ x : (legoCover Γ T O hO ch σ).V,
      Finite {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x})
    (hdeg : ∃ D : ℕ, ∀ x : (legoCover Γ T O hO ch σ).V,
      Nat.card {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x} ≤ D)
    (hb : BddAbove (Set.range (fun x ↦ |(J.pullback (legoCoverProj Γ T O hO ch σ)).b x|)))
    (ha : BddAbove (Set.range (J.pullback (legoCoverProj Γ T O hO ch σ)).a))
    (f : ℓ²(V × Γ.V, ℂ)) :
    legoL2Equiv V eV (graphJacobiOp hfin hdeg hb ha f) =
      blockJacobiOp σ (legoBlockParams Γ T hO ch eV J) (legoL2Equiv V eV f) := by
  classical
  ext v i
  let u := eV.symm i
  have hu : eV u = i := eV.apply_symm_apply i
  set P := legoBlockParams Γ T hO ch eV J
  rw [legoL2Equiv_apply, graphJacobiOp_apply, GraphJacobiParams.pullback_b, legoCoverProj_mapV,
    blockJacobiOp_apply]
  have hlhs_adj :
      (∑' d : {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = (v, u)},
        ((J.pullback (legoCoverProj Γ T O hO ch σ)).a
          ((legoCover Γ T O hO ch σ).toGeomEdge d.1) : ℂ) *
          f ((legoCover Γ T O hO ch σ).tgt d.1)) =
      ∑ e : Γ.E, if Γ.src e = u then
        (J.a (Γ.toGeomEdge e) : ℂ) * f (stepTarget σ v (dartStep Γ T hO ch e), Γ.tgt e)
      else 0 := by
    let eqv := legoStarEquiv Γ T O hO ch σ v u
    have htsum : (∑' d : {d : (legoCover Γ T O hO ch σ).E //
          (legoCover Γ T O hO ch σ).src d = (v, u)},
        ((J.pullback (legoCoverProj Γ T O hO ch σ)).a
          ((legoCover Γ T O hO ch σ).toGeomEdge d.1) : ℂ) *
          f ((legoCover Γ T O hO ch σ).tgt d.1)) =
        ∑' e : {e : Γ.E // Γ.src e = u},
          (J.a (Γ.toGeomEdge e.1) : ℂ) *
            f (stepTarget σ v (dartStep Γ T hO ch e.1), Γ.tgt e.1) := by
      have hcongr : (fun d : {d : (legoCover Γ T O hO ch σ).E //
          (legoCover Γ T O hO ch σ).src d = (v, u)} ↦
          ((J.pullback (legoCoverProj Γ T O hO ch σ)).a
            ((legoCover Γ T O hO ch σ).toGeomEdge d.1) : ℂ) *
            f ((legoCover Γ T O hO ch σ).tgt d.1)) =
          (fun e : {e : Γ.E // Γ.src e = u} ↦
            (J.a (Γ.toGeomEdge e.1) : ℂ) *
              f (stepTarget σ v (dartStep Γ T hO ch e.1), Γ.tgt e.1)) ∘ eqv := by
        ext d
        have hfst : d.1.1 = v := by simpa [legoCover_src] using congrArg Prod.fst d.2
        simp only [Function.comp_apply, eqv, legoStarEquiv, GraphJacobiParams.pullback_a,
          geomEdgeMap_toGeomEdge, legoCoverProj_mapE, legoCover_tgt, hfst]
        rfl
      rw [hcongr]
      exact eqv.tsum_eq (fun e : {e : Γ.E // Γ.src e = u} ↦
        (J.a (Γ.toGeomEdge e.1) : ℂ) *
          f (stepTarget σ v (dartStep Γ T hO ch e.1), Γ.tgt e.1))
    rw [htsum, tsum_fintype, ← Finset.sum_filter]
    rw [← Finset.sum_subtype (Finset.univ.filter fun e : Γ.E ↦ Γ.src e = u) (by simp)
      (fun e ↦ (J.a (Γ.toGeomEdge e) : ℂ) *
        f (stepTarget σ v (dartStep Γ T hO ch e), Γ.tgt e)), Finset.sum_filter]
  rw [hlhs_adj]
  simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct, legoL2Equiv_apply]
  have hPb : (∑ j : Fin p, P.b i j * f (v, eV.symm j)) =
      (J.b u : ℂ) * f (v, u) +
        ∑ e : Γ.E, T.darts.indicator (fun e ↦ if Γ.src e = u then
          (J.a (Γ.toGeomEdge e) : ℂ) * f (stepTarget σ v (dartStep Γ T hO ch e), Γ.tgt e)
        else 0) e := by
    have hdiag : ∀ j : Fin p, P.b i j * f (v, eV.symm j) =
        (if i = j then (J.b u : ℂ) * f (v, eV.symm j) else 0) +
          ∑ e : Γ.E, T.darts.indicator (fun e ↦
            if Γ.src e = u ∧ Γ.tgt e = eV.symm j then
              (J.a (Γ.toGeomEdge e) : ℂ) * f (v, eV.symm j) else 0) e := fun j ↦ by
      rw [legoBlockParams_b]
      simp only [u, add_mul, Finset.sum_mul]
      refine congrArg₂ (· + ·) (by by_cases h : i = j <;> simp [h])
        (Finset.sum_congr rfl fun e _ ↦ ?_)
      by_cases heT : e ∈ T.darts
      · simp only [Set.indicator_of_mem heT]
        by_cases h : Γ.src e = eV.symm i ∧ Γ.tgt e = eV.symm j <;> simp [h]
      · simp [Set.indicator_of_notMem heT]
    simp_rw [hdiag, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (by
      rw [Finset.sum_eq_single i]
      · simp [u]
      · intro j _ hj; simp [Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ i) hm) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases heT : e ∈ T.darts
    · simp only [Set.indicator_of_mem heT]
      by_cases hsrc : Γ.src e = u
      · have hstep : stepTarget σ v (dartStep Γ T hO ch e) = v := by
          rw [dartStep_of_mem_tree Γ T hO ch heT, stepTarget_none]
        simp only [hsrc, ↓reduceIte, hstep, true_and]
        rw [Finset.sum_eq_single (eV (Γ.tgt e))]
        · simp
        · intro j _ hj
          have hne : Γ.tgt e ≠ eV.symm j := fun h ↦ hj (by rw [h, eV.apply_symm_apply])
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [hsrc]
    · simp [Set.indicator_of_notMem heT]
  have hPa : (∑ k : Fin ℓ, ∑ j : Fin p, P.a k i j * f (σ k v, eV.symm j)) =
      ∑ k : Fin ℓ, (fun e ↦ if Γ.src e = u then
        (J.a (Γ.toGeomEdge e) : ℂ) * f (stepTarget σ v (dartStep Γ T hO ch e), Γ.tgt e)
      else 0) (ch.symm k).1 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set ek := (ch.symm k).1
    have hstep : stepTarget σ v (dartStep Γ T hO ch ek) = σ k v := by
      rw [dartStep_of_mem_chord Γ T hO ch (ch.symm k).2, stepTarget_some, Bool.cond_true,
        ch.apply_symm_apply]
    by_cases hsrc : Γ.src ek = u
    · simp only [hsrc, ↓reduceIte, hstep]
      rw [Finset.sum_eq_single (eV (Γ.tgt ek))]
      · rw [legoBlockParams_a]; simp [ek, hsrc, hu]
      · intro j _ hj; rw [legoBlockParams_a]; simp [ek, hj.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hsrc, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [legoBlockParams_a]
      have hne : eV (Γ.src ek) ≠ i := fun h ↦ hsrc (by rw [← hu] at h; exact eV.injective h)
      simp [ek, hne]
  have hPaH : (∑ k : Fin ℓ, ∑ j : Fin p, (P.a k)ᴴ i j * f ((σ k)⁻¹ v, eV.symm j)) =
      ∑ k : Fin ℓ, (fun e ↦ if Γ.src e = u then
        (J.a (Γ.toGeomEdge e) : ℂ) * f (stepTarget σ v (dartStep Γ T hO ch e), Γ.tgt e)
      else 0) (Γ.rev (ch.symm k).1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set ek := (ch.symm k).1
    have hrev_mem : Γ.rev (Γ.rev ek) ∈ O \ T.darts := by rw [Γ.rev_rev]; exact (ch.symm k).2
    have hstep : stepTarget σ v (dartStep Γ T hO ch (Γ.rev ek)) = (σ k)⁻¹ v := by
      rw [dartStep_of_rev_mem_chord Γ T hO ch hrev_mem, stepTarget_some, Bool.cond_false]
      have hc : (⟨Γ.rev (Γ.rev ek), hrev_mem⟩ : ↥(O \ T.darts)) = ch.symm k :=
        Subtype.ext (Γ.rev_rev ek)
      rw [hc, ch.apply_symm_apply]
    by_cases htgt : Γ.src (Γ.rev ek) = u
    · simp only [htgt, ↓reduceIte, hstep]
      rw [Finset.sum_eq_single (eV (Γ.tgt (Γ.rev ek)))]
      · rw [Matrix.conjTranspose_apply, legoBlockParams_a]
        have hi : eV (Γ.tgt ek) = i := by rw [← hu]; simpa [Γ.src_rev] using htgt
        have hj : eV (Γ.src ek) = eV (Γ.tgt (Γ.rev ek)) := by rw [Γ.tgt_rev]
        simp [ek, hi, hj, Γ.toGeomEdge_rev]
      · intro j _ hj; rw [Matrix.conjTranspose_apply, legoBlockParams_a]
        simp [ek, show eV (Γ.src ek) ≠ j by simpa [Γ.tgt_rev] using hj.symm]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [htgt, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, legoBlockParams_a]
      have hne : eV (Γ.tgt ek) ≠ i := fun h ↦ htgt (by
        rw [Γ.src_rev, ← hu] at *; exact eV.injective h)
      simp [ek, hne]
  simp_rw [Finset.sum_add_distrib]
  rw [hPb, hPa, hPaH]
  have hsplit := sum_chord_rev_eq Γ T hO ch fun e ↦
    if Γ.src e = u then
      (J.a (Γ.toGeomEdge e) : ℂ) * f (stepTarget σ v (dartStep Γ T hO ch e), Γ.tgt e)
    else 0
  rw [add_assoc ((J.b u : ℂ) * f (v, u)), ← add_assoc (∑ e : Γ.E, T.darts.indicator _ e)]
  congr 1
  exact hsplit.symm

/-- Iterated unitary intertwining
`(legoL2Equiv V eV) (H_graph^k f) = H_block^k (legoL2Equiv V eV f)`. -/
theorem legoL2Equiv_graphJacobiOp_pow (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ p : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ)
    {V : Type*} (σ : Fin ℓ → Equiv.Perm V)
    (hfin : ∀ x : (legoCover Γ T O hO ch σ).V,
      Finite {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x})
    (hdeg : ∃ D : ℕ, ∀ x : (legoCover Γ T O hO ch σ).V,
      Nat.card {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x} ≤ D)
    (hb : BddAbove (Set.range (fun x ↦ |(J.pullback (legoCoverProj Γ T O hO ch σ)).b x|)))
    (ha : BddAbove (Set.range (J.pullback (legoCoverProj Γ T O hO ch σ)).a))
    (k : ℕ) (f : ℓ²(V × Γ.V, ℂ)) :
    legoL2Equiv V eV (((graphJacobiOp hfin hdeg hb ha) ^ k) f) =
      ((blockJacobiOp σ (legoBlockParams Γ T hO ch eV J)) ^ k) (legoL2Equiv V eV f) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp,
      Function.comp_apply, legoL2Equiv_graphJacobiOp, ih]

/-- Spectral measure identification: the vertex spectral measure at `(v, u)` in
`legoCover Γ T O hO ch σ` equals `spectralMeasureAt σ (legoBlockParams ...) v (eV u)`. -/
theorem graphSpectralMeasureAt_legoCover (Γ : SerreGraph) [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ p : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ)
    {V : Type*} [DecidableEq V] (σ : Fin ℓ → Equiv.Perm V)
    (hfin : ∀ x : (legoCover Γ T O hO ch σ).V,
      Finite {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x})
    (hdeg : ∃ D : ℕ, ∀ x : (legoCover Γ T O hO ch σ).V,
      Nat.card {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x} ≤ D)
    (hb : BddAbove (Set.range (fun x ↦ |(J.pullback (legoCoverProj Γ T O hO ch σ)).b x|)))
    (ha : BddAbove (Set.range (J.pullback (legoCoverProj Γ T O hO ch σ)).a))
    (v : V) (u : Γ.V) :
    graphSpectralMeasureAt hfin hdeg hb ha (v, u) =
      spectralMeasureAt σ (legoBlockParams Γ T hO ch eV J) v (eV u) := by
  set P := legoBlockParams Γ T hO ch eV J
  set R := max ‖graphJacobiOp hfin hdeg hb ha‖ (blockJacobiNormBound P)
  have hμK : (graphSpectralMeasureAt hfin hdeg hb ha (v, u) : Measure ℝ)
      (Set.Icc (-R) R)ᶜ = 0 :=
    graphSpectralMeasureAt_compl_Icc_eq_zero hfin hdeg hb ha (v, u) (le_max_left _ _)
  have hνK : (spectralMeasureAt σ P v (eV u) : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
    have hsub : (Set.Icc (-R) R)ᶜ ⊆
        (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ := fun x hx hle ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
      exact hx ⟨(neg_le_neg (le_max_right _ _)).trans hle.1, hle.2.trans (le_max_right _ _)⟩
    exact measure_mono_null hsub (spectralMeasureAt_compl_Icc_eq_zero σ P v (eV u))
  refine probabilityMeasure_eq_of_forall_integral_pow_eq isCompact_Icc hμK hνK fun k ↦ ?_
  rw [integral_pow_graphSpectralMeasureAt, integral_pow_spectralMeasureAt]
  congr 1
  let eqv := legoL2Equiv V eV
  have hinner : ⟪lp.single 2 (v, u) (1 : ℂ),
      ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 (v, u) (1 : ℂ))⟫_ℂ =
      ⟪eqv (lp.single 2 (v, u) (1 : ℂ)),
        eqv (((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 (v, u) (1 : ℂ)))⟫_ℂ :=
    (eqv.inner_map_map _ _).symm
  rw [hinner, legoL2Equiv_single, legoL2Equiv_graphJacobiOp_pow, legoL2Equiv_single]

/-- On the universal cover `legoCover Γ T O hO ch (cayleyPerm ℓ)`, the vertex spectral measure at
`r` depends only on `legoCoverProj.mapV r`. -/
theorem graphSpectralMeasureAt_universalCover_eq_of_proj_eq (Γ : SerreGraph) [Finite Γ.V]
    [Finite Γ.E] [DecidableEq Γ.V] (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (J : GraphJacobiParams Γ)
    (hfin : ∀ x : (legoCover Γ T O hO ch (cayleyPerm ℓ)).V,
      Finite {d : (legoCover Γ T O hO ch (cayleyPerm ℓ)).E //
        (legoCover Γ T O hO ch (cayleyPerm ℓ)).src d = x})
    (hdeg : ∃ D : ℕ, ∀ x : (legoCover Γ T O hO ch (cayleyPerm ℓ)).V,
      Nat.card {d : (legoCover Γ T O hO ch (cayleyPerm ℓ)).E //
        (legoCover Γ T O hO ch (cayleyPerm ℓ)).src d = x} ≤ D)
    (hb : BddAbove (Set.range (fun x ↦
      |(J.pullback (legoCoverProj Γ T O hO ch (cayleyPerm ℓ))).b x|)))
    (ha : BddAbove (Set.range (J.pullback (legoCoverProj Γ T O hO ch (cayleyPerm ℓ))).a))
    {r₁ r₂ : (legoCover Γ T O hO ch (cayleyPerm ℓ)).V}
    (hproj : (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).mapV r₁ =
      (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).mapV r₂) :
    graphSpectralMeasureAt hfin hdeg hb ha r₁ = graphSpectralMeasureAt hfin hdeg hb ha r₂ := by
  have _ := Fintype.ofFinite Γ.V
  have _ := Fintype.ofFinite Γ.E
  rcases r₁ with ⟨g₁, u₁⟩
  rcases r₂ with ⟨g₂, u₂⟩
  rw [legoCoverProj_mapV, legoCoverProj_mapV] at hproj
  change u₁ = u₂ at hproj
  subst hproj
  let eV := Fintype.equivFin Γ.V
  rw [graphSpectralMeasureAt_legoCover Γ T O hO ch eV J (cayleyPerm ℓ) hfin hdeg hb ha g₁ u₁,
    graphSpectralMeasureAt_legoCover Γ T O hO ch eV J (cayleyPerm ℓ) hfin hdeg hb ha g₂ u₁,
    spectralMeasureAt_cayleyPerm_eq]

/-- Any Serre graph admitting a spanning tree has a nonempty vertex set. -/
lemma nonempty_of_spanningTree (Γ : SerreGraph) (T : Γ.SpanningTree) : Nonempty Γ.V :=
  (Γ.connected_iff.mp (Γ.nonempty_spanningTree_iff.mp ⟨T⟩)).1

/-- Any vertex of `legoCover Γ T O hO ch σ` has finite outgoing dart star when `Γ.E` is finite. -/
lemma legoCover_hfin (Γ : SerreGraph) [Finite Γ.E] (T : Γ.SpanningTree) (O : Set Γ.E)
    (hO : Γ.IsOrientation O) {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ)
    {V : Type*} (σ : Fin ℓ → Equiv.Perm V) :
    ∀ x : (legoCover Γ T O hO ch σ).V,
      Finite {d : (legoCover Γ T O hO ch σ).E // (legoCover Γ T O hO ch σ).src d = x} :=
  (isCovering_legoCoverProj Γ T O hO ch σ).finite_star fun _ ↦ inferInstance

/-- Tree density of states `dk` for the periodic Jacobi operator on the universal cover
`legoCover Γ T O hO ch (cayleyPerm ℓ)` of `(Γ, J)`. -/
noncomputable def graphDOSMeasure (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ : ℕ}
    (ch : ↥(O \ T.darts) ≃ Fin ℓ) (J : GraphJacobiParams Γ) : ProbabilityMeasure ℝ :=
  let Ξ := legoCoverProj Γ T O hO ch (cayleyPerm ℓ)
  let hfin := legoCover_hfin Γ T O hO ch (cayleyPerm ℓ)
  let hdeg := (isCovering_legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).bdd_star
  let hb := J.pullback_bddAbove_b Ξ
  let ha := J.pullback_bddAbove_a Ξ
  ⟨((Fintype.card Γ.V : ℕ) : ℝ≥0∞)⁻¹ •
      ∑ j : Γ.V,
        (graphSpectralMeasureAt hfin hdeg hb ha ((1 : FreeGroup (Fin ℓ)), j) : Measure ℝ),
    ⟨by
      have _ := nonempty_of_spanningTree Γ T
      have hne : (Fintype.card Γ.V : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [smul_apply, sum_apply, measure_univ, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)⟩⟩

/-- The density of states `graphDOSMeasure` equals the normalized average over any choice of
vertex lifts `r j` above each `j ∈ Γ.V`. -/
theorem graphDOSMeasure_eq_average (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ : ℕ}
    (ch : ↥(O \ T.darts) ≃ Fin ℓ) (J : GraphJacobiParams Γ)
    (r : Γ.V → (legoCover Γ T O hO ch (cayleyPerm ℓ)).V)
    (hr : ∀ j : Γ.V, (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).mapV (r j) = j) :
    (graphDOSMeasure Γ T O hO ch J : Measure ℝ) =
      ((Fintype.card Γ.V : ℕ) : ℝ≥0∞)⁻¹ •
        ∑ j : Γ.V, (graphSpectralMeasureAt
          (legoCover_hfin Γ T O hO ch (cayleyPerm ℓ))
          (isCovering_legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).bdd_star
          (J.pullback_bddAbove_b (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)))
          (J.pullback_bddAbove_a (legoCoverProj Γ T O hO ch (cayleyPerm ℓ))) (r j) :
          Measure ℝ) := by
  dsimp only [graphDOSMeasure, ProbabilityMeasure.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hproj : (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).mapV ((1 : FreeGroup (Fin ℓ)), j) =
      (legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).mapV (r j) := by
    rw [legoCoverProj_mapV, hr j]
  rw [graphSpectralMeasureAt_universalCover_eq_of_proj_eq Γ T O hO ch J _ _ _ _ hproj]

/-- Identification of the graph DOS on the universal cover of `Γ` with the block Jacobi tree DOS
`dosMeasure ℓ p (legoBlockParams ...)`. -/
theorem graphDOSMeasure_eq_dosMeasure (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O) {ℓ p : ℕ} [NeZero p]
    (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ) :
    graphDOSMeasure Γ T O hO ch J = dosMeasure ℓ p (legoBlockParams Γ T hO ch eV J) := by
  set P := legoBlockParams Γ T hO ch eV J
  set Ξ := legoCoverProj Γ T O hO ch (cayleyPerm ℓ)
  set hfin := legoCover_hfin Γ T O hO ch (cayleyPerm ℓ)
  set hdeg := (isCovering_legoCoverProj Γ T O hO ch (cayleyPerm ℓ)).bdd_star
  set hb := J.pullback_bddAbove_b Ξ
  set ha := J.pullback_bddAbove_a Ξ
  set R := max ‖graphJacobiOp hfin hdeg hb ha‖ (blockJacobiNormBound P)
  have hμK : (graphDOSMeasure Γ T O hO ch J : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
    dsimp only [graphDOSMeasure, ProbabilityMeasure.coe_mk]
    rw [smul_apply, sum_apply, smul_eq_mul, Finset.sum_eq_zero (fun j _ ↦
      graphSpectralMeasureAt_compl_Icc_eq_zero hfin hdeg hb ha _ (le_max_left _ _)), mul_zero]
  have hνK : (dosMeasure ℓ p P : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
    have hsub : (Set.Icc (-R) R)ᶜ ⊆
        (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ := fun x hx hle ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
      exact hx ⟨(neg_le_neg (le_max_right _ _)).trans hle.1, hle.2.trans (le_max_right _ _)⟩
    exact measure_mono_null hsub (dosMeasure_compl_Icc_eq_zero P)
  refine probabilityMeasure_eq_of_forall_integral_pow_eq isCompact_Icc hμK hνK fun k ↦ ?_
  have hint_at : ∀ j : Γ.V,
      Integrable (fun x : ℝ ↦ x ^ k)
        (graphSpectralMeasureAt hfin hdeg hb ha ((1 : FreeGroup (Fin ℓ)), j) : Measure ℝ) :=
    fun j ↦ TauCeti.integrable_pow_of_ae_abs_le (R := ‖graphJacobiOp hfin hdeg hb ha‖) (by
      rw [ae_iff]
      have hsub : {x : ℝ | ¬ |x| ≤ ‖graphJacobiOp hfin hdeg hb ha‖} =
          (Set.Icc (-‖graphJacobiOp hfin hdeg hb ha‖) ‖graphJacobiOp hfin hdeg hb ha‖)ᶜ := by
        ext x; simp [abs_le]
      rw [hsub]
      exact graphSpectralMeasureAt_compl_Icc_eq_zero hfin hdeg hb ha _ le_rfl) k
  have hcard : Fintype.card Γ.V = p := (Fintype.card_congr eV).trans (Fintype.card_fin p)
  have h_lhs : ∫ x : ℝ, x ^ k ∂(graphDOSMeasure Γ T O hO ch J : Measure ℝ) =
      (p : ℝ)⁻¹ * Complex.re (∑ j : Γ.V,
        ⟪lp.single 2 ((1 : FreeGroup (Fin ℓ)), j) (1 : ℂ),
          ((graphJacobiOp hfin hdeg hb ha) ^ k)
            (lp.single 2 ((1 : FreeGroup (Fin ℓ)), j) (1 : ℂ))⟫_ℂ) := by
    dsimp only [graphDOSMeasure, ProbabilityMeasure.coe_mk]
    have _ := nonempty_of_spanningTree Γ T
    have hp : ((Fintype.card Γ.V : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      rw [ENNReal.inv_ne_top]; exact_mod_cast Fintype.card_ne_zero
    rw [integral_smul_measure, integral_finsetSum_measure fun j _ ↦ hint_at j]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      integral_pow_graphSpectralMeasureAt, hcard]
    congr 1
    generalize (Finset.univ : Finset Γ.V) = s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hjs ih => rw [Finset.sum_cons, Finset.sum_cons, Complex.add_re, ih]
  rw [h_lhs, integral_pow_dosMeasure_eq_inner]
  congr 2
  rw [← Equiv.sum_comp eV.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let eqv := legoL2Equiv (FreeGroup (Fin ℓ)) eV
  have hinner : ⟪lp.single 2 ((1 : FreeGroup (Fin ℓ)), eV.symm r) (1 : ℂ),
      ((graphJacobiOp hfin hdeg hb ha) ^ k)
        (lp.single 2 ((1 : FreeGroup (Fin ℓ)), eV.symm r) (1 : ℂ))⟫_ℂ =
      ⟪eqv (lp.single 2 ((1 : FreeGroup (Fin ℓ)), eV.symm r) (1 : ℂ)),
        eqv (((graphJacobiOp hfin hdeg hb ha) ^ k)
          (lp.single 2 ((1 : FreeGroup (Fin ℓ)), eV.symm r) (1 : ℂ)))⟫_ℂ :=
    (eqv.inner_map_map _ _).symm
  rw [hinner, legoL2Equiv_single, legoL2Equiv_graphJacobiOp_pow, legoL2Equiv_single,
    eV.apply_symm_apply]

/-- Matrix identification on finite covers: `graphJacobiMatrix` on `legoCover ... σ` is the
permutation reindexing of `blockJacobiMatrix σ (legoBlockParams ...)`. -/
theorem graphJacobiMatrix_legoCover_eq_reindex (Γ : SerreGraph) [Finite Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ p : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p) (J : GraphJacobiParams Γ)
    {V : Type*} [Fintype V] [DecidableEq V] (σ : Fin ℓ → Equiv.Perm V) :
    graphJacobiMatrix (legoCover Γ T O hO ch σ) (J.pullback (legoCoverProj Γ T O hO ch σ)) =
      Matrix.reindex (Equiv.prodCongrRight fun _ ↦ eV).symm
        (Equiv.prodCongrRight fun _ ↦ eV).symm
        (blockJacobiMatrix σ (legoBlockParams Γ T hO ch eV J)) := by
  have _ := Fintype.ofFinite Γ.V
  ext ⟨v, u⟩ ⟨v', w⟩
  rw [Matrix.reindex_apply]
  change graphJacobiMatrix (legoCover Γ T O hO ch σ)
      (J.pullback (legoCoverProj Γ T O hO ch σ)) (v, u) (v', w) =
    blockJacobiMatrix σ (legoBlockParams Γ T hO ch eV J) (v, eV u) (v', eV w)
  let Γ' := legoCover Γ T O hO ch σ
  let Ξ := legoCoverProj Γ T O hO ch σ
  let J' := J.pullback Ξ
  have hfin := legoCover_hfin Γ T O hO ch σ
  have hdeg := (isCovering_legoCoverProj Γ T O hO ch σ).bdd_star
  have hb := J.pullback_bddAbove_b Ξ
  have ha := J.pullback_bddAbove_a Ξ
  have hlhs : graphJacobiMatrix Γ' J' (v, u) (v', w) =
      ⟪lp.single 2 (v, u) (1 : ℂ),
        graphJacobiOp hfin hdeg hb ha (lp.single 2 (v', w) (1 : ℂ))⟫_ℂ := by
    let e := graphL2EquivEuclideanSpace Γ'.V
    let vu : Γ'.V := (v, u)
    let vw : Γ'.V := (v', w)
    change graphJacobiMatrix Γ' J' vu vw =
      ⟪lp.single 2 vu (1 : ℂ), graphJacobiOp hfin hdeg hb ha (lp.single 2 vw (1 : ℂ))⟫_ℂ
    rw [← e.inner_map_map, graphL2EquivEuclideanSpace_single,
      graphL2EquivEuclideanSpace_graphJacobiOp, graphL2EquivEuclideanSpace_single,
      PiLp.inner_apply, Finset.sum_eq_single vu]
    · rw [Matrix.ofLp_toEuclideanCLM]
      simp [EuclideanSpace.single, Matrix.mulVec_single]
      rfl
    · intro x _ hx; simp [EuclideanSpace.single, hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hrhs : blockJacobiMatrix σ (legoBlockParams Γ T hO ch eV J) (v, eV u) (v', eV w) =
      ⟪lp.single 2 v (EuclideanSpace.single (eV u) (1 : ℂ)),
        blockJacobiOp σ (legoBlockParams Γ T hO ch eV J)
          (lp.single 2 v' (EuclideanSpace.single (eV w) (1 : ℂ)))⟫_ℂ := by
    let e := vecL2EquivEuclideanSpace V p
    rw [← e.inner_map_map, vecL2EquivEuclideanSpace_single,
      vecL2EquivEuclideanSpace_blockJacobiOp, vecL2EquivEuclideanSpace_single,
      PiLp.inner_apply, Finset.sum_eq_single (v, eV u)]
    · rw [Matrix.ofLp_toEuclideanCLM]; simp [EuclideanSpace.single, Matrix.mulVec_single]
    · intro x _ hx; simp [EuclideanSpace.single, hx]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hlhs, hrhs]
  let eqv := legoL2Equiv V eV
  rw [← eqv.inner_map_map, legoL2Equiv_single, legoL2Equiv_graphJacobiOp, legoL2Equiv_single]

/-- Finite-cover eigenvalue counting measure identification: for any finite nonempty `V`, the
normalized eigenvalue counting measure of `graphJacobiMatrix` on `legoCover Γ T O hO ch σ` equals
`eigenvalueCountingMeasure σ (legoBlockParams ...)`. -/
theorem graphEigenvalueCountingMeasure_legoCover (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [DecidableEq Γ.V] (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ p : ℕ} [NeZero p] (ch : ↥(O \ T.darts) ≃ Fin ℓ) (eV : Γ.V ≃ Fin p)
    (J : GraphJacobiParams Γ) {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (σ : Fin ℓ → Equiv.Perm V) :
    have _ := nonempty_of_spanningTree Γ T
    graphEigenvalueCountingMeasure (legoCover Γ T O hO ch σ)
      (J.pullback (legoCoverProj Γ T O hO ch σ)) =
      eigenvalueCountingMeasure σ (legoBlockParams Γ T hO ch eV J) := by
  have _ := nonempty_of_spanningTree Γ T
  set Γ' := legoCover Γ T O hO ch σ
  set Ξ := legoCoverProj Γ T O hO ch σ
  set J' := J.pullback Ξ
  set P := legoBlockParams Γ T hO ch eV J
  set R := max ‖graphJacobiMatrix Γ' J'‖ (blockJacobiNormBound P)
  have hμK : (graphEigenvalueCountingMeasure Γ' J' : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
    have hsub : (Set.Icc (-R) R)ᶜ ⊆
        (Set.Icc (-‖graphJacobiMatrix Γ' J'‖) ‖graphJacobiMatrix Γ' J'‖)ᶜ := fun x hx hle ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
      exact hx ⟨(neg_le_neg (le_max_left _ _)).trans hle.1, hle.2.trans (le_max_left _ _)⟩
    exact measure_mono_null hsub (graphEigenvalueCountingMeasure_compl_Icc_eq_zero Γ' J')
  have hνK : (eigenvalueCountingMeasure σ P : Measure ℝ) (Set.Icc (-R) R)ᶜ = 0 := by
    have hsub : (Set.Icc (-R) R)ᶜ ⊆
        (Set.Icc (-blockJacobiNormBound P) (blockJacobiNormBound P))ᶜ := fun x hx hle ↦ by
      simp only [Set.mem_compl_iff, Set.mem_Icc] at hx ⊢
      exact hx ⟨(neg_le_neg (le_max_right _ _)).trans hle.1, hle.2.trans (le_max_right _ _)⟩
    exact measure_mono_null hsub (eigenvalueCountingMeasure_compl_Icc_eq_zero σ P)
  refine probabilityMeasure_eq_of_forall_integral_pow_eq isCompact_Icc hμK hνK fun k ↦ ?_
  have hfin := legoCover_hfin Γ T O hO ch σ
  have hdeg := (isCovering_legoCoverProj Γ T O hO ch σ).bdd_star
  have hb := J.pullback_bddAbove_b Ξ
  have ha := J.pullback_bddAbove_a Ξ
  rw [integral_pow_graphEigenvalueCountingMeasure Γ' J' hfin hdeg hb ha k,
    integral_pow_eigenvalueCountingMeasure]
  have hcard : Fintype.card (V × Γ.V) = Fintype.card V * p := by
    rw [Fintype.card_prod, Fintype.card_congr eV, Fintype.card_fin]
  change ((Fintype.card (V × Γ.V) : ℕ) : ℝ)⁻¹ * Complex.re (∑ x : V × Γ.V,
      ⟪lp.single 2 x (1 : ℂ),
        ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 x (1 : ℂ))⟫_ℂ) = _
  rw [hcard]
  congr 2
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Equiv.sum_comp eV.symm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let eqv := legoL2Equiv V eV
  have hinner : ⟪lp.single 2 (v, eV.symm r) (1 : ℂ),
      ((graphJacobiOp hfin hdeg hb ha) ^ k) (lp.single 2 (v, eV.symm r) (1 : ℂ))⟫_ℂ =
      ⟪eqv (lp.single 2 (v, eV.symm r) (1 : ℂ)),
        eqv (((graphJacobiOp hfin hdeg hb ha) ^ k)
          (lp.single 2 (v, eV.symm r) (1 : ℂ)))⟫_ℂ :=
    (eqv.inner_map_map _ _).symm
  rw [hinner, legoL2Equiv_single, legoL2Equiv_graphJacobiOp_pow, legoL2Equiv_single,
    eV.apply_symm_apply]

/-- General convergence transfer: if a filter of finite covers `(V r, σ r)` of the `ℓ`-petal rose
converges in eigenvalue counting measure to `dosMeasure ℓ p P` for all `BlockJacobiParams ℓ p`,
then the induced finite covers `legoCover ... (σ r)` of `Γ` converge in normalized eigenvalue
counting measure to the DOS of `Γ`. -/
theorem tendsto_graphEigenvalueCountingMeasure_of_tendsto_block (Γ : SerreGraph) [Fintype Γ.V]
    [Fintype Γ.E] [DecidableEq Γ.V] (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (J : GraphJacobiParams Γ)
    {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ r, Fintype (V r)] [∀ r, DecidableEq (V r)]
    [∀ r, Nonempty (V r)] (σ : ∀ r, Fin ℓ → Equiv.Perm (V r))
    (hconv : ∀ (p : ℕ) [NeZero p] (P : BlockJacobiParams ℓ p),
      Tendsto (fun r ↦ eigenvalueCountingMeasure (σ r) P) l (𝓝 (dosMeasure ℓ p P))) :
    have _ := nonempty_of_spanningTree Γ T
    Tendsto (fun r ↦ graphEigenvalueCountingMeasure (legoCover Γ T O hO ch (σ r))
      (J.pullback (legoCoverProj Γ T O hO ch (σ r)))) l (𝓝 (graphDOSMeasure Γ T O hO ch J)) := by
  have _ := nonempty_of_spanningTree Γ T
  have _ : NeZero (Fintype.card Γ.V) := ⟨Fintype.card_ne_zero⟩
  let eV := Fintype.equivFin Γ.V
  let P := legoBlockParams Γ T hO ch eV J
  have h1 := hconv (Fintype.card Γ.V) P
  convert h1 using 2
  · exact graphEigenvalueCountingMeasure_legoCover Γ T O hO ch eV J (σ _)
  · exact graphDOSMeasure_eq_dosMeasure Γ T O hO ch eV J

end LegoBlockRepresentation

end Papers.arxiv_2011_05770
