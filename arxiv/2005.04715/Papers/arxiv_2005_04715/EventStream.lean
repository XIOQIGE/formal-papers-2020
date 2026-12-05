module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioele Zardini, David I. Spivak, Andrea
   Censi, Emilio Frazzoli, "A Compositional Sheaf-Theoretic Framework for Event-Based Systems
   (Extended Version)", arXiv:2005.04715 (v1), https://arxiv.org/abs/2005.04715v1, DOI:
   https://doi.org/10.4204/EPTCS.333.10. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2005_04715.IntervalSheaf

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Event Streams and the Event Sheaf

This module formalizes event streams, the Swiss traffic light example, phase-shifted interval
restriction, functoriality, and the $\mathsf{Int}$-sheaf property of $\mathrm{Ev}$ from Section 3
and the Appendix of G. Zardini, D. I. Spivak, A. Censi, and E. Frazzoli, *A Compositional
Sheaf-Theoretic Framework for Event-Based Systems (Extended Version)* (`arXiv:2005.04715v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.EventStream`, `Papers.arxiv_2005_04715.EventStream.equivFiniteSet`,
  `Papers.arxiv_2005_04715.EventStream.equivFiniteSubset`,
  `Papers.arxiv_2005_04715.EventStream.empty`: length-`ℓ` event streams `(S, a)` with finite
  timestamp set `S ⊆ [0, ℓ]` and event map `a : S → A`, together with 1-to-1 equivalences to
  finite subsets of `[0, ℓ]` and uniqueness of the empty stream.
* `Papers.arxiv_2005_04715.EventStream.singleton`, `Papers.arxiv_2005_04715.EventStream.map`,
  `Papers.arxiv_2005_04715.EventStream.filterMap`: single-event streams, functorial
  postcomposition, and partial postcomposition along `A → Option B`.
* `Papers.arxiv_2005_04715.EventStream.restrictHom`,
  `Papers.arxiv_2005_04715.EventStream.restrict`,
  `Papers.arxiv_2005_04715.EventStream.restrictIcc`: phase-shifted restriction along interval
  inclusions `Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩` and subintervals `[t, t'] ⊆ [0, ℓ]`, plus
  `Papers.arxiv_2005_04715.EventStream.unshiftedTimestamps_not_subset_Icc`.
* `Papers.arxiv_2005_04715.TrafficLightTransition`,
  `Papers.arxiv_2005_04715.swissTrafficLightStream`: the length-60 Swiss traffic light event
  stream example.
* `Papers.arxiv_2005_04715.eventPresheaf`, `Papers.arxiv_2005_04715.EventStream.glue`,
  `Papers.arxiv_2005_04715.instIsIntSheafEventPresheaf`,
  `Papers.arxiv_2005_04715.eventSheaf`, `Papers.arxiv_2005_04715.eventMap`,
  `Papers.arxiv_2005_04715.eventSheafFunctor`: the event sheaf
  $\mathrm{Ev}_A \in \widetilde{\mathsf{Int}}$ and functor
  $\mathrm{Ev} : \mathsf{Set} \to \widetilde{\mathsf{Int}}$.

## Source correspondence

* Section 3, Definition (Event stream), Swiss traffic light Example, and Definition
   (`chapters/30_event.tex` lines 4–35): `EventStream`,
  `EventStream.equivFiniteSet`, `EventStream.equivFiniteSubset`, `EventStream.empty`,
  `EventStream.existsUnique_timestamps_eq_empty`, `TrafficLightTransition`,
  `swissTrafficLightStream`, `EventStream.restrict`, `EventStream.restrictIcc`,
  `EventStream.unshiftedTimestamps`, `EventStream.unshiftedTimestamps_not_subset_Icc`.
* Section 3, Propositions  and , and Appendix
  proofs  and  (`chapters/30_event.tex` lines
  37–46; `chapters/60_appendix.tex` lines 427–489): `eventPresheaf`,
  `eventPresheaf_compatible_iff`, `EventStream.glue`, `instIsIntSheafEventPresheaf`, `eventSheaf`,
  `eventMap`, `eventSheafFunctor`.

## Formalization Notes

* In Definition  (`chapters/30_event.tex` lines 33–35), the
  restriction of $e = (S, a) \in \mathrm{Ev}_A(\ell)$ along $[t, t'] \subseteq [0, \ell]$ is
  written with untranslated timestamps $S_{t, t'} = \{ s \in S \mid t \le s \le t' \}$. When
  $t > 0$ and $s > t' - t$ (witnessed by `EventStream.unshiftedTimestamps_not_subset_Icc` for
  $\ell = 2$, $t = 1$, $t' = 2$, $S = \{2\}$), $S_{t, t'}$ does not lie in
  $\widetilde{t' - t} = [0, t' - t]$. Shifting timestamps by $s \mapsto s - a$ along
  $\mathrm{Ph}_a : \ell' \to \ell$ lands in $[0, \ell']$, satisfies presheaf functoriality, and
  matches the endpoint comparison and gluing formula $T \cup \{ t' + \ell \mid t' \in T' \}$ in
   (`chapters/60_appendix.tex` lines 470–486).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Event Streams, Restriction, and the Swiss Traffic Light Example -/

section EventStreamCarrier

universe u v

/-- A length-`ℓ` event stream of type `A`, consisting of a finite set `timestamps ⊆ [0, ℓ]` of
real timestamps together with an event value `val t ht : A` at each timestamp `t`. -/
structure EventStream (A : Type u) (ℓ : ℝ≥0) : Type u where
  /-- The finite set of event timestamps in `[0, ℓ]`. -/
  timestamps : Finset ℝ
  /-- Every timestamp lies in the closed interval `[0, ℓ]`. -/
  timestamps_mem : ∀ t ∈ timestamps, t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)
  /-- The event map assigning a value in `A` to each timestamp. -/
  val : ∀ t ∈ timestamps, A

namespace EventStream

@[simp]
lemma mk_timestamps {A : Type u} {ℓ : ℝ≥0} (S : Finset ℝ)
    (hm : ∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (v : ∀ t ∈ S, A) :
    (EventStream.mk S hm v).timestamps = S := rfl

@[simp]
lemma mk_val {A : Type u} {ℓ : ℝ≥0} (S : Finset ℝ)
    (hm : ∀ t ∈ S, t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (v : ∀ t ∈ S, A) (t : ℝ) (ht : t ∈ S) :
    (EventStream.mk S hm v).val t ht = v t ht := rfl

/-- Two length-`ℓ` event streams are equal iff they have the same timestamps and assign the same
value at every timestamp. -/
@[ext]
lemma ext {A : Type u} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ} (hS : e₁.timestamps = e₂.timestamps)
    (hval : ∀ (t : ℝ) (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps),
      e₁.val t h₁ = e₂.val t h₂) : e₁ = e₂ := by
  cases e₁; cases e₂; dsimp at hS hval; subst hS; congr; funext t ht; exact hval t ht ht

lemma ext' {A : Type u} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ} (hS : e₁.timestamps = e₂.timestamps)
    (hval : ∀ (t : ℝ) (ht : t ∈ e₁.timestamps), e₁.val t ht = e₂.val t (hS ▸ ht)) : e₁ = e₂ :=
  ext hS (fun t h₁ _ ↦ hval t h₁)

/-- Congruence of `EventStream.val` with respect to timestamp equality. -/
lemma val_congr {A : Type u} {ℓ : ℝ≥0} (e : EventStream A ℓ) {t₁ t₂ : ℝ}
    {h₁ : t₁ ∈ e.timestamps} {h₂ : t₂ ∈ e.timestamps} (ht : t₁ = t₂) :
    e.val t₁ h₁ = e.val t₂ h₂ := by
  subst ht; rfl

lemma zero_le_of_mem {A : Type u} {ℓ : ℝ≥0} {e : EventStream A ℓ} {t : ℝ}
    (ht : t ∈ e.timestamps) : 0 ≤ t := (e.timestamps_mem t ht).1

lemma le_length_of_mem {A : Type u} {ℓ : ℝ≥0} {e : EventStream A ℓ} {t : ℝ}
    (ht : t ∈ e.timestamps) : t ≤ (ℓ : ℝ) := (e.timestamps_mem t ht).2

private lemma sigma_set_fun_ext {α : Type*} {P : Set α → Prop} {β : Type u}
    {p q : Σ S : { S : Set α // P S }, (S.1 → β)} (hS : p.1.1 = q.1.1)
    (hval : ∀ (x : α) (hx₁ : x ∈ p.1.1) (hx₂ : x ∈ q.1.1), p.2 ⟨x, hx₁⟩ = q.2 ⟨x, hx₂⟩) :
    p = q := by
  rcases p with ⟨⟨S₁, hP₁⟩, f₁⟩; rcases q with ⟨⟨S₂, hP₂⟩, f₂⟩
  dsimp at hS hval; subst hS; cases Subsingleton.elim hP₁ hP₂
  congr; funext ⟨x, hx⟩; exact hval x hx hx

private lemma mem_image_val_iff {ℓ : ℝ≥0} {S : Set (Set.Icc (0 : ℝ) (ℓ : ℝ))} (hfin : S.Finite)
    (t : ℝ) : t ∈ (hfin.image Subtype.val).toFinset ↔
      ∃ ht : t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ), (⟨t, ht⟩ : Set.Icc (0 : ℝ) (ℓ : ℝ)) ∈ S := by
  rw [Set.Finite.mem_toFinset, Set.mem_image]
  exact ⟨fun ⟨⟨_, hsIcc⟩, hsS, hst⟩ ↦ hst ▸ ⟨hsIcc, hsS⟩, fun ⟨ht, htS⟩ ↦ ⟨⟨t, ht⟩, htS, rfl⟩⟩

/-- Canonical 1-to-1 equivalence between `EventStream A ℓ` and pairs `(S, a)` where
`S ⊆ [0, ℓ]` is a finite subset of `Set.Icc (0 : ℝ) ℓ` and `a : S → A`. -/
noncomputable def equivFiniteSet (A : Type u) (ℓ : ℝ≥0) :
    EventStream A ℓ ≃ Σ S : { S : Set (Set.Icc (0 : ℝ) (ℓ : ℝ)) // S.Finite }, (S.1 → A) where
  toFun e :=
    ⟨⟨{ x : Set.Icc (0 : ℝ) (ℓ : ℝ) | (x : ℝ) ∈ e.timestamps },
        e.timestamps.finite_toSet.preimage Subtype.val_injective.injOn⟩,
      fun x ↦ e.val x.1.1 x.2⟩
  invFun p :=
    { timestamps := (p.1.2.image Subtype.val).toFinset
      timestamps_mem := fun t ht ↦ ((mem_image_val_iff p.1.2 t).mp ht).1
      val := fun t ht ↦
        let hm := (mem_image_val_iff p.1.2 t).mp ht
        p.2 ⟨⟨t, hm.1⟩, hm.2⟩ }
  left_inv e := by
    ext t h₁ h₂
    · dsimp
      rw [Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨fun ⟨_, ht, hst⟩ ↦ hst ▸ ht, fun ht ↦ ⟨⟨t, e.timestamps_mem t ht⟩, ht, rfl⟩⟩
    · rfl
  right_inv p := sigma_set_fun_ext
    (by
      ext x
      change (x : ℝ) ∈ (p.1.2.image Subtype.val).toFinset ↔ x ∈ p.1.1
      rw [Set.Finite.mem_toFinset, Set.mem_image]
      exact ⟨fun ⟨_, hx, hst⟩ ↦ Subtype.ext hst ▸ hx, fun hx ↦ ⟨x, hx, rfl⟩⟩)
    (fun _ _ _ ↦ rfl)

/-- Canonical 1-to-1 equivalence between `EventStream A ℓ` and pairs `(S, a)` where
`S ⊆ ℝ` satisfies `S ⊆ [0, ℓ]` and `S.Finite`, with `a : S → A`. -/
noncomputable def equivFiniteSubset (A : Type u) (ℓ : ℝ≥0) :
    EventStream A ℓ ≃
      Σ S : { S : Set ℝ // S ⊆ Set.Icc (0 : ℝ) (ℓ : ℝ) ∧ S.Finite }, (S.1 → A) where
  toFun e :=
    ⟨⟨(e.timestamps : Set ℝ), fun t ht ↦ e.timestamps_mem t ht, e.timestamps.finite_toSet⟩,
      fun x ↦ e.val x.1 x.2⟩
  invFun p :=
    { timestamps := p.1.2.2.toFinset
      timestamps_mem := fun t ht ↦ p.1.2.1 (p.1.2.2.mem_toFinset.mp ht)
      val := fun t ht ↦ p.2 ⟨t, p.1.2.2.mem_toFinset.mp ht⟩ }
  left_inv e := by ext t h₁ h₂ <;> simp
  right_inv p := sigma_set_fun_ext (by ext t; simp) (fun _ _ _ ↦ rfl)

/-- The empty event stream `(∅, !)` of length `ℓ`. -/
def empty (A : Type u) (ℓ : ℝ≥0) : EventStream A ℓ where
  timestamps := ∅
  timestamps_mem _ ht := (Finset.notMem_empty _ ht).elim
  val _ ht := (Finset.notMem_empty _ ht).elim

lemma empty_def (A : Type u) (ℓ : ℝ≥0) :
    empty A ℓ =
      { timestamps := ∅
        timestamps_mem := fun _ ht ↦ (Finset.notMem_empty _ ht).elim
        val := fun _ ht ↦ (Finset.notMem_empty _ ht).elim } := by rfl

@[simp]
lemma empty_timestamps (A : Type u) (ℓ : ℝ≥0) : (empty A ℓ).timestamps = ∅ := by rfl

@[simp]
lemma eq_empty_iff {A : Type u} {ℓ : ℝ≥0} {e : EventStream A ℓ} :
    e = empty A ℓ ↔ e.timestamps = ∅ := by
  refine ⟨fun h ↦ h ▸ empty_timestamps A ℓ, fun h ↦ ?_⟩
  ext t h₁ _
  · simp [h]
  · exact (Finset.notMem_empty _ (h ▸ h₁)).elim

/-- There is a unique length-`ℓ` event stream whose timestamp set is empty. -/
theorem existsUnique_timestamps_eq_empty (A : Type u) (ℓ : ℝ≥0) :
    ∃! e : EventStream A ℓ, e.timestamps = ∅ :=
  ⟨empty A ℓ, empty_timestamps A ℓ, fun _ h ↦ eq_empty_iff.mpr h⟩

@[simp]
lemma timestamps_eq_empty_of_isEmpty {A : Type u} [IsEmpty A] {ℓ : ℝ≥0}
    (e : EventStream A ℓ) : e.timestamps = ∅ := by
  ext t
  simp only [Finset.notMem_empty, iff_false]
  exact fun ht ↦ isEmptyElim (e.val t ht)

/-- When `A` is empty, `EventStream A ℓ` has a unique inhabitant `empty A ℓ`. -/
instance instUniqueOfIsEmpty (A : Type u) [IsEmpty A] (ℓ : ℝ≥0) :
    Unique (EventStream A ℓ) where
  default := empty A ℓ
  uniq e := eq_empty_iff.mpr (timestamps_eq_empty_of_isEmpty e)

/-- A single-event stream `({t}, t ↦ a)` of length `ℓ` for `t ∈ [0, ℓ]`. -/
noncomputable def singleton {A : Type u} {ℓ : ℝ≥0} (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (a : A) : EventStream A ℓ where
  timestamps := {t}
  timestamps_mem _ hs := (Finset.mem_singleton.mp hs) ▸ ht
  val _ _ := a

lemma singleton_def {A : Type u} {ℓ : ℝ≥0} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (a : A) :
    singleton t ht a =
      { timestamps := {t}
        timestamps_mem := fun _ hs ↦ (Finset.mem_singleton.mp hs) ▸ ht
        val := fun _ _ ↦ a } := by rfl

@[simp]
lemma singleton_timestamps {A : Type u} {ℓ : ℝ≥0} (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (a : A) : (singleton t ht a).timestamps = {t} := by rfl

@[grind =]
lemma mem_singleton_timestamps {A : Type u} {ℓ : ℝ≥0} (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (a : A) (s : ℝ) :
    s ∈ (singleton t ht a).timestamps ↔ s = t := by simp [singleton]

@[simp]
lemma singleton_val {A : Type u} {ℓ : ℝ≥0} (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (ℓ : ℝ)) (a : A)
    (s : ℝ) (hs : s ∈ (singleton t ht a).timestamps) : (singleton t ht a).val s hs = a := by rfl

/-- Postcomposition `(S, a) ↦ (S, f ∘ a)` of an event stream along a function `f : A → B`. -/
def map {A : Type u} {B : Type v} (f : A → B) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    EventStream B ℓ where
  timestamps := e.timestamps
  timestamps_mem := e.timestamps_mem
  val t ht := f (e.val t ht)

lemma map_def {A : Type u} {B : Type v} (f : A → B) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    e.map f = ⟨e.timestamps, e.timestamps_mem, fun t ht ↦ f (e.val t ht)⟩ := by rfl

@[simp]
lemma map_timestamps {A : Type u} {B : Type v} (f : A → B) {ℓ : ℝ≥0}
    (e : EventStream A ℓ) : (e.map f).timestamps = e.timestamps := by rfl

@[simp]
lemma map_val {A : Type u} {B : Type v} (f : A → B) {ℓ : ℝ≥0} (e : EventStream A ℓ)
    (t : ℝ) (ht : t ∈ (e.map f).timestamps) :
    (e.map f).val t ht = f (e.val t (by simpa [map] using ht)) := by rfl

@[simp]
lemma map_id {A : Type u} {ℓ : ℝ≥0} (e : EventStream A ℓ) : e.map _root_.id = e := by
  ext t h₁ h₂ <;> simp

lemma map_comp {A : Type u} {B : Type v} {C : Type*} (f : A → B) (g : B → C)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) : (e.map f).map g = e.map (g ∘ f) := by
  ext t h₁ h₂ <;> simp [map]

@[simp]
lemma map_empty {A : Type u} {B : Type v} (f : A → B) (ℓ : ℝ≥0) :
    (empty A ℓ).map f = empty B ℓ := by rw [eq_empty_iff]; simp

private noncomputable def filterMapTimestamps {A : Type u} {B : Type v} (f : A → Option B)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) : Finset ℝ :=
  (e.timestamps.attach.filter (fun x ↦ (f (e.val x.1 x.2)).isSome)).map
    ⟨Subtype.val, Subtype.val_injective⟩

private lemma mem_filterMapTimestamps_iff {A : Type u} {B : Type v} (f : A → Option B)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) (t : ℝ) :
    t ∈ filterMapTimestamps f e ↔ ∃ ht : t ∈ e.timestamps, (f (e.val t ht)).isSome := by
  simp only [filterMapTimestamps, Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
    true_and, Function.Embedding.coeFn_mk, Subtype.exists]
  exact ⟨fun ⟨_, hs, hsome, hts⟩ ↦ hts ▸ ⟨hs, hsome⟩, fun ⟨ht, hsome⟩ ↦ ⟨t, ht, hsome, rfl⟩⟩

private lemma filterMap_mem_base {A : Type u} {B : Type v} {f : A → Option B}
    {ℓ : ℝ≥0} {e : EventStream A ℓ} {t : ℝ} (ht : t ∈ filterMapTimestamps f e) :
    t ∈ e.timestamps := ((mem_filterMapTimestamps_iff f e t).mp ht).1

private lemma filterMap_isSome {A : Type u} {B : Type v} {f : A → Option B}
    {ℓ : ℝ≥0} {e : EventStream A ℓ} {t : ℝ} (ht : t ∈ filterMapTimestamps f e) :
    (f (e.val t (filterMap_mem_base ht))).isSome :=
  ((mem_filterMapTimestamps_iff f e t).mp ht).2

/-- Partial postcomposition of an event stream along `f : A → Option B`, retaining timestamps `t`
where `f (e.val t ht) = some b` with value `b`. -/
noncomputable def filterMap {A : Type u} {B : Type v} (f : A → Option B)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) : EventStream B ℓ where
  timestamps := filterMapTimestamps f e
  timestamps_mem t ht := e.timestamps_mem t (filterMap_mem_base ht)
  val t ht := (f (e.val t (filterMap_mem_base ht))).get (filterMap_isSome ht)

@[simp, grind =]
lemma mem_filterMap_timestamps {A : Type u} {B : Type v} (f : A → Option B)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) (t : ℝ) :
    t ∈ (e.filterMap f).timestamps ↔ ∃ ht : t ∈ e.timestamps, (f (e.val t ht)).isSome :=
  mem_filterMapTimestamps_iff f e t

lemma filterMap_val_of_eq_some {A : Type u} {B : Type v} (f : A → Option B)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) {t : ℝ} (ht' : t ∈ (e.filterMap f).timestamps)
    (ht : t ∈ e.timestamps) {b : B} (hb : f (e.val t ht) = some b) :
    (e.filterMap f).val t ht' = b :=
  Option.get_of_eq_some _ hb

lemma some_filterMap_val {A : Type u} {B : Type v} (f : A → Option B)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) {t : ℝ} (ht' : t ∈ (e.filterMap f).timestamps) :
    ∃ ht : t ∈ e.timestamps, f (e.val t ht) = some ((e.filterMap f).val t ht') :=
  ⟨filterMap_mem_base ht', (Option.some_get (filterMap_isSome ht')).symm⟩

lemma filterMap_congr {A : Type u} {B : Type v} {f g : A → Option B}
    {ℓ : ℝ≥0} (e : EventStream A ℓ) (hfg : ∀ a, f a = g a) :
    e.filterMap f = e.filterMap g := by
  ext t h₁ h₂
  · simp [hfg]
  · obtain ⟨ht, hb⟩ := some_filterMap_val f e h₁
    exact (filterMap_val_of_eq_some g e h₂ ht (hfg _ ▸ hb)).symm

@[simp]
lemma filterMap_some {A : Type u} {ℓ : ℝ≥0} (e : EventStream A ℓ) : e.filterMap some = e := by
  ext t h₁ h₂
  · simp
  · exact filterMap_val_of_eq_some some e h₁ h₂ rfl

lemma filterMap_filterMap {A : Type u} {B : Type v} {C : Type*}
    (f : A → Option B) (g : B → Option C) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    (e.filterMap f).filterMap g = e.filterMap (fun a ↦ (f a).bind g) := by
  ext t h₁ h₂
  · rw [mem_filterMap_timestamps g, mem_filterMap_timestamps (fun a ↦ (f a).bind g)]
    constructor
    · rintro ⟨ht₁, hgs⟩
      obtain ⟨ht, hfb⟩ := some_filterMap_val f e ht₁
      exact ⟨ht, by simpa [hfb] using hgs⟩
    · rintro ⟨ht, hbind⟩
      cases hfa : f (e.val t ht) with
      | none => simp [hfa] at hbind
      | some b =>
        have ht₁ : t ∈ (e.filterMap f).timestamps :=
          (mem_filterMap_timestamps f e t).mpr ⟨ht, by simp [hfa]⟩
        exact ⟨ht₁, by rw [filterMap_val_of_eq_some f e ht₁ ht hfa]; simpa [hfa] using hbind⟩
  · obtain ⟨ht₁, hgc⟩ := some_filterMap_val g (e.filterMap f) h₁
    obtain ⟨ht, hfb⟩ := some_filterMap_val f e ht₁
    exact (filterMap_val_of_eq_some (fun a ↦ (f a).bind g) e h₂ ht (by simp [hfb, hgc])).symm

lemma filterMap_map {A : Type u} {B : Type v} {C : Type*}
    (h : A → B) (f : B → Option C) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    (e.map h).filterMap f = e.filterMap (f ∘ h) := by
  ext t h₁ h₂
  · simp
  · obtain ⟨ht, hfc⟩ := some_filterMap_val f (e.map h) h₁
    rw [map_val] at hfc
    exact (filterMap_val_of_eq_some (f ∘ h) e h₂ (by simpa using ht) hfc).symm

lemma map_filterMap {A : Type u} {B : Type v} {C : Type*}
    (f : A → Option B) (k : B → C) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    (e.filterMap f).map k = e.filterMap (fun a ↦ (f a).map k) := by
  ext t h₁ h₂
  · simp
  · rw [map_val]
    obtain ⟨ht, hfb⟩ := some_filterMap_val f e (by simpa using h₁)
    exact (filterMap_val_of_eq_some (fun a ↦ (f a).map k) e h₂ ht (by simp [hfb])).symm

@[simp]
lemma filterMap_empty {A : Type u} {B : Type v} (f : A → Option B) (ℓ : ℝ≥0) :
    (empty A ℓ).filterMap f = empty B ℓ := by rw [eq_empty_iff]; ext t; simp

private noncomputable def restrictTimestamps {A : Type u} {ℓ : ℝ≥0} (a ℓ' : ℝ≥0)
    (e : EventStream A ℓ) : Finset ℝ :=
  (e.timestamps.filter (fun s ↦ (a : ℝ) ≤ s ∧ s ≤ (a : ℝ) + (ℓ' : ℝ))).image
    (fun s ↦ s - (a : ℝ))

private lemma mem_restrictTimestamps_iff {A : Type u} {ℓ : ℝ≥0} (a ℓ' : ℝ≥0)
    (e : EventStream A ℓ) (t : ℝ) :
    t ∈ restrictTimestamps a ℓ' e ↔
      t ∈ Set.Icc (0 : ℝ) (ℓ' : ℝ) ∧ t + (a : ℝ) ∈ e.timestamps := by
  simp only [restrictTimestamps, Finset.mem_image, Finset.mem_filter, Set.mem_Icc]
  exact ⟨fun ⟨s, ⟨hs, hsa, hsle⟩, hst⟩ ↦ ⟨⟨by linarith, by linarith⟩, by simpa [← hst] using hs⟩,
    fun ⟨⟨ht0, htℓ⟩, hta⟩ ↦ ⟨t + (a : ℝ), ⟨hta, by linarith, by linarith⟩, by ring⟩⟩

/-- Restriction of a length-`ℓ` event stream along a morphism `f : ℓ' ⟶ ℓ` in `IntervalCat`. -/
noncomputable def restrictHom {A : Type u} {ℓ' ℓ : IntervalCat} (f : ℓ' ⟶ ℓ)
    (e : EventStream A ℓ.length) : EventStream A ℓ'.length where
  timestamps := restrictTimestamps f.phase ℓ'.length e
  timestamps_mem t ht := ((mem_restrictTimestamps_iff f.phase ℓ'.length e t).mp ht).1
  val t ht := e.val (t + (f.phase : ℝ))
    ((mem_restrictTimestamps_iff f.phase ℓ'.length e t).mp ht).2

/-- Phase-shifted restriction `e|_{[a, a + ℓ']}` of a length-`ℓ` event stream along
`Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩`, retaining timestamps `s ∈ [a, a + ℓ']` and shifting them by `s ↦ s - a`
into `[0, ℓ']`. -/
noncomputable def restrict {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e : EventStream A ℓ) : EventStream A ℓ' :=
  e.restrictHom (IntervalHom.mk' a ha)

lemma restrict_def {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e : EventStream A ℓ) : e.restrict a ha = e.restrictHom (IntervalHom.mk' a ha) := by rfl

lemma restrictHom_eq_restrict {A : Type u} {ℓ' ℓ : IntervalCat} (f : ℓ' ⟶ ℓ)
    (e : EventStream A ℓ.length) :
    e.restrictHom f = e.restrict (IntervalHom.phase f) (IntervalHom.le f) := by rfl

@[simp, grind =]
lemma mem_restrict_timestamps {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e : EventStream A ℓ) (t : ℝ) :
    t ∈ (e.restrict a ha).timestamps ↔
      t ∈ Set.Icc (0 : ℝ) (ℓ' : ℝ) ∧ t + (a : ℝ) ∈ e.timestamps :=
  mem_restrictTimestamps_iff a ℓ' e t

@[simp]
lemma restrict_val {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ)
    (e : EventStream A ℓ) (t : ℝ) (ht : t ∈ (e.restrict a ha).timestamps) :
    (e.restrict a ha).val t ht =
      e.val (t + (a : ℝ)) ((mem_restrict_timestamps a ha e t).mp ht).2 := by rfl

@[simp]
lemma restrict_zero_self {A : Type u} {ℓ : ℝ≥0} (ha : (0 : ℝ≥0) + ℓ ≤ ℓ)
    (e : EventStream A ℓ) : e.restrict 0 ha = e := by
  ext t h₁ h₂
  · rw [mem_restrict_timestamps]
    simp only [NNReal.coe_zero, add_zero, and_iff_right_iff_imp]
    exact e.timestamps_mem t
  · rw [restrict_val]; exact e.val_congr (by simp)

lemma restrict_restrict {A : Type u} {ℓ ℓ' ℓ'' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (b : ℝ≥0) (hb : b + ℓ'' ≤ ℓ') (e : EventStream A ℓ) :
    (e.restrict a ha).restrict b hb =
      e.restrict (b + a) (by
        calc
          b + a + ℓ'' = a + (b + ℓ'') := by abel
          _ ≤ a + ℓ' := add_le_add_right hb a
          _ ≤ ℓ := ha) := by
  ext t h₁ h₂
  · simp only [mem_restrict_timestamps, Set.mem_Icc, NNReal.coe_add]
    have hb_coe : (b : ℝ) + (ℓ'' : ℝ) ≤ (ℓ' : ℝ) := by exact_mod_cast hb
    have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := b.coe_nonneg
    refine ⟨fun ⟨⟨ht0, htℓ⟩, _, htab⟩ ↦ ⟨⟨ht0, htℓ⟩, by convert htab using 1; ring⟩,
      fun ⟨⟨ht0, htℓ⟩, htab⟩ ↦
        ⟨⟨ht0, htℓ⟩, ⟨by linarith, by linarith⟩, by convert htab using 1; ring⟩⟩
  · simp only [restrict_val]; apply e.val_congr; push_cast; ring

@[simp]
lemma restrict_empty {A : Type u} {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) :
    (empty A ℓ).restrict a ha = empty A ℓ' := by rw [eq_empty_iff]; ext t; simp

@[simp]
lemma map_restrict {A : Type u} {B : Type v} (f : A → B) {ℓ ℓ' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (e : EventStream A ℓ) :
    (e.restrict a ha).map f = (e.map f).restrict a ha := by
  ext t h₁ h₂
  · simp
  · simp [map]

lemma restrict_filterMap {A : Type u} {B : Type v} (f : A → Option B) {ℓ ℓ' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (e : EventStream A ℓ) :
    (e.filterMap f).restrict a ha = (e.restrict a ha).filterMap f := by
  ext t h₁ h₂
  · rw [mem_restrict_timestamps, mem_filterMap_timestamps, mem_filterMap_timestamps]
    exact ⟨fun ⟨htIcc, hta, hs⟩ ↦ ⟨(mem_restrict_timestamps a ha e t).mpr ⟨htIcc, hta⟩, hs⟩,
      fun ⟨ht', hs⟩ ↦
        let hm := (mem_restrict_timestamps a ha e t).mp ht'
        ⟨hm.1, hm.2, hs⟩⟩
  · rw [restrict_val]
    have hm := (mem_restrict_timestamps a ha (e.filterMap f) t).mp h₁
    obtain ⟨hta, hfb⟩ := some_filterMap_val f e hm.2
    have htr : t ∈ (e.restrict a ha).timestamps :=
      (mem_restrict_timestamps a ha e t).mpr ⟨hm.1, hta⟩
    exact (filterMap_val_of_eq_some f (e.restrict a ha) h₂ htr (by simpa using hfb)).symm

/-- Subinterval restriction `e|_{[t, t']}` in `[0, t' - t]` for `0 ≤ t ≤ t' ≤ ℓ`, shifting
timestamps in `[t, t']` by `-t`. -/
noncomputable def restrictIcc {A : Type u} {ℓ : ℝ≥0} (t t' : ℝ≥0)
    (htt' : t ≤ t') (ht' : t' ≤ ℓ) (e : EventStream A ℓ) : EventStream A (t' - t) :=
  e.restrict t ((add_tsub_cancel_of_le htt').symm ▸ ht')

lemma restrictIcc_def {A : Type u} {ℓ : ℝ≥0} (t t' : ℝ≥0)
    (htt' : t ≤ t') (ht' : t' ≤ ℓ) (e : EventStream A ℓ) :
    e.restrictIcc t t' htt' ht' = e.restrict t ((add_tsub_cancel_of_le htt').symm ▸ ht') := by rfl

@[simp, grind =]
lemma mem_restrictIcc_timestamps {A : Type u} {ℓ : ℝ≥0} (t t' : ℝ≥0)
    (htt' : t ≤ t') (ht' : t' ≤ ℓ) (e : EventStream A ℓ) (s : ℝ) :
    s ∈ (e.restrictIcc t t' htt' ht').timestamps ↔
      s ∈ Set.Icc (0 : ℝ) ((t' - t : ℝ≥0) : ℝ) ∧ s + (t : ℝ) ∈ e.timestamps :=
  mem_restrict_timestamps t _ e s

/-- The untranslated timestamp subset `{s ∈ S | t ≤ s ≤ t'}` of an event stream `e`. -/
noncomputable def unshiftedTimestamps {A : Type u} {ℓ : ℝ≥0} (t t' : ℝ)
    (e : EventStream A ℓ) : Finset ℝ :=
  e.timestamps.filter (fun s ↦ t ≤ s ∧ s ≤ t')

@[simp, grind =]
lemma mem_unshiftedTimestamps {A : Type u} {ℓ : ℝ≥0} (t t' : ℝ)
    (e : EventStream A ℓ) (s : ℝ) :
    s ∈ e.unshiftedTimestamps t t' ↔ s ∈ e.timestamps ∧ t ≤ s ∧ s ≤ t' := by
  simp [unshiftedTimestamps]

/-- Witness that the untranslated timestamp subset `S_{t, t'}` does not lie in `[0, t' - t]` when
`t > 0`: for `ℓ = 2`, `t = 1`, `t' = 2`, and `S = {2}`, `2 ∈ S_{1, 2}` while
`2 ∉ [0, 2 - 1] = [0, 1]`. -/
theorem unshiftedTimestamps_not_subset_Icc :
    ∃ (e : EventStream Unit 2) (s : ℝ),
      s ∈ e.unshiftedTimestamps 1 2 ∧ s ∉ Set.Icc (0 : ℝ) ((2 : ℝ) - 1) :=
  ⟨singleton (ℓ := 2) 2 (Set.mem_Icc.mpr ⟨by norm_num, (NNReal.coe_ofNat 2).symm.le⟩) (), 2,
    by rw [mem_unshiftedTimestamps, mem_singleton_timestamps]; norm_num, by norm_num⟩

end EventStream

/-- Color transitions of a Swiss traffic light. -/
inductive TrafficLightTransition : Type
  /-- Transition from red to red-orange (`redToOrange`). -/
  | redToOrange
  /-- Transition from red-orange to green (`orangeToGreen`). -/
  | orangeToGreen
  /-- Transition from green to orange (`greenToOrange`). -/
  | greenToOrange
  /-- Transition from orange to red (`orangeToRed`). -/
  | orangeToRed
  deriving DecidableEq, Repr

/-- The length-60 Swiss traffic light event stream with timestamps `{20, 25, 45, 50}` and
transition values `redToOrange`, `orangeToGreen`, `greenToOrange`, and `orangeToRed`. -/
noncomputable def swissTrafficLightStream : EventStream TrafficLightTransition 60 where
  timestamps := {20, 25, 45, 50}
  timestamps_mem t ht := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> simp [Set.mem_Icc] <;> norm_num
  val t _ :=
    if t = 20 then .redToOrange
    else if t = 25 then .orangeToGreen
    else if t = 45 then .greenToOrange
    else .orangeToRed

@[simp]
lemma swissTrafficLightStream_timestamps :
    swissTrafficLightStream.timestamps = ({20, 25, 45, 50} : Finset ℝ) := by rfl

/-- The Swiss traffic light event stream has 4 distinct timestamps. -/
theorem swissTrafficLightStream_card : swissTrafficLightStream.timestamps.card = 4 := by
  rw [swissTrafficLightStream_timestamps, Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num), Finset.card_insert_of_notMem (by norm_num),
    Finset.card_singleton]

@[simp]
lemma swissTrafficLightStream_val_20
    (h : (20 : ℝ) ∈ swissTrafficLightStream.timestamps := by simp) :
    swissTrafficLightStream.val 20 h = .redToOrange := by
  simp [swissTrafficLightStream]

@[simp]
lemma swissTrafficLightStream_val_25
    (h : (25 : ℝ) ∈ swissTrafficLightStream.timestamps := by simp) :
    swissTrafficLightStream.val 25 h = .orangeToGreen := by
  simp [swissTrafficLightStream]

@[simp]
lemma swissTrafficLightStream_val_45
    (h : (45 : ℝ) ∈ swissTrafficLightStream.timestamps := by simp) :
    swissTrafficLightStream.val 45 h = .greenToOrange := by
  simp [swissTrafficLightStream]

@[simp]
lemma swissTrafficLightStream_val_50
    (h : (50 : ℝ) ∈ swissTrafficLightStream.timestamps := by simp) :
    swissTrafficLightStream.val 50 h = .orangeToRed := by
  simp [swissTrafficLightStream]

end EventStreamCarrier

/-! ### 2. Functoriality and Sheaf Property of $\mathrm{Ev}$ -/

section EventSheafSection

universe u

/-- The `IntervalCat`-presheaf $\mathrm{Ev}_A$ assigning `EventStream A ℓ` to `⟨ℓ⟩` and acting on
morphisms by `EventStream.restrictHom`. -/
@[expose] noncomputable def eventPresheaf (A : Type u) : IntPresheaf.{u} where
  obj x := EventStream A x.unop.length
  map f := ↾(EventStream.restrictHom f.unop)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro e
    exact EventStream.restrict_zero_self _ e
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro e
    dsimp [EventStream.restrictHom_eq_restrict]
    exact (EventStream.restrict_restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop)
      (IntervalHom.phase g.unop) (IntervalHom.le g.unop) e).symm

lemma eventPresheaf_obj (A : Type u) (x : IntervalCatᵒᵖ) :
    (eventPresheaf A).obj x = EventStream A x.unop.length := rfl

@[simp]
lemma eventPresheaf_map_apply (A : Type u) {x y : IntervalCatᵒᵖ} (f : x ⟶ y)
    (e : EventStream A x.unop.length) :
    (eventPresheaf A).map f e =
      e.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop) := by rfl

private lemma val_eq_of_eq {A : Type u} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ} (h : e₁ = e₂)
    {t : ℝ} (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps) :
    e₁.val t h₁ = e₂.val t h₂ := by
  subst h; rfl

/-- Endpoint compatibility of `e ∈ Ev_A(ℓ)` and `e' ∈ Ev_A(ℓ')` holds iff `ℓ ∈ e.timestamps` is
equivalent to `0 ∈ e'.timestamps` and their values agree whenever both endpoint events occur. -/
theorem eventPresheaf_compatible_iff {A : Type u} {ℓ ℓ' : ℝ≥0}
    (e : EventStream A ℓ) (e' : EventStream A ℓ') :
    (eventPresheaf A).Compatible e e' ↔
      ((ℓ : ℝ) ∈ e.timestamps ↔ (0 : ℝ) ∈ e'.timestamps) ∧
      ∀ (hℓ : (ℓ : ℝ) ∈ e.timestamps) (h0 : (0 : ℝ) ∈ e'.timestamps),
        e.val (ℓ : ℝ) hℓ = e'.val (0 : ℝ) h0 := by
  change e.restrict (ℓ' := 0) ℓ (by simp) = e'.restrict (ℓ' := 0) 0 (by simp) ↔ _
  constructor
  · intro h
    have hmem : (0 : ℝ) ∈ (e.restrict (ℓ' := 0) ℓ (by simp)).timestamps ↔
        (0 : ℝ) ∈ (e'.restrict (ℓ' := 0) 0 (by simp)).timestamps := by rw [h]
    simp only [EventStream.mem_restrict_timestamps, NNReal.coe_zero, Set.Icc_self,
      Set.mem_singleton_iff, true_and, zero_add, add_zero] at hmem
    refine ⟨hmem, fun hℓ h0 ↦ ?_⟩
    have h1 : (0 : ℝ) ∈ (e.restrict (ℓ' := 0) ℓ (by simp)).timestamps := by simp [hℓ]
    have h2 : (0 : ℝ) ∈ (e'.restrict (ℓ' := 0) 0 (by simp)).timestamps := by simp [h0]
    have hv := val_eq_of_eq h h1 h2
    simp only [EventStream.restrict_val] at hv
    exact (e.val_congr (zero_add (ℓ : ℝ)).symm).trans
      (hv.trans (e'.val_congr (add_zero (0 : ℝ))))
  · rintro ⟨hiff, hval⟩
    ext t h₁ h₂
    · simp only [EventStream.mem_restrict_timestamps, NNReal.coe_zero, Set.Icc_self,
        Set.mem_singleton_iff, add_zero]
      exact ⟨fun ⟨ht, hℓ⟩ ↦ ⟨ht, ht.symm ▸ hiff.mp (by simpa [ht] using hℓ)⟩,
        fun ⟨ht, h0⟩ ↦ ⟨ht, by simpa [ht] using hiff.mpr (ht ▸ h0)⟩⟩
    · simp only [EventStream.restrict_val]
      have ht : t = 0 := by simpa using ((EventStream.mem_restrict_timestamps ℓ _ e t).mp h₁).1
      subst ht
      have hℓ : (ℓ : ℝ) ∈ e.timestamps := by
        simpa using ((EventStream.mem_restrict_timestamps ℓ _ e 0).mp h₁).2
      exact (e.val_congr (zero_add (ℓ : ℝ))).trans
        ((hval hℓ (hiff.mp hℓ)).trans (e'.val_congr (add_zero (0 : ℝ)).symm))

namespace EventStream

private noncomputable def glueTimestamps {A : Type u} {ℓ ℓ' : ℝ≥0}
    (e : EventStream A ℓ) (e' : EventStream A ℓ') : Finset ℝ :=
  e.timestamps ∪ e'.timestamps.image (fun t' ↦ t' + (ℓ : ℝ))

private lemma mem_glueTimestamps_iff {A : Type u} {ℓ ℓ' : ℝ≥0}
    (e : EventStream A ℓ) (e' : EventStream A ℓ') (t : ℝ) :
    t ∈ glueTimestamps e e' ↔ t ∈ e.timestamps ∨ t - (ℓ : ℝ) ∈ e'.timestamps := by
  simp only [glueTimestamps, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨t', ht', h⟩ ↦ by simpa [← h] using ht',
    fun ht' ↦ ⟨t - (ℓ : ℝ), ht', by ring⟩⟩

/-- Explicit glued event stream `(T ∪ {t' + ℓ | t' ∈ T'}, s'') ∈ Ev_A(ℓ + ℓ')` of two compatible
event streams `e ∈ Ev_A(ℓ)` and `e' ∈ Ev_A(ℓ')`. -/
noncomputable def glue {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ) (e' : EventStream A ℓ')
    (_hcompat : (eventPresheaf A).Compatible e e') : EventStream A (ℓ + ℓ') where
  timestamps := glueTimestamps e e'
  timestamps_mem t ht := by
    rw [mem_glueTimestamps_iff] at ht
    simp only [Set.mem_Icc, NNReal.coe_add]
    rcases ht with h₁ | h₂
    · exact ⟨(e.timestamps_mem t h₁).1, by linarith [(e.timestamps_mem t h₁).2, ℓ'.coe_nonneg]⟩
    · have hm := e'.timestamps_mem (t - (ℓ : ℝ)) h₂
      exact ⟨by linarith [hm.1, ℓ.coe_nonneg], by linarith [hm.2]⟩
  val t ht :=
    if h₁ : t ∈ e.timestamps then e.val t h₁
    else e'.val (t - (ℓ : ℝ)) (((mem_glueTimestamps_iff e e' t).mp ht).resolve_left h₁)

@[simp]
lemma glue_timestamps {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ) (e' : EventStream A ℓ')
    (hcompat : (eventPresheaf A).Compatible e e') :
    (e.glue e' hcompat).timestamps =
      e.timestamps ∪ e'.timestamps.image (fun t' ↦ t' + (ℓ : ℝ)) := by rfl

@[grind =]
lemma mem_glue_timestamps {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ)
    (e' : EventStream A ℓ') (hcompat : (eventPresheaf A).Compatible e e') (t : ℝ) :
    t ∈ (e.glue e' hcompat).timestamps ↔
      t ∈ e.timestamps ∨ t - (ℓ : ℝ) ∈ e'.timestamps :=
  mem_glueTimestamps_iff e e' t

@[simp]
lemma glue_val_left {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ) (e' : EventStream A ℓ')
    (hcompat : (eventPresheaf A).Compatible e e') {t : ℝ} (ht : t ∈ e.timestamps)
    (htg : t ∈ (e.glue e' hcompat).timestamps :=
      (mem_glue_timestamps e e' hcompat t).mpr (Or.inl ht)) :
    (e.glue e' hcompat).val t htg = e.val t ht := by simp [glue, ht]

@[simp]
lemma glue_val_right {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ) (e' : EventStream A ℓ')
    (hcompat : (eventPresheaf A).Compatible e e') {t' : ℝ} (ht' : t' ∈ e'.timestamps)
    (htg : t' + (ℓ : ℝ) ∈ (e.glue e' hcompat).timestamps :=
      (mem_glue_timestamps e e' hcompat (t' + (ℓ : ℝ))).mpr (Or.inr (by simpa using ht'))) :
    (e.glue e' hcompat).val (t' + (ℓ : ℝ)) htg = e'.val t' ht' := by
  obtain ⟨_, hval⟩ := (eventPresheaf_compatible_iff e e').mp hcompat
  simp only [glue]
  split_ifs with h₁
  · have ht0 : t' = 0 := by
      linarith [(e.timestamps_mem _ h₁).2, (e'.timestamps_mem _ ht').1]
    exact (e.val_congr (by linarith)).trans
      ((hval (by simpa [ht0] using h₁) (by simpa [ht0] using ht')).trans (e'.val_congr ht0.symm))
  · exact e'.val_congr (by ring)

@[simp]
lemma glue_restrict_left {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ)
    (e' : EventStream A ℓ') (hcompat : (eventPresheaf A).Compatible e e') :
    (e.glue e' hcompat).restrict (ℓ' := ℓ) 0 (by simp) = e := by
  obtain ⟨hiff, _⟩ := (eventPresheaf_compatible_iff e e').mp hcompat
  ext t h₁ h₂
  · simp only [mem_restrict_timestamps, NNReal.coe_zero, add_zero, mem_glue_timestamps,
      Set.mem_Icc]
    refine ⟨fun ⟨⟨_, htℓ⟩, h⟩ ↦ h.elim _root_.id (fun ht' ↦ ?_),
      fun hte ↦ ⟨e.timestamps_mem t hte, Or.inl hte⟩⟩
    have heq : t = (ℓ : ℝ) := by linarith [(e'.timestamps_mem _ ht').1]
    exact heq ▸ hiff.mpr (by simpa [heq] using ht')
  · rw [restrict_val]
    exact (glue_val_left e e' hcompat (by simpa using h₂) _).trans (e.val_congr (add_zero t))

@[simp]
lemma glue_restrict_right {A : Type u} {ℓ ℓ' : ℝ≥0} (e : EventStream A ℓ)
    (e' : EventStream A ℓ') (hcompat : (eventPresheaf A).Compatible e e') :
    (e.glue e' hcompat).restrict (ℓ' := ℓ') ℓ (by simp) = e' := by
  obtain ⟨hiff, _⟩ := (eventPresheaf_compatible_iff e e').mp hcompat
  ext t h₁ h₂
  · simp only [mem_restrict_timestamps, mem_glue_timestamps, add_sub_cancel_right, Set.mem_Icc]
    refine ⟨fun ⟨⟨ht0, _⟩, h⟩ ↦ h.elim (fun hte ↦ ?_) _root_.id,
      fun ht' ↦ ⟨e'.timestamps_mem t ht', Or.inr ht'⟩⟩
    have ht0_eq : t = 0 := by linarith [(e.timestamps_mem _ hte).2]
    exact ht0_eq ▸ hiff.mp (by simpa [ht0_eq] using hte)
  · rw [restrict_val]; exact glue_val_right e e' hcompat h₂ _

end EventStream

private lemma eq_of_restrict_left_right {A : Type u} {ℓ ℓ' : ℝ≥0}
    {q₁ q₂ : EventStream A (ℓ + ℓ')}
    (hl : q₁.restrict (ℓ' := ℓ) 0 (by simp) = q₂.restrict (ℓ' := ℓ) 0 (by simp))
    (hr : q₁.restrict (ℓ' := ℓ') ℓ (by simp) = q₂.restrict (ℓ' := ℓ') ℓ (by simp)) :
    q₁ = q₂ := by
  have hmem_l (q : EventStream A (ℓ + ℓ')) {t : ℝ} (ht : t ≤ (ℓ : ℝ)) :
      t ∈ q.timestamps ↔ t ∈ (q.restrict (ℓ' := ℓ) 0 (by simp)).timestamps := by
    rw [EventStream.mem_restrict_timestamps]
    simp only [NNReal.coe_zero, add_zero, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨⟨(q.timestamps_mem t h).1, ht⟩, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have hmem_r (q : EventStream A (ℓ + ℓ')) {t : ℝ} (ht : (ℓ : ℝ) ≤ t) :
      t ∈ q.timestamps ↔ t - (ℓ : ℝ) ∈ (q.restrict (ℓ' := ℓ') ℓ (by simp)).timestamps := by
    rw [EventStream.mem_restrict_timestamps]
    simp only [Set.mem_Icc, sub_add_cancel]
    refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h⟩
    have hm := q.timestamps_mem t h
    rw [Set.mem_Icc, NNReal.coe_add] at hm
    exact ⟨⟨by linarith, by linarith⟩, h⟩
  ext t h₁ h₂
  · by_cases ht : t ≤ (ℓ : ℝ)
    · rw [hmem_l q₁ ht, hmem_l q₂ ht, hl]
    · rw [hmem_r q₁ (le_of_not_ge ht), hmem_r q₂ (le_of_not_ge ht), hr]
  · by_cases ht : t ≤ (ℓ : ℝ)
    · have hq₁ : t ∈ (q₁.restrict (ℓ' := ℓ) 0 (by simp)).timestamps := (hmem_l q₁ ht).mp h₁
      have hq₂ : t ∈ (q₂.restrict (ℓ' := ℓ) 0 (by simp)).timestamps := (hmem_l q₂ ht).mp h₂
      have hv := val_eq_of_eq hl hq₁ hq₂
      simp only [EventStream.restrict_val] at hv
      exact (q₁.val_congr (add_zero t).symm).trans (hv.trans (q₂.val_congr (add_zero t)))
    · have ht' : (ℓ : ℝ) ≤ t := le_of_not_ge ht
      have hq₁ : t - (ℓ : ℝ) ∈ (q₁.restrict (ℓ' := ℓ') ℓ (by simp)).timestamps :=
        (hmem_r q₁ ht').mp h₁
      have hq₂ : t - (ℓ : ℝ) ∈ (q₂.restrict (ℓ' := ℓ') ℓ (by simp)).timestamps :=
        (hmem_r q₂ ht').mp h₂
      have hv := val_eq_of_eq hr hq₁ hq₂
      simp only [EventStream.restrict_val] at hv
      exact (q₁.val_congr (sub_add_cancel t (ℓ : ℝ)).symm).trans
        (hv.trans (q₂.val_congr (sub_add_cancel t (ℓ : ℝ))))

/-- For any type `A`, the event presheaf `eventPresheaf A` satisfies the `IntervalCat`-sheaf
gluing condition. -/
instance instIsIntSheafEventPresheaf (A : Type u) : IsIntSheaf (eventPresheaf A) where
  existsUnique_glue {_ _ e e'} hcompat :=
    ⟨e.glue e' hcompat, ⟨e.glue_restrict_left e' hcompat, e.glue_restrict_right e' hcompat⟩,
      fun _ ⟨hql, hqr⟩ ↦ eq_of_restrict_left_right
        (hql.trans (e.glue_restrict_left e' hcompat).symm)
        (hqr.trans (e.glue_restrict_right e' hcompat).symm)⟩

/-- The event `IntervalCat`-sheaf $\mathrm{Ev}_A \in \widetilde{\mathsf{Int}}$. -/
@[expose] noncomputable def eventSheaf (A : Type u) : IntSheaf.{u} :=
  IntSheaf.mk (eventPresheaf A)

lemma eventSheaf_def (A : Type u) : eventSheaf A = IntSheaf.mk (eventPresheaf A) := rfl

lemma eventSheaf_obj (A : Type u) : (eventSheaf A).obj = eventPresheaf A := rfl

lemma eventSheaf_sections (A : Type u) (x : IntervalCatᵒᵖ) :
    (eventSheaf A).obj.obj x = EventStream A x.unop.length := rfl

/-- Induced morphism $\mathrm{Ev}_f : \mathrm{Ev}_A \to \mathrm{Ev}_B$ in `IntSheaf` along a
function `f : A → B`. -/
@[expose] noncomputable def eventMap {A B : Type u} (f : A → B) :
    eventSheaf A ⟶ eventSheaf B :=
  IntSheaf.homMk
    { app := fun _ ↦ ↾(EventStream.map f)
      naturality := fun _ _ u ↦ by
        apply ConcreteCategory.hom_ext
        intro e
        exact EventStream.map_restrict f (IntervalHom.phase u.unop) (IntervalHom.le u.unop) e }

@[simp]
lemma eventMap_app {A B : Type u} (f : A → B) (x : IntervalCatᵒᵖ)
    (e : EventStream A x.unop.length) : (eventMap f).hom.app x e = e.map f := by rfl

@[simp]
lemma eventMap_id (A : Type u) : eventMap (_root_.id : A → A) = 𝟙 (eventSheaf A) := by
  apply IntSheaf.hom_ext; intro ℓ
  apply ConcreteCategory.hom_ext; intro e
  exact EventStream.map_id e

lemma eventMap_comp {A B C : Type u} (f : A → B) (g : B → C) :
    eventMap (g ∘ f) = eventMap f ≫ eventMap g := by
  apply IntSheaf.hom_ext; intro ℓ
  apply ConcreteCategory.hom_ext; intro e
  exact (EventStream.map_comp f g e).symm

/-- The functor $\mathrm{Ev} : \mathsf{Set} \to \widetilde{\mathsf{Int}}$ sending `A` to
`eventSheaf A` and `f : A ⟶ B` to `eventMap f`. -/
@[expose] noncomputable def eventSheafFunctor : Type u ⥤ IntSheaf.{u} where
  obj := eventSheaf
  map f := eventMap (fun a ↦ f a)
  map_id A := eventMap_id A
  map_comp f g := eventMap_comp (fun a ↦ f a) (fun b ↦ g b)

lemma eventSheafFunctor_obj (A : Type u) : eventSheafFunctor.obj A = eventSheaf A := rfl

@[simp]
lemma eventSheafFunctor_map {A B : Type u} (f : A ⟶ B) :
    eventSheafFunctor.map f = eventMap (fun a ↦ f a) := by rfl

lemma eventSheafFunctor_map_app {A B : Type u} (f : A ⟶ B) (x : IntervalCatᵒᵖ)
    (e : EventStream A x.unop.length) :
    (eventSheafFunctor.map f).hom.app x e = e.map (fun a ↦ f a) := by rfl

end EventSheafSection

end Papers.arxiv_2005_04715
