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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2005_04715.Causality
public import Papers.arxiv_2005_04715.EventMonoidal

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Event-Based Systems, Discrete Dynamical Systems, Filters, and Operations

This module formalizes event-based systems, consistent behaviors, discrete dynamical systems
(DDS), event filters, series composition, parallel tensor products, feedback traces, closed-loop
traces, and their causality preservation properties from Section 3 of G. Zardini, D. I. Spivak,
A. Censi, and E. Frazzoli, *A Compositional Sheaf-Theoretic Framework for Event-Based Systems
(Extended Version)* (`arXiv:2005.04715v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2005_04715.EventSystem`,
  `Papers.arxiv_2005_04715.EventSystem.consistentBehaviors`: $(A, B)$-event-based systems as
  spans in $\widetilde{\mathsf{Int}}$ between $\mathrm{Ev}_A$ and $\mathrm{Ev}_B$, consistent
  internal behavior preimages $(f^{\mathrm{in}})^{-1}(e)$, and equivalence characterizations of
  input-totality and input-determinism via `consistentBehaviors`.
* `Papers.arxiv_2005_04715.DiscreteDynamicalSystem`,
  `Papers.arxiv_2005_04715.naiveDdsPresheaf`,
  `Papers.arxiv_2005_04715.not_isIntSheaf_naiveDdsPresheaf`: discrete dynamical systems $(S,
  f^{\mathrm{upd}}, f^{\mathrm{rdt}})$, the literal un-anchored DDS presheaf
  `naiveDdsPresheaf`, and a concrete counterexample proving it is not an $\mathsf{Int}$-sheaf.
* `Papers.arxiv_2005_04715.DdsSection`, `Papers.arxiv_2005_04715.ddsRunState`,
  `Papers.arxiv_2005_04715.ddsSheaf`, `Papers.arxiv_2005_04715.ddsMachine`,
  `Papers.arxiv_2005_04715.ddsMealyMachine`: the faithful initial-state-anchored DDS sheaf
  (storing initial entering state `init : S` together with the input stream `e : EventStream A ℓ`)
  and its Moore (`ddsMachine`) and Mealy (`ddsMealyMachine`) event-based systems, together with
  input-totality and input-determinism proofs.
* `Papers.arxiv_2005_04715.filterMorph`, `Papers.arxiv_2005_04715.filterSystem`: $(A,
  A')$-filter event-based systems and their input-totality and input-determinism.
* `Papers.arxiv_2005_04715.EventSystem.comp`, `Papers.arxiv_2005_04715.EventSystem.tensor`,
  `Papers.arxiv_2005_04715.EventSystem.traceProd`,
  `Papers.arxiv_2005_04715.EventSystem.traceOnEventProd`,
  `Papers.arxiv_2005_04715.EventSystem.loopTrace`: series composition, parallel tensor product
  via `eventMuIso`, feedback trace (both on $\mathrm{Ev}_A \times \mathrm{Ev}_C$ and on
  $\mathrm{Ev}_{A \odot C}$), closed-loop trace, and Causal Trace Theorem instantiations.

## Source correspondence

* Section 3, Definition  and Equation
  (`chapters/30_event.tex` lines 62–69): `EventSystem`, `EventSystem.consistentBehaviors`,
  `EventSystem.isInputTotal_iff_consistentBehaviors`,
  `EventSystem.isInputDeterministic_iff_consistentBehaviors`.
* Section 3, Example  (`chapters/30_event.tex` lines 87–102):
  `DiscreteDynamicalSystem`, `IsDdsValidStream`, `naiveDdsPresheaf`,
  `not_isIntSheaf_naiveDdsPresheaf`, `DdsSection`, `ddsRunState`, `ddsPresheaf`, `ddsSheaf`,
  `ddsStateStream`, `ddsMachine`, `ddsMealyMachine`, `ddsMachine_isInputTotal`,
  `ddsMachine_isInputDeterministic`.
* Section 3, Definition  (`chapters/30_event.tex` lines 106–113):
  `filterMorph`, `filterSystem`, `filterSystem_isInputTotal`, `filterSystem_isInputDeterministic`.
* Section 3, Definitions , , and
   (`chapters/30_event.tex` lines 212–277): `EventSystem.comp`,
  `EventSystem.tensor`, `EventSystem.traceProd`, `EventSystem.traceOnEventProd`,
  `EventSystem.loopTrace`, and causality preservation theorems.

## Formalization Notes

* Example  (`chapters/30_event.tex` lines 95–102): storing only event-time pairs
  `((T, a, s))` satisfying $s_{i+1} = f^{\mathrm{upd}}(a_i, s_i)$ between consecutive
  timestamps in $T$ defines an $\mathsf{Int}$-presheaf (`naiveDdsPresheaf`) that fails the
  sheaf gluing condition (`not_isIntSheaf_naiveDdsPresheaf`): two compatible length-$1$ sections
  with events at $0$ and $1$ and an event-free gap cannot glue on $[0, 2]$ when $s(2) \neq
  f^{\mathrm{upd}}(a(0), s(0))$. Anchoring each length-$\ell$ section with its entering
  pre-boundary state `init : S` and evolving state across $[0, a)$ by `ddsRunState` on
  restriction yields a genuine $\mathsf{Int}$-sheaf `ddsSheaf` and an input-total,
  input-deterministic event-based system `ddsMachine`.

## Notational conventions

* Definition  (`chapters/30_event.tex` line 108): the source writes $D = A$ as
  shorthand for the apex sheaf $D = \mathrm{Ev}_A$ (`eventSheaf A`) with $f^{\mathrm{in}} =
  \mathrm{id}_{\mathrm{Ev}_A}$ (`filterSystem`).
* Definition  (`chapters/30_event.tex` lines 262–269): the source writes
  type $(A \times C, B \times C)$ while taking projections $\pi_1, \pi_2$ into $\mathrm{Ev}_A,
  \mathrm{Ev}_B, \mathrm{Ev}_C$, i.e. wires $\mathrm{Ev}_A \times \mathrm{Ev}_C$ and
  $\mathrm{Ev}_B \times \mathrm{Ev}_C$ (`EventSystem.traceProd`), which under `eventMuIso`
  correspond to $\mathrm{Ev}_{A \odot C}$ and $\mathrm{Ev}_{B \odot C}$
  (`EventSystem.traceOnEventProd`).
-/

public section

noncomputable section

open scoped NNReal

namespace Papers.arxiv_2005_04715

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite

/-! ### 1. Event-Based Systems and Consistent Behaviors -/

section EventBasedSystems

universe u

/-- An $(A, B)$-event-based system is a machine between the event sheaves `eventSheaf A` and
`eventSheaf B`. -/
abbrev EventSystem (A B : Type u) : Type (u + 1) :=
  Machine (eventSheaf A) (eventSheaf B)

namespace EventSystem

/-- The set of internal length-`ℓ` behaviors of `P` consistent with an input event stream `e`,
defined as the preimage `(f^{in})⁻¹({e})`. -/
def consistentBehaviors {A B : Type u} (P : EventSystem A B) (ℓ : ℝ≥0)
    (e : EventStream A ℓ) : Set (P.apex.obj.obj (op (IntervalCat.mk ℓ))) :=
  (P.fin.hom.app (op (IntervalCat.mk ℓ))) ⁻¹' {e}

/-- Untagged definitional unfolding of `EventSystem.consistentBehaviors`. -/
lemma consistentBehaviors_def {A B : Type u} (P : EventSystem A B) (ℓ : ℝ≥0)
    (e : EventStream A ℓ) :
    P.consistentBehaviors ℓ e =
      (P.fin.hom.app (op (IntervalCat.mk ℓ))) ⁻¹' {e} := by
  rfl

@[simp, grind =]
lemma mem_consistentBehaviors_iff {A B : Type u} (P : EventSystem A B) (ℓ : ℝ≥0)
    (e : EventStream A ℓ) (c : P.apex.obj.obj (op (IntervalCat.mk ℓ))) :
    c ∈ P.consistentBehaviors ℓ e ↔ P.fin.hom.app (op (IntervalCat.mk ℓ)) c = e :=
  Iff.rfl

/-- Restriction along `Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩` carries behaviors consistent with `e` to behaviors
consistent with `e.restrict a ha`. -/
lemma consistentBehaviors_restrict {A B : Type u} (P : EventSystem A B) {ℓ ℓ' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) {e : EventStream A ℓ}
    {c : P.apex.obj.obj (op (IntervalCat.mk ℓ))} (hc : c ∈ P.consistentBehaviors ℓ e) :
    P.apex.obj.map (IntervalHom.mk' a ha).op c ∈
      P.consistentBehaviors ℓ' (e.restrict a ha) := by
  rw [mem_consistentBehaviors_iff] at hc ⊢
  have hnat := ConcreteCategory.congr_hom
    (P.fin.hom.naturality (IntervalHom.mk' a ha).op).symm c
  dsimp only [types_comp_apply] at hnat
  exact hnat.symm.trans ((congrArg ((eventSheaf A).obj.map (IntervalHom.mk' a ha).op) hc).trans
    (eventPresheaf_map_apply A (IntervalHom.mk' a ha).op e))

/-- An event-based system `P` is input-total iff every consistent behavior `c` on `[0, ℓ]` for
`e'|_{[0, ℓ]}` extends to a consistent behavior `c'` on `[0, ℓ + ε]` for `e'`. -/
theorem isInputTotal_iff_consistentBehaviors {A B : Type u} (P : EventSystem A B) :
    P.IsInputTotal ↔
      ∀ (ℓ ε : ℝ≥0) (c : P.apex.obj.obj (op (IntervalCat.mk ℓ)))
        (e' : EventStream A (ℓ + ε)),
        c ∈ P.consistentBehaviors ℓ (e'.restrict 0 (by simp)) →
        ∃ c' ∈ P.consistentBehaviors (ℓ + ε) e',
          P.apex.obj.map (IntervalHom.leftIncl ℓ ε).op c' = c := by
  rw [Machine.isInputTotal_iff, isTotalMorph_iff_forall_length]
  have hres (ℓ ε : ℝ≥0) (e' : EventStream A (ℓ + ε)) :
      (eventSheaf A).obj.map (IntervalHom.leftIncl ℓ ε).op e' = e'.restrict 0 (by simp) :=
    eventPresheaf_map_apply A (IntervalHom.leftIncl ℓ ε).op e'
  refine ⟨fun h ℓ ε c e' hc ↦ ?_, fun h ℓ ε c e' he' ↦ ?_⟩
  · have ha' : (eventSheaf A).obj.map (IntervalHom.leftIncl ℓ ε).op e' =
        P.fin.hom.app (op (IntervalCat.mk ℓ)) c :=
      (hres ℓ ε e').trans ((mem_consistentBehaviors_iff P ℓ _ c).mp hc).symm
    obtain ⟨c', hc'l, hc'r⟩ := h ℓ ε c e' ha'
    exact ⟨c', (mem_consistentBehaviors_iff P (ℓ + ε) e' c').mpr hc'r, hc'l⟩
  · obtain ⟨c', hc'mem, hc'l⟩ :=
      h ℓ ε c e' ((mem_consistentBehaviors_iff P ℓ _ c).mpr (he'.symm.trans (hres ℓ ε e')))
    exact ⟨c', hc'l, (mem_consistentBehaviors_iff P (ℓ + ε) e' c').mp hc'mem⟩

/-- Length-`0` characterization of `IsInputTotal` via `consistentBehaviors` (matching `h^ε_0`). -/
theorem isInputTotal_iff_consistentBehaviors_zero {A B : Type u} (P : EventSystem A B) :
    P.IsInputTotal ↔
      ∀ (ε : ℝ≥0), 0 < ε →
        ∀ (c₀ : P.apex.obj.obj (op (IntervalCat.mk 0)))
          (e' : EventStream A (0 + ε)),
          c₀ ∈ P.consistentBehaviors 0 (e'.restrict 0 (by simp)) →
          ∃ c' ∈ P.consistentBehaviors (0 + ε) e',
            P.apex.obj.map (IntervalHom.leftIncl 0 ε).op c' = c₀ := by
  rw [Machine.isInputTotal_iff, isTotalMorph_def]
  have hres0 (ε : ℝ≥0) (e' : EventStream A (0 + ε)) :
      ((extRestr ε).app (eventSheaf A)).hom.app (op (IntervalCat.mk 0)) e' =
        e'.restrict 0 (by simp) :=
    (extRestr_app_app ε (eventSheaf A) (op (IntervalCat.mk 0)) e').trans
      (eventPresheaf_map_apply A (IntervalHom.leftIncl 0 ε).op e')
  constructor
  · intro h ε hε c₀ e' hc₀
    have hcomp : ((extRestr ε).app (eventSheaf A)).hom.app (op (IntervalCat.mk 0)) e' =
        P.fin.hom.app (op (IntervalCat.mk 0)) c₀ :=
      (hres0 ε e').trans ((mem_consistentBehaviors_iff P 0 _ c₀).mp hc₀).symm
    obtain ⟨c', hc'⟩ := h ε hε ⟨(e', c₀), hcomp⟩
    refine ⟨c', (mem_consistentBehaviors_iff P (0 + ε) e' c').mpr ?_, ?_⟩
    · exact congrArg (fun z ↦ (Subtype.val z).1) hc'
    · exact congrArg (fun z ↦ (Subtype.val z).2) hc'
  · intro h ε hε ⟨⟨e', c₀⟩, hcomp⟩
    obtain ⟨c', hc'mem, hc'l⟩ :=
      h ε hε c₀ e' ((mem_consistentBehaviors_iff P 0 _ c₀).mpr (hcomp.symm.trans (hres0 ε e')))
    exact ⟨c', Subtype.ext
      (_root_.Prod.ext ((mem_consistentBehaviors_iff P _ _ _).mp hc'mem) hc'l)⟩

/-- An event-based system `P` is input-deterministic iff any two behaviors on `[0, ℓ + ε]`
consistent with the same input `e'` and agreeing on `[0, ℓ]` are equal. -/
theorem isInputDeterministic_iff_consistentBehaviors {A B : Type u} (P : EventSystem A B) :
    P.IsInputDeterministic ↔
      ∀ (ℓ ε : ℝ≥0) (e' : EventStream A (ℓ + ε))
        (c₁ c₂ : P.apex.obj.obj (op (IntervalCat.mk (ℓ + ε)))),
        c₁ ∈ P.consistentBehaviors (ℓ + ε) e' →
        c₂ ∈ P.consistentBehaviors (ℓ + ε) e' →
        P.apex.obj.map (IntervalHom.leftIncl ℓ ε).op c₁ =
          P.apex.obj.map (IntervalHom.leftIncl ℓ ε).op c₂ →
        c₁ = c₂ := by
  rw [Machine.isInputDeterministic_iff, isDeterministicMorph_iff_forall_length]
  constructor
  · intro h ℓ ε e' c₁ c₂ hc₁ hc₂ hl
    rw [mem_consistentBehaviors_iff] at hc₁ hc₂
    exact h ℓ ε c₁ c₂ hl (hc₁.trans hc₂.symm)
  · intro h ℓ ε c₁ c₂ hl hp
    exact h ℓ ε (P.fin.hom.app (op (IntervalCat.mk (ℓ + ε))) c₁) c₁ c₂
      rfl hp.symm hl

/-- Combined characterization: an input-total and input-deterministic event-based system extends
every consistent behavior `c` on `[0, ℓ]` uniquely along any future input `e'` on `[0, ℓ + ε]`.
-/
theorem existsUnique_consistentBehavior_of_isInputTotal_isInputDeterministic {A B : Type u}
    {P : EventSystem A B} (htot : P.IsInputTotal) (hdet : P.IsInputDeterministic)
    (ℓ ε : ℝ≥0) (c : P.apex.obj.obj (op (IntervalCat.mk ℓ)))
    (e' : EventStream A (ℓ + ε))
    (hc : c ∈ P.consistentBehaviors ℓ (e'.restrict 0 (by simp))) :
    ∃! c' : P.apex.obj.obj (op (IntervalCat.mk (ℓ + ε))),
      c' ∈ P.consistentBehaviors (ℓ + ε) e' ∧
      P.apex.obj.map (IntervalHom.leftIncl ℓ ε).op c' = c := by
  obtain ⟨c', hc'mem, hc'l⟩ :=
    (isInputTotal_iff_consistentBehaviors P).mp htot ℓ ε c e' hc
  refine ⟨c', ⟨hc'mem, hc'l⟩, fun c₂ ⟨hc₂mem, hc₂l⟩ ↦ ?_⟩
  exact (isInputDeterministic_iff_consistentBehaviors P).mp hdet ℓ ε e' c₂ c' hc₂mem hc'mem
    (hc₂l.trans hc'l.symm)

end EventSystem

end EventBasedSystems

/-! ### 2. Discrete Dynamical Systems and Sheaf Structure -/

section DiscreteDynamicalSystems

universe u

/-- An $(A, B)$-discrete dynamical system (DDS) with state type `S`, update map
`upd : A × S → S`, and readout map `rdt : S → B`. -/
structure DiscreteDynamicalSystem (A B S : Type u) : Type u where
  /-- State transition function $f^{\mathrm{upd}} : A \times S \to S$. -/
  upd : A × S → S
  /-- Output readout function $f^{\mathrm{rdt}} : S \to B$. -/
  rdt : S → B

section NaiveDdsCounterexample

private lemma eventStream_val_eq_of_eq {A : Type u} {ℓ : ℝ≥0} {e₁ e₂ : EventStream A ℓ}
    (h : e₁ = e₂) {t : ℝ} (h₁ : t ∈ e₁.timestamps) (h₂ : t ∈ e₂.timestamps) :
    e₁.val t h₁ = e₂.val t h₂ := by
  subst h; rfl

/-- The literal un-anchored DDS transition predicate on an `(A × S)`-valued event stream: for
consecutive sorted timestamps $t_i < t_{i+1}$, $s_{i+1} = f^{\mathrm{upd}}(a_i, s_i)$. -/
def IsDdsValidStream {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) {ℓ : ℝ≥0}
    (e : EventStream (A × S) ℓ) : Prop :=
  let L := e.timestamps.sort (· ≤ ·)
  ∀ (i : ℕ) (h1 : i < L.length) (h2 : i + 1 < L.length),
    (e.val L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))).2 =
      dds.upd (e.val L[i] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)))

/-- Untagged definitional unfolding of `IsDdsValidStream`. -/
lemma isDdsValidStream_def {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) {ℓ : ℝ≥0}
    (e : EventStream (A × S) ℓ) :
    IsDdsValidStream dds e =
      (let L := e.timestamps.sort (· ≤ ·)
       ∀ (i : ℕ) (h1 : i < L.length) (h2 : i + 1 < L.length),
         (e.val L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2))).2 =
           dds.upd (e.val L[i] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)))) := by
  rfl

private lemma sort_strictMono_getElem {T : Finset ℝ} {i j : ℕ} (hi : i < (T.sort (· ≤ ·)).length)
    (hj : j < (T.sort (· ≤ ·)).length) (hij : i < j) :
    (T.sort (· ≤ ·))[i] < (T.sort (· ≤ ·))[j] := by
  have hle : (T.sort (· ≤ ·))[i] ≤ (T.sort (· ≤ ·))[j] :=
    (List.pairwise_iff_getElem.mp (T.pairwise_sort (· ≤ ·))) i j hi hj hij
  have hne : (T.sort (· ≤ ·))[i] ≠ (T.sort (· ≤ ·))[j] :=
    (List.pairwise_iff_getElem.mp (T.sort_nodup (· ≤ ·))) i j hi hj hij
  exact lt_of_le_of_ne hle hne

private lemma sort_idx_lt_of_lt {T : Finset ℝ} {i j : ℕ}
    (hi : i < (T.sort (· ≤ ·)).length) (hj : j < (T.sort (· ≤ ·)).length)
    (h : (T.sort (· ≤ ·))[i] < (T.sort (· ≤ ·))[j]) : i < j := by
  by_contra hji
  push Not at hji
  rcases eq_or_lt_of_le hji with rfl | hlt
  · exact lt_irrefl _ h
  · exact absurd (sort_strictMono_getElem hj hi hlt) (not_lt.mpr h.le)

/-- Equivalent adjacent-timestamp formulation of `IsDdsValidStream`: `s(t₂) = upd (e(t₁))`
whenever `t₁ < t₂` are in `e.timestamps` with no intermediate timestamp strictly between them. -/
theorem isDdsValidStream_iff_adjacent {A B S : Type u}
    (dds : DiscreteDynamicalSystem A B S) {ℓ : ℝ≥0} (e : EventStream (A × S) ℓ) :
    IsDdsValidStream dds e ↔
      ∀ (t₁ : ℝ) (h₁ : t₁ ∈ e.timestamps) (t₂ : ℝ) (h₂ : t₂ ∈ e.timestamps),
        t₁ < t₂ → (∀ t ∈ e.timestamps, ¬ (t₁ < t ∧ t < t₂)) →
        (e.val t₂ h₂).2 = dds.upd (e.val t₁ h₁) := by
  let L := e.timestamps.sort (· ≤ ·)
  rw [isDdsValidStream_def]
  dsimp only
  constructor
  · intro hval t₁ ht₁ t₂ ht₂ ht₁₂ hgap
    obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr ht₁)
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr ht₂)
    have hij : i < j := sort_idx_lt_of_lt hi hj (hi_eq.symm ▸ hj_eq.symm ▸ ht₁₂)
    have hj_succ : j = i + 1 := by
      by_contra hne
      have hmid : i + 1 < j := by omega
      have h1 : t₁ < L[i + 1] := hi_eq ▸ sort_strictMono_getElem hi (by omega) (by omega)
      have h2 : L[i + 1] < t₂ := hj_eq ▸ sort_strictMono_getElem (by omega) hj hmid
      exact hgap L[i + 1] ((e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega)))
        ⟨h1, h2⟩
    subst hj_succ
    have hstep := hval i hi hj
    calc (e.val t₂ ht₂).2 = (e.val L[i + 1] _).2 := congrArg Prod.snd (e.val_congr hj_eq.symm)
      _ = dds.upd (e.val L[i] _) := hstep
      _ = dds.upd (e.val t₁ ht₁) := congrArg dds.upd (e.val_congr hi_eq)
  · intro hadj i h1 h2
    have hm1 : L[i] ∈ e.timestamps := (e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
    have hm2 : L[i + 1] ∈ e.timestamps := (e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h2)
    have hlt : L[i] < L[i + 1] := sort_strictMono_getElem h1 h2 (by omega)
    refine hadj L[i] hm1 L[i + 1] hm2 hlt fun t ht ⟨ht1, ht2⟩ ↦ ?_
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr ht)
    have hk_gt : i < k := sort_idx_lt_of_lt h1 hk (hk_eq.symm ▸ ht1)
    have hk_lt : k < i + 1 := sort_idx_lt_of_lt hk h2 (hk_eq.symm ▸ ht2)
    omega

/-- Restriction of a valid DDS stream along `Ph_a` remains valid because `[a, a + ℓ']` is an
interval, preserving adjacency of timestamps. -/
lemma IsDdsValidStream.restrict {A B S : Type u} {dds : DiscreteDynamicalSystem A B S}
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) {e : EventStream (A × S) ℓ}
    (he : IsDdsValidStream dds e) :
    IsDdsValidStream dds (e.restrict a ha) := by
  rw [isDdsValidStream_iff_adjacent] at he ⊢
  intro t₁ ht₁ t₂ ht₂ ht₁₂ hgap
  have hm₁ := (EventStream.mem_restrict_timestamps a ha e t₁).mp ht₁
  have hm₂ := (EventStream.mem_restrict_timestamps a ha e t₂).mp ht₂
  have h1 := he (t₁ + a) hm₁.2 (t₂ + a) hm₂.2 (by linarith) fun t ht ⟨hgt, hlt⟩ ↦ by
    have ht' : t - (a : ℝ) ∈ (e.restrict a ha).timestamps := by
      rw [EventStream.mem_restrict_timestamps, Set.mem_Icc]
      refine ⟨⟨by linarith [hm₁.1.1], by linarith [hm₂.1.2]⟩, ?_⟩
      simpa [sub_add_cancel] using ht
    exact hgap (t - (a : ℝ)) ht' ⟨by linarith, by linarith⟩
  simpa [EventStream.restrict_val] using h1

/-- The literal un-anchored DDS presheaf from the source text, assigning to duration `ℓ` the
subtype of `(A × S)`-valued streams satisfying `IsDdsValidStream dds`. -/
@[expose] def naiveDdsPresheaf {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    IntPresheaf.{u} where
  obj x := { e : EventStream (A × S) x.unop.length // IsDdsValidStream dds e }
  map f := ↾fun e ↦ ⟨e.1.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop),
    e.2.restrict _ _⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro e
    apply Subtype.ext
    exact EventStream.restrict_zero_self _ e.1
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro e
    apply Subtype.ext
    exact (EventStream.restrict_restrict _ _ _ _ e.1).symm

@[simp]
lemma naiveDdsPresheaf_obj {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (x : IntervalCatᵒᵖ) :
    (naiveDdsPresheaf dds).obj x =
      { e : EventStream (A × S) x.unop.length // IsDdsValidStream dds e } := by
  rfl

@[simp]
lemma naiveDdsPresheaf_map_val {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    {x y : IntervalCatᵒᵖ} (f : x ⟶ y) (e : (naiveDdsPresheaf dds).obj x) :
    ((naiveDdsPresheaf dds).map f e).1 =
      e.1.restrict (IntervalHom.phase f.unop) (IntervalHom.le f.unop) := by
  rfl

/-- Erratum witness: the literal un-anchored DDS presheaf `naiveDdsPresheaf` is not an
`IntCat`-sheaf. On `A = Unit`, `B = Bool`, `S = Bool` with `upd (_, b) = !b`, two compatible
length-`1` sections with events at `0` (`false`) and `1` (`false`) have no gluing on `[0, 2]`.
-/
theorem not_isIntSheaf_naiveDdsPresheaf :
    ∃ (dds : DiscreteDynamicalSystem Unit Bool Bool),
      ¬ IsIntSheaf (naiveDdsPresheaf.{0} dds) := by
  let dds : DiscreteDynamicalSystem Unit Bool Bool := ⟨fun (_, b) ↦ !b, _root_.id⟩
  refine ⟨dds, fun hsh ↦ ?_⟩
  let e₁ : EventStream (Unit × Bool) 1 :=
    EventStream.singleton 0 (Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩) ((), false)
  let e₂ : EventStream (Unit × Bool) 1 :=
    EventStream.singleton 1 (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) ((), false)
  have hv₁ : IsDdsValidStream dds e₁ := by
    rw [isDdsValidStream_iff_adjacent]
    intro t₁ ht₁ t₂ ht₂ ht₁₂ _
    simp only [e₁, EventStream.mem_singleton_timestamps] at ht₁ ht₂
    linarith
  have hv₂ : IsDdsValidStream dds e₂ := by
    rw [isDdsValidStream_iff_adjacent]
    intro t₁ ht₁ t₂ ht₂ ht₁₂ _
    simp only [e₂, EventStream.mem_singleton_timestamps] at ht₁ ht₂
    linarith
  let p₁ : (naiveDdsPresheaf dds).obj (op (IntervalCat.mk 1)) := ⟨e₁, hv₁⟩
  let p₂ : (naiveDdsPresheaf dds).obj (op (IntervalCat.mk 1)) := ⟨e₂, hv₂⟩
  have hcompat : (naiveDdsPresheaf dds).Compatible p₁ p₂ := by
    rw [IntPresheaf.compatible_def]
    apply Subtype.ext
    have hr1 : (e₁.restrict (ℓ' := 0) 1 (by simp)) = EventStream.empty _ 0 := by
      rw [EventStream.eq_empty_iff]
      ext t
      simp only [EventStream.mem_restrict_timestamps, NNReal.coe_zero, Set.Icc_self,
        Set.mem_singleton_iff, NNReal.coe_one, Finset.notMem_empty, iff_false, not_and]
      intro ht0 hm
      simp only [e₁, EventStream.mem_singleton_timestamps] at hm
      linarith
    have hl2 : (e₂.restrict (ℓ' := 0) 0 (by simp)) = EventStream.empty _ 0 := by
      rw [EventStream.eq_empty_iff]
      ext t
      simp only [EventStream.mem_restrict_timestamps, NNReal.coe_zero, Set.Icc_self,
        Set.mem_singleton_iff, add_zero, Finset.notMem_empty, iff_false, not_and]
      intro ht0 hm
      simp only [e₂, EventStream.mem_singleton_timestamps] at hm
      linarith
    exact hr1.trans hl2.symm
  obtain ⟨q, ⟨hql, hqr⟩, _⟩ := hsh.existsUnique_glue hcompat
  have hql' : q.1.restrict (ℓ' := 1) 0 (by simp) = e₁ := congrArg Subtype.val hql
  have hqr' : q.1.restrict (ℓ' := 1) 1 (by simp) = e₂ := congrArg Subtype.val hqr
  have h0r : (0 : ℝ) ∈ (q.1.restrict (ℓ' := 1) 0 (by simp)).timestamps := by
    rw [hql']; simp [e₁]
  have h1r : (1 : ℝ) ∈ (q.1.restrict (ℓ' := 1) 1 (by simp)).timestamps := by
    rw [hqr']; simp [e₂]
  have hq0 : (0 : ℝ) ∈ q.1.timestamps := by
    simpa using ((EventStream.mem_restrict_timestamps 0 (by simp) q.1 0).mp h0r).2
  have hq2 : (2 : ℝ) ∈ q.1.timestamps := by
    have hm := ((EventStream.mem_restrict_timestamps 1 (by simp) q.1 1).mp h1r).2
    norm_num at hm
    exact hm
  have hgap : ∀ t ∈ q.1.timestamps, ¬ ((0 : ℝ) < t ∧ t < 2) := by
    intro t ht ⟨ht0, ht2⟩
    by_cases ht1 : t ≤ 1
    · have htr : t ∈ (q.1.restrict (ℓ' := 1) 0 (by simp)).timestamps := by
        rw [EventStream.mem_restrict_timestamps, Set.mem_Icc]
        exact ⟨⟨ht0.le, ht1⟩, by simpa using ht⟩
      rw [hql'] at htr
      simp only [e₁, EventStream.mem_singleton_timestamps] at htr
      linarith
    · have ht1' : 1 ≤ t := le_of_not_ge ht1
      have htr : t - 1 ∈ (q.1.restrict (ℓ' := 1) 1 (by simp)).timestamps := by
        rw [EventStream.mem_restrict_timestamps, Set.mem_Icc, NNReal.coe_one]
        exact ⟨⟨by linarith, by linarith⟩, by rw [sub_add_cancel]; exact ht⟩
      rw [hqr'] at htr
      simp only [e₂, EventStream.mem_singleton_timestamps] at htr
      linarith
  have hstep := (isDdsValidStream_iff_adjacent dds q.1).mp q.2 0 hq0 2 hq2 (by norm_num) hgap
  have hv0 : (q.1.val 0 hq0).2 = false := by
    have heq0 := eventStream_val_eq_of_eq hql' h0r (by simp [e₁])
    rw [EventStream.restrict_val] at heq0
    have hq0' : q.1.val 0 hq0 = e₁.val 0 (by simp [e₁]) :=
      (q.1.val_congr (by simp)).symm.trans heq0
    simp [e₁, hq0']
  have hv2 : (q.1.val 2 hq2).2 = false := by
    have heq2 := eventStream_val_eq_of_eq hqr' h1r (by simp [e₂])
    rw [EventStream.restrict_val] at heq2
    have hq2' : q.1.val 2 hq2 = e₂.val 1 (by simp [e₂]) :=
      (q.1.val_congr (by norm_num)).symm.trans heq2
    simp [e₂, hq2']
  simp [dds, hv0, hv2] at hstep

end NaiveDdsCounterexample

section FaithfulDdsSheaf

/-- A length-`ℓ` section of the faithful DDS sheaf, storing an entering initial state `init : S`
together with an input event stream `input : EventStream A ℓ`. -/
@[ext]
structure DdsSection (A S : Type u) (ℓ : ℝ≥0) : Type u where
  /-- The state entering `[0, ℓ]` just before `t = 0`. -/
  init : S
  /-- The input event stream over `[0, ℓ]`. -/
  input : EventStream A ℓ

/-- Single-timestamp state update helper for `ddsRunState`: applies `dds.upd` at `t` when
`t ∈ e.timestamps`, and leaves `s` unchanged otherwise. -/
noncomputable def ddsStep {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) {ℓ : ℝ≥0}
    (e : EventStream A ℓ) (s : S) (t : ℝ) : S :=
  if h : t ∈ e.timestamps then dds.upd (e.val t h, s) else s

private lemma ddsStep_of_mem {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) {ℓ : ℝ≥0}
    (e : EventStream A ℓ) (s : S) {t : ℝ} (ht : t ∈ e.timestamps) :
    ddsStep dds e s t = dds.upd (e.val t ht, s) := by
  simp [ddsStep, ht]

/-- Evolves the DDS state from `init` by folding `dds.upd` across all sorted timestamps of `e`
strictly preceding `t`. -/
noncomputable def ddsRunState {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) (t : ℝ) : S :=
  ((e.timestamps.filter (· < t)).sort (· ≤ ·)).foldl (ddsStep dds e) init

/-- Untagged definitional unfolding of `ddsRunState`. -/
lemma ddsRunState_def {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) (t : ℝ) :
    ddsRunState dds init e t =
      ((e.timestamps.filter (· < t)).sort (· ≤ ·)).foldl (ddsStep dds e) init := by
  rfl

/-- For `t ≤ 0`, no timestamp of `e` precedes `t`, so `ddsRunState dds init e t = init`. -/
@[simp]
lemma ddsRunState_of_le_zero {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) {t : ℝ} (ht : t ≤ 0) :
    ddsRunState dds init e t = init := by
  have hempty : e.timestamps.filter (· < t) = ∅ := by
    ext x
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx
    linarith [e.zero_le_of_mem hx]
  rw [ddsRunState_def, hempty, Finset.sort_empty, List.foldl_nil]

lemma ddsRunState_zero {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) : ddsRunState dds init e 0 = init :=
  ddsRunState_of_le_zero dds init e le_rfl

private lemma foldl_ddsStep_restrict_shift {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (e : EventStream A ℓ) (L : List ℝ)
    (hL : ∀ t ∈ L, t ∈ (e.restrict a ha).timestamps) (s : S) :
    L.foldl (ddsStep dds (e.restrict a ha)) s =
      (L.map (· + (a : ℝ))).foldl (ddsStep dds e) s := by
  induction L generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons]
    have hx : x ∈ (e.restrict a ha).timestamps := hL x List.mem_cons_self
    have hxa : x + (a : ℝ) ∈ e.timestamps :=
      ((EventStream.mem_restrict_timestamps a ha e x).mp hx).2
    rw [ddsStep_of_mem dds (e.restrict a ha) s hx, EventStream.restrict_val,
      ddsStep_of_mem dds e s hxa]
    exact ih (fun t ht ↦ hL t (List.mem_cons_of_mem x ht)) _

private lemma sort_filter_split {T : Finset ℝ} {a b : ℝ} (hab : a ≤ b) :
    (T.filter (· < b)).sort (· ≤ ·) =
      (T.filter (· < a)).sort (· ≤ ·) ++ (T.filter (fun t ↦ a ≤ t ∧ t < b)).sort (· ≤ ·) := by
  let L₁ := (T.filter (· < a)).sort (· ≤ ·)
  let L₂ := (T.filter (fun t ↦ a ≤ t ∧ t < b)).sort (· ≤ ·)
  have hnodup : (L₁ ++ L₂).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
    intro x hx₁ y hy₂ heq
    have h1 : x < a := (Finset.mem_filter.mp ((T.filter _).mem_sort (· ≤ ·) |>.mp hx₁)).2
    have h2 : a ≤ y := (Finset.mem_filter.mp ((T.filter _).mem_sort (· ≤ ·) |>.mp hy₂)).2.1
    linarith
  have hpair : (L₁ ++ L₂).Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro x hx₁ y hy₂
    have h1 : x < a := (Finset.mem_filter.mp ((T.filter _).mem_sort (· ≤ ·) |>.mp hx₁)).2
    have h2 : a ≤ y := (Finset.mem_filter.mp ((T.filter _).mem_sort (· ≤ ·) |>.mp hy₂)).2.1
    linarith
  have hfin : (L₁ ++ L₂).toFinset = T.filter (· < b) := by
    ext x
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, Finset.mem_sort,
      Finset.mem_filter, L₁, L₂]
    constructor
    · rintro (⟨hxT, hxa⟩ | ⟨hxT, _, hxb⟩)
      · exact ⟨hxT, lt_of_lt_of_le hxa hab⟩
      · exact ⟨hxT, hxb⟩
    · rintro ⟨hxT, hxb⟩
      rcases lt_or_ge x a with hxa | hax
      · exact Or.inl ⟨hxT, hxa⟩
      · exact Or.inr ⟨hxT, hax, hxb⟩
  have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rw [hfin] at hsort
  exact hsort

/-- Semigroup property of `ddsRunState` under phase-shifted restriction: for `0 ≤ t' ≤ ℓ'`,
evolving from the state at `a` along `e.restrict a ha` up to `t'` equals evolving from `init`
along `e` up to `a + t'`. -/
lemma ddsRunState_restrict {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (e : EventStream A ℓ)
    {t' : ℝ} (ht'0 : 0 ≤ t') (ht'ℓ : t' ≤ (ℓ' : ℝ)) :
    ddsRunState dds (ddsRunState dds init e (a : ℝ)) (e.restrict a ha) t' =
      ddsRunState dds init e ((a : ℝ) + t') := by
  let f : ℝ ↪ ℝ := ⟨(· + (a : ℝ)), fun _ _ h ↦ add_right_cancel h⟩
  have hf (x : ℝ) : f x = x + (a : ℝ) := rfl
  have hf_map : ((e.restrict a ha).timestamps.filter (· < t')).map f =
      e.timestamps.filter (fun t ↦ (a : ℝ) ≤ t ∧ t < (a : ℝ) + t') := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, EventStream.mem_restrict_timestamps,
      Set.mem_Icc]
    constructor
    · rintro ⟨u, ⟨⟨⟨hu0, _⟩, hua⟩, hut'⟩, rfl⟩
      rw [hf]
      exact ⟨hua, by linarith, by linarith⟩
    · rintro ⟨hyT, hay, hyb⟩
      refine ⟨y - (a : ℝ),
        ⟨⟨⟨by linarith, by linarith⟩, by simpa [sub_add_cancel] using hyT⟩, by linarith⟩, ?_⟩
      rw [hf]
      ring
  have hsort_map :
      (((e.restrict a ha).timestamps.filter (· < t')).sort (· ≤ ·)).map (· + (a : ℝ)) =
        (e.timestamps.filter (fun t ↦ (a : ℝ) ≤ t ∧ t < (a : ℝ) + t')).sort (· ≤ ·) := by
    change (((e.restrict a ha).timestamps.filter (· < t')).sort (· ≤ ·)).map f = _
    rw [← hf_map]
    exact Finset.map_sort f _ (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ ↦ by simp only [hf]; constructor <;> intro h <;> linarith)
  have hfold :
      ddsRunState dds (ddsRunState dds init e (a : ℝ)) (e.restrict a ha) t' =
        ((e.timestamps.filter (fun t ↦ (a : ℝ) ≤ t ∧ t < (a : ℝ) + t')).sort (· ≤ ·)).foldl
          (ddsStep dds e) (ddsRunState dds init e (a : ℝ)) := by
    rw [ddsRunState_def, ← hsort_map]
    exact foldl_ddsStep_restrict_shift dds a ha e _
      (fun t ht ↦ (Finset.mem_filter.mp (((e.restrict a ha).timestamps.filter _).mem_sort _
        |>.mp ht)).1) _
  rw [hfold, ddsRunState_def, ddsRunState_def, ← List.foldl_append,
    ← sort_filter_split (by linarith : (a : ℝ) ≤ (a : ℝ) + t')]

/-- On `[0, ℓ]`, `ddsRunState` along a glued stream `e₁.glue e₂ hcompat` coincides with
`ddsRunState` along `e₁`. -/
lemma ddsRunState_glue_left {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ ℓ' : ℝ≥0} (e₁ : EventStream A ℓ) (e₂ : EventStream A ℓ')
    (hcompat : (eventPresheaf A).Compatible e₁ e₂) {t : ℝ} (ht : t ≤ (ℓ : ℝ)) :
    ddsRunState dds init (e₁.glue e₂ hcompat) t = ddsRunState dds init e₁ t := by
  have hfilt : (e₁.glue e₂ hcompat).timestamps.filter (· < t) = e₁.timestamps.filter (· < t) := by
    ext x
    simp only [Finset.mem_filter, EventStream.mem_glue_timestamps]
    constructor
    · rintro ⟨hx₁ | hx₂, hxt⟩
      · exact ⟨hx₁, hxt⟩
      · linarith [(e₂.zero_le_of_mem hx₂)]
    · rintro ⟨hx₁, hxt⟩
      exact ⟨Or.inl hx₁, hxt⟩
  rw [ddsRunState_def, ddsRunState_def, hfilt]
  suffices h : ∀ (L : List ℝ) (hL : ∀ x ∈ L, x ∈ e₁.timestamps) (s : S),
      L.foldl (ddsStep dds (e₁.glue e₂ hcompat)) s = L.foldl (ddsStep dds e₁) s by
    exact h _ (fun x hx ↦ (Finset.mem_filter.mp ((e₁.timestamps.filter _).mem_sort _ |>.mp hx)).1)
      init
  intro L hL s
  induction L generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx₁ : x ∈ e₁.timestamps := hL x List.mem_cons_self
    have hxg : x ∈ (e₁.glue e₂ hcompat).timestamps :=
      (EventStream.mem_glue_timestamps e₁ e₂ hcompat x).mpr (Or.inl hx₁)
    rw [ddsStep_of_mem dds (e₁.glue e₂ hcompat) s hxg,
      EventStream.glue_val_left e₁ e₂ hcompat hx₁, ddsStep_of_mem dds e₁ s hx₁]
    exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) _

/-- Consecutive sorted timestamps `t₁ = L[i]`, `t₂ = L[i + 1]` satisfy the DDS transition law
`ddsRunState dds init e t₂ = dds.upd (e.val t₁ _, ddsRunState dds init e t₁)`. -/
theorem ddsRunState_succ {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (init : S)
    {ℓ : ℝ≥0} (e : EventStream A ℓ) (i : ℕ)
    (h1 : i < (e.timestamps.sort (· ≤ ·)).length)
    (h2 : i + 1 < (e.timestamps.sort (· ≤ ·)).length) :
    let L := e.timestamps.sort (· ≤ ·)
    let hm1 : L[i] ∈ e.timestamps := (e.timestamps.mem_sort (· ≤ ·)).mp (List.getElem_mem h1)
    ddsRunState dds init e L[i + 1] =
      dds.upd (e.val L[i] hm1, ddsRunState dds init e L[i]) := by
  intro L hm1
  have hlt : L[i] < L[i + 1] := sort_strictMono_getElem h1 h2 (by omega)
  let T₁ := e.timestamps.filter (· < L[i])
  let T₂ := e.timestamps.filter (· < L[i + 1])
  have hsplit : T₂.sort (· ≤ ·) = T₁.sort (· ≤ ·) ++ [L[i]] := by
    have hnodup : (T₁.sort (· ≤ ·) ++ [L[i]]).Nodup := by
      refine List.nodup_append.mpr ⟨Finset.sort_nodup _ _, List.nodup_singleton _, ?_⟩
      intro x hx₁ y hy₂
      rw [List.mem_singleton] at hy₂
      subst hy₂
      have hxlt := (Finset.mem_filter.mp ((T₁.mem_sort (· ≤ ·)).mp hx₁)).2
      exact ne_of_lt hxlt
    have hpair : (T₁.sort (· ≤ ·) ++ [L[i]]).Pairwise (· ≤ ·) := by
      refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, ?_⟩
      intro x hx₁ y hy₂
      rw [List.mem_singleton] at hy₂
      subst hy₂
      exact ((Finset.mem_filter.mp ((T₁.mem_sort (· ≤ ·)).mp hx₁)).2).le
    have hfin : (T₁.sort (· ≤ ·) ++ [L[i]]).toFinset = T₂ := by
      ext x
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_union, List.mem_toFinset, Finset.mem_sort, Finset.mem_singleton,
        Finset.mem_filter, T₁, T₂]
      constructor
      · rintro (⟨hxT, hxi⟩ | rfl)
        · exact ⟨hxT, lt_trans hxi hlt⟩
        · exact ⟨hm1, hlt⟩
      · rintro ⟨hxT, hxi1⟩
        rcases lt_trichotomy x L[i] with hlt' | rfl | hgt'
        · exact Or.inl ⟨hxT, hlt'⟩
        · exact Or.inr rfl
        · exfalso
          obtain ⟨k, hk, hk_eq⟩ :=
            List.mem_iff_getElem.mp ((e.timestamps.mem_sort (· ≤ ·)).mpr hxT)
          have hki : i < k := sort_idx_lt_of_lt h1 hk (hk_eq.symm ▸ hgt')
          have hki1 : k < i + 1 := sort_idx_lt_of_lt hk h2 (hk_eq.symm ▸ hxi1)
          omega
    have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
    rw [hfin] at hsort
    exact hsort
  rw [ddsRunState_def, ddsRunState_def]
  change (T₂.sort (· ≤ ·)).foldl (ddsStep dds e) init =
    dds.upd (e.val L[i] hm1, (T₁.sort (· ≤ ·)).foldl (ddsStep dds e) init)
  rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_nil, ddsStep_of_mem dds e _ hm1]

/-- Phase-shifted restriction of a `DdsSection A S ℓ` along `Ph_a : ⟨ℓ'⟩ ⟶ ⟨ℓ⟩`. -/
@[expose] noncomputable def ddsRestrict {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (d : DdsSection A S ℓ) : DdsSection A S ℓ' where
  init := ddsRunState dds d.init d.input (a : ℝ)
  input := d.input.restrict a ha

@[simp]
lemma ddsRestrict_init {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) {ℓ ℓ' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (d : DdsSection A S ℓ) :
    (ddsRestrict dds a ha d).init = ddsRunState dds d.init d.input (a : ℝ) := by
  rfl

@[simp]
lemma ddsRestrict_input {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) {ℓ ℓ' : ℝ≥0}
    (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (d : DdsSection A S ℓ) :
    (ddsRestrict dds a ha d).input = d.input.restrict a ha := by
  rfl

/-- The faithful `IntCat`-presheaf of a DDS, assigning `DdsSection A S ℓ` to duration `ℓ`. -/
@[expose] noncomputable def ddsPresheaf {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    IntPresheaf.{u} where
  obj x := DdsSection A S x.unop.length
  map f := ↾fun d ↦ ddsRestrict dds (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro d
    apply DdsSection.ext
    · simp
    · exact EventStream.restrict_zero_self _ d.input
  map_comp {x y z} f g := by
    apply ConcreteCategory.hom_ext
    intro d
    apply DdsSection.ext
    · have hres := ddsRunState_restrict dds d.init (IntervalHom.phase f.unop)
        (IntervalHom.le f.unop) d.input (IntervalHom.phase g.unop).coe_nonneg (by
          have hle : (IntervalHom.phase g.unop : ℝ) + (z.unop.length : ℝ) ≤
              (y.unop.length : ℝ) := by
            exact_mod_cast IntervalHom.le g.unop
          linarith [z.unop.length.coe_nonneg])
      simpa [ddsRestrict, add_comm] using hres.symm
    · exact (EventStream.restrict_restrict _ _ _ _ d.input).symm

@[simp]
lemma ddsPresheaf_obj {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) (x : IntervalCatᵒᵖ) :
    (ddsPresheaf dds).obj x = DdsSection A S x.unop.length := by
  rfl

@[simp]
lemma ddsPresheaf_map_apply {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    {x y : IntervalCatᵒᵖ} (f : x ⟶ y) (d : DdsSection A S x.unop.length) :
    (ddsPresheaf dds).map f d =
      ddsRestrict dds (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d := by
  rfl

/-- The faithful DDS presheaf `ddsPresheaf dds` satisfies the `IntCat`-sheaf gluing property. -/
instance instIsIntSheafDdsPresheaf {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    IsIntSheaf (ddsPresheaf dds) where
  existsUnique_glue {ℓ ℓ' p₁ p₂} hcompat := by
    let p₁' : DdsSection A S ℓ := p₁
    let p₂' : DdsSection A S ℓ' := p₂
    have hcompat_sec :
        ddsRestrict dds ℓ (le_of_eq (add_zero ℓ)) p₁' =
          ddsRestrict dds 0 (by simp) p₂' := hcompat
    have hinit : ddsRunState dds p₁'.init p₁'.input (ℓ : ℝ) = p₂'.init := by
      simpa [ddsRestrict] using congrArg DdsSection.init hcompat_sec
    have hcompE : (eventPresheaf A).Compatible p₁'.input p₂'.input :=
      (eventPresheaf_map_apply A (IntervalHom.rightEnd ℓ).op p₁'.input).trans
        ((congrArg DdsSection.input hcompat_sec).trans
          (eventPresheaf_map_apply A (IntervalHom.leftEnd ℓ').op p₂'.input).symm)
    let q : DdsSection A S (ℓ + ℓ') := ⟨p₁'.init, p₁'.input.glue p₂'.input hcompE⟩
    refine ⟨q, ⟨?_, ?_⟩, fun q' ⟨hq'l, hq'r⟩ ↦ ?_⟩
    · change ddsRestrict dds 0 (by simp) q = p₁'
      apply DdsSection.ext <;> simp [q]
    · change ddsRestrict dds ℓ (by simp) q = p₂'
      apply DdsSection.ext
      · simp only [ddsRestrict_init]
        exact (ddsRunState_glue_left dds p₁'.init p₁'.input p₂'.input hcompE le_rfl).trans hinit
      · simp [q]
    · let q'' : DdsSection A S (ℓ + ℓ') := q'
      have hq'l_sec : ddsRestrict dds 0 (by simp) q'' = p₁' := hq'l
      have hq'r_sec : ddsRestrict dds ℓ (by simp) q'' = p₂' := hq'r
      have hinit' : q''.init = p₁'.init := by
        simpa [ddsRestrict] using congrArg DdsSection.init hq'l_sec
      have hinp_l :
          (eventSheaf A).obj.map (IntervalHom.leftIncl ℓ ℓ').op q''.input = p₁'.input :=
        (eventPresheaf_map_apply A (IntervalHom.leftIncl ℓ ℓ').op q''.input).trans
          (congrArg DdsSection.input hq'l_sec)
      have hinp_r :
          (eventSheaf A).obj.map (IntervalHom.rightIncl ℓ ℓ').op q''.input = p₂'.input :=
        (eventPresheaf_map_apply A (IntervalHom.rightIncl ℓ ℓ').op q''.input).trans
          (congrArg DdsSection.input hq'r_sec)
      have hglue_eq : p₁'.input.glue p₂'.input hcompE = (eventSheaf A).glue hcompE :=
        (eventSheaf A).glue_unique hcompE
          ((eventPresheaf_map_apply A _ _).trans
            (p₁'.input.glue_restrict_left p₂'.input hcompE))
          ((eventPresheaf_map_apply A _ _).trans
            (p₁'.input.glue_restrict_right p₂'.input hcompE))
      have he' : q''.input = p₁'.input.glue p₂'.input hcompE :=
        ((eventSheaf A).glue_unique hcompE hinp_l hinp_r).trans hglue_eq.symm
      exact DdsSection.ext hinit' he'

/-- The faithful `IntCat`-sheaf $\mathsf{DDS}$ associated to `dds`. -/
@[expose] noncomputable def ddsSheaf {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    IntSheaf.{u} :=
  IntSheaf.mk (ddsPresheaf dds)

@[simp]
lemma ddsSheaf_obj_obj {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (x : IntervalCatᵒᵖ) :
    (ddsSheaf dds).obj.obj x = DdsSection A S x.unop.length := rfl

/-- The internal state stream produced at each input timestamp of `(init, e)`. -/
noncomputable def ddsStateStream {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (init : S) {ℓ : ℝ≥0} (e : EventStream A ℓ) : EventStream S ℓ where
  timestamps := e.timestamps
  timestamps_mem := e.timestamps_mem
  val t _ := ddsRunState dds init e t

@[simp]
lemma ddsStateStream_timestamps {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (init : S) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    (ddsStateStream dds init e).timestamps = e.timestamps := by rfl

@[simp]
lemma ddsStateStream_val {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (init : S) {ℓ : ℝ≥0} (e : EventStream A ℓ) (t : ℝ)
    (ht : t ∈ (ddsStateStream dds init e).timestamps) :
    (ddsStateStream dds init e).val t ht = ddsRunState dds init e t := by rfl

/-- Compatibility witness: pairing `e` with `ddsStateStream dds init e` satisfies the consecutive
sorted-timestamp transition equation `s_{i+1} = dds.upd (a_i, s_i)`. -/
theorem ddsStateStream_isDdsValid {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (init : S) {ℓ : ℝ≥0} (e : EventStream A ℓ) :
    IsDdsValidStream dds
      ({ timestamps := e.timestamps
         timestamps_mem := e.timestamps_mem
         val := fun t ht ↦ (e.val t ht, ddsRunState dds init e t) } : EventStream (A × S) ℓ) := by
  intro i h1 h2
  exact ddsRunState_succ dds init e i h1 h2

private lemma ddsStateStream_restrict {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (init : S) {ℓ ℓ' : ℝ≥0} (a : ℝ≥0) (ha : a + ℓ' ≤ ℓ) (e : EventStream A ℓ) :
    ddsStateStream dds (ddsRunState dds init e (a : ℝ)) (e.restrict a ha) =
      (ddsStateStream dds init e).restrict a ha := by
  ext t h₁ h₂
  · simp [ddsStateStream_timestamps, EventStream.mem_restrict_timestamps]
  · have ht : t ∈ (e.restrict a ha).timestamps := h₁
    have hIcc := ((EventStream.mem_restrict_timestamps a ha e t).mp ht).1
    rw [ddsStateStream_val, EventStream.restrict_val, ddsStateStream_val,
      ddsRunState_restrict dds init a ha e hIcc.1 hIcc.2, add_comm]

/-- The Moore-style $(A, B)$-event-based system associated to a discrete dynamical system `dds`:
`fin(init, e) = e` and `fout(init, e)` reads out `dds.rdt` on the pre-event state
`ddsRunState dds init e t` at each timestamp `t ∈ e.timestamps`. -/
@[expose] noncomputable def ddsMachine {A B S : Type u}
    (dds : DiscreteDynamicalSystem A B S) : EventSystem A B where
  apex := ddsSheaf dds
  fin := IntSheaf.homMk
    { app := fun _ ↦ ↾DdsSection.input
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro d
        let d' : DdsSection A S _ := d
        exact (ddsRestrict_input dds (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d').trans
          (eventPresheaf_map_apply A f d'.input).symm }
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun (d : DdsSection A S _) ↦
        (ddsStateStream dds d.init d.input).map dds.rdt
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro d
        let d' : DdsSection A S _ := d
        exact (congrArg (EventStream.map dds.rdt) (ddsStateStream_restrict dds d'.init
            (IntervalHom.phase f.unop) (IntervalHom.le f.unop) d'.input)).trans
          ((EventStream.map_restrict dds.rdt (IntervalHom.phase f.unop)
              (IntervalHom.le f.unop) (ddsStateStream dds d'.init d'.input)).trans
            (eventPresheaf_map_apply B f _).symm) }

/-- The Mealy-style $(A, B)$-event-based system associated to `dds`, whose output at timestamp `t`
reads out the updated state `dds.rdt (dds.upd (e.val t ht, ddsRunState dds init e t))`. -/
@[expose] noncomputable def ddsMealyMachine {A B S : Type u}
    (dds : DiscreteDynamicalSystem A B S) : EventSystem A B where
  apex := ddsSheaf dds
  fin := (ddsMachine dds).fin
  fout := IntSheaf.homMk
    { app := fun _ ↦ ↾fun (d : DdsSection A S _) ↦
        { timestamps := d.input.timestamps
          timestamps_mem := d.input.timestamps_mem
          val := fun t ht ↦
            dds.rdt (dds.upd (d.input.val t ht, ddsRunState dds d.init d.input t)) }
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro d
        let d' : DdsSection A S _ := d
        let a := IntervalHom.phase f.unop
        let ha := IntervalHom.le f.unop
        have h :
            ({ timestamps := (d'.input.restrict a ha).timestamps
               timestamps_mem := (d'.input.restrict a ha).timestamps_mem
               val := fun t ht ↦
                 dds.rdt (dds.upd ((d'.input.restrict a ha).val t ht,
                   ddsRunState dds (ddsRunState dds d'.init d'.input (a : ℝ))
                     (d'.input.restrict a ha) t)) } : EventStream B _) =
              ({ timestamps := d'.input.timestamps
                 timestamps_mem := d'.input.timestamps_mem
                 val := fun t ht ↦
                   dds.rdt (dds.upd (d'.input.val t ht,
                     ddsRunState dds d'.init d'.input t)) } :
                EventStream B _).restrict a ha := by
          ext t h₁ h₂
          · simp [EventStream.mem_restrict_timestamps]
          · have ht : t ∈ (d'.input.restrict a ha).timestamps := h₁
            have hIcc := ((EventStream.mem_restrict_timestamps a ha d'.input t).mp ht).1
            simp only [EventStream.restrict_val]
            rw [ddsRunState_restrict dds d'.init a ha d'.input hIcc.1 hIcc.2, add_comm (a : ℝ) t]
        exact h.trans (eventPresheaf_map_apply B f _).symm }

@[simp]
lemma ddsMachine_fin_app {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (x : IntervalCatᵒᵖ) (d : DdsSection A S x.unop.length) :
    (ddsMachine dds).fin.hom.app x d = d.input := rfl

@[simp]
lemma ddsMachine_fout_app {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (x : IntervalCatᵒᵖ) (d : DdsSection A S x.unop.length) :
    (ddsMachine dds).fout.hom.app x d = (ddsStateStream dds d.init d.input).map dds.rdt := rfl

@[simp]
lemma ddsMealyMachine_fin_app {A B S : Type u} (dds : DiscreteDynamicalSystem A B S)
    (x : IntervalCatᵒᵖ) (d : DdsSection A S x.unop.length) :
    (ddsMealyMachine dds).fin.hom.app x d = d.input := rfl

/-- Every DDS machine `ddsMachine dds` is input-total. -/
theorem ddsMachine_isInputTotal {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    (ddsMachine dds).IsInputTotal := by
  rw [Machine.isInputTotal_iff, isTotalMorph_iff_forall_length]
  intro ℓ ε s a' ha'
  let s' : DdsSection A S ℓ := s
  let a'' : EventStream A (ℓ + ε) := a'
  let q : DdsSection A S (ℓ + ε) := ⟨s'.init, a''⟩
  refine ⟨q, ?_, rfl⟩
  change ddsRestrict dds (ℓ' := ℓ) 0 (by simp) q = s'
  apply DdsSection.ext
  · simp [q]
  · have ha'' : (eventSheaf A).obj.map (IntervalHom.leftIncl ℓ ε).op a'' = s'.input := ha'
    rw [ddsRestrict_input]
    exact (eventPresheaf_map_apply A (IntervalHom.leftIncl ℓ ε).op a'').symm.trans ha''

/-- Every DDS machine `ddsMachine dds` is input-deterministic. -/
theorem ddsMachine_isInputDeterministic {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    (ddsMachine dds).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff, isDeterministicMorph_iff_forall_length]
  intro ℓ ε s₁ s₂ hl hr
  let s₁' : DdsSection A S (ℓ + ε) := s₁
  let s₂' : DdsSection A S (ℓ + ε) := s₂
  have hl' : ddsRestrict dds (ℓ' := ℓ) 0 (by simp) s₁' =
      ddsRestrict dds (ℓ' := ℓ) 0 (by simp) s₂' := hl
  have hinit : s₁'.init = s₂'.init := by
    simpa [ddsRestrict] using congrArg DdsSection.init hl'
  have hinput : s₁'.input = s₂'.input := hr
  change s₁' = s₂'
  exact DdsSection.ext hinit hinput

/-- Every Mealy DDS machine `ddsMealyMachine dds` is input-total. -/
theorem ddsMealyMachine_isInputTotal {A B S : Type u} (dds : DiscreteDynamicalSystem A B S) :
    (ddsMealyMachine dds).IsInputTotal := by
  rw [Machine.isInputTotal_iff]
  exact (Machine.isInputTotal_iff (ddsMachine dds)).mp (ddsMachine_isInputTotal dds)

/-- Every Mealy DDS machine `ddsMealyMachine dds` is input-deterministic. -/
theorem ddsMealyMachine_isInputDeterministic {A B S : Type u}
    (dds : DiscreteDynamicalSystem A B S) :
    (ddsMealyMachine dds).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff]
  exact (Machine.isInputDeterministic_iff (ddsMachine dds)).mp
    (ddsMachine_isInputDeterministic dds)

end FaithfulDdsSheaf

end DiscreteDynamicalSystems

/-! ### 3. Filter for Event-Based Systems -/

section EventFilter

universe u

/-- Partial selection map sending `a : A` to `some ⟨a, ha⟩` when `a ∈ A'` and `none` otherwise. -/
noncomputable def filterOption (A : Type u) (A' : Set A) (a : A) :
    Option { x : A // x ∈ A' } :=
  have := Classical.propDecidable (a ∈ A')
  if ha : a ∈ A' then some ⟨a, ha⟩ else none

/-- Natural morphism `eventSheaf A ⟶ eventSheaf { x : A // x ∈ A' }` retaining precisely those
events whose values lie in `A'`. -/
noncomputable def filterMorph (A : Type u) (A' : Set A) :
    eventSheaf A ⟶ eventSheaf { x : A // x ∈ A' } :=
  IntSheaf.homMk
    { app := fun _ ↦ ↾(EventStream.filterMap (filterOption A A'))
      naturality := fun _ _ f ↦ by
        apply ConcreteCategory.hom_ext
        intro e
        let e' : EventStream A _ := e
        exact (congrArg (EventStream.filterMap (filterOption A A'))
            (eventPresheaf_map_apply A f e')).trans
          ((EventStream.restrict_filterMap (filterOption A A')
              (IntervalHom.phase f.unop) (IntervalHom.le f.unop) e').symm.trans
            (eventPresheaf_map_apply { x : A // x ∈ A' } f _).symm) }

@[simp]
lemma filterMorph_app (A : Type u) (A' : Set A) (x : IntervalCatᵒᵖ)
    (e : EventStream A x.unop.length) :
    (filterMorph A A').hom.app x e = e.filterMap (filterOption A A') := by rfl

lemma mem_filterMorph_timestamps (A : Type u) (A' : Set A) {ℓ : ℝ≥0} (e : EventStream A ℓ)
    (t : ℝ) :
    t ∈ ((filterMorph A A').hom.app (op (IntervalCat.mk ℓ)) e).timestamps ↔
      ∃ ht : t ∈ e.timestamps, e.val t ht ∈ A' := by
  rw [filterMorph_app, EventStream.mem_filterMap_timestamps]
  refine exists_congr fun ht ↦ ?_
  classical
  by_cases ha : e.val t ht ∈ A' <;> simp [filterOption, ha]

lemma filterMorph_val_coe (A : Type u) (A' : Set A) {ℓ : ℝ≥0} (e : EventStream A ℓ)
    {t : ℝ} (ht' : t ∈ ((filterMorph A A').hom.app (op (IntervalCat.mk ℓ)) e).timestamps)
    (ht : t ∈ e.timestamps) :
    (((filterMorph A A').hom.app (op (IntervalCat.mk ℓ)) e).val t ht' : A) = e.val t ht := by
  have ht'' : t ∈ (e.filterMap (filterOption A A')).timestamps := ht'
  obtain ⟨ht0, hsome⟩ := EventStream.some_filterMap_val (filterOption A A') e ht''
  dsimp only [filterOption] at hsome
  split_ifs at hsome with hmem
  simp only [Option.some.injEq] at hsome
  exact (congrArg Subtype.val hsome.symm).trans
    (congrArg (fun h ↦ e.val t h) (Subsingleton.elim ht0 ht))

/-- The $(A, A')$-filter event-based system with apex `eventSheaf A`,
input `𝟙 (eventSheaf A)`, and output `filterMorph A A'`. -/
@[expose] noncomputable def filterSystem (A : Type u) (A' : Set A) :
    EventSystem A { x : A // x ∈ A' } where
  apex := eventSheaf A
  fin := 𝟙 (eventSheaf A)
  fout := filterMorph A A'

@[simp]
lemma filterSystem_apex (A : Type u) (A' : Set A) :
    (filterSystem A A').apex = eventSheaf A := by
  rfl

@[simp]
lemma filterSystem_fin (A : Type u) (A' : Set A) :
    (filterSystem A A').fin = 𝟙 (eventSheaf A) := by
  rfl

@[simp]
lemma filterSystem_fout (A : Type u) (A' : Set A) :
    (filterSystem A A').fout = filterMorph A A' := by
  rfl

/-- Every filter event-based system is input-total. -/
theorem filterSystem_isInputTotal (A : Type u) (A' : Set A) :
    (filterSystem A A').IsInputTotal := by
  rw [Machine.isInputTotal_iff]
  exact isTotalMorph_id (eventSheaf A)

/-- Every filter event-based system is input-deterministic. -/
theorem filterSystem_isInputDeterministic (A : Type u) (A' : Set A) :
    (filterSystem A A').IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff]
  exact isDeterministicMorph_id (eventSheaf A)

end EventFilter

/-! ### 4. Operations on Event-Based Systems and Causality Preservation -/

section EventSystemOperations

universe u

namespace EventSystem

/-- Series composition of event-based systems via pullback. -/
@[expose] noncomputable def comp {A B C : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem B C) :
    EventSystem A C :=
  Machine.comp P₁ P₂

lemma comp_def {A B C : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem B C) :
    P₁.comp P₂ = Machine.comp P₁ P₂ := by
  rfl

@[simp]
lemma comp_apex {A B C : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem B C) :
    (P₁.comp P₂).apex = IntSheaf.pullbackSheaf P₁.fout P₂.fin := by
  rfl

@[simp]
lemma comp_fin {A B C : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem B C) :
    (P₁.comp P₂).fin = IntSheaf.pullbackSheafFst P₁.fout P₂.fin ≫ P₁.fin := by
  rfl

@[simp]
lemma comp_fout {A B C : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem B C) :
    (P₁.comp P₂).fout = IntSheaf.pullbackSheafSnd P₁.fout P₂.fin ≫ P₂.fout := by
  rfl

/-- Series composition of event-based systems preserves input-totality. -/
theorem comp_isInputTotal {A B C : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem B C}
    (h₁ : P₁.IsInputTotal) (h₂ : P₂.IsInputTotal) : (P₁.comp P₂).IsInputTotal :=
  Machine.IsInputTotal.comp h₁ h₂

/-- Series composition of event-based systems preserves input-determinism. -/
theorem comp_isInputDeterministic {A B C : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem B C}
    (h₁ : P₁.IsInputDeterministic) (h₂ : P₂.IsInputDeterministic) :
    (P₁.comp P₂).IsInputDeterministic :=
  Machine.IsInputDeterministic.comp h₁ h₂

/-- Series composition of event-based systems inherits $\varepsilon$-inertiality from the right
factor. -/
theorem comp_isEpsInertial_of_right {A B C : Type u} (P₁ : EventSystem A B)
    {P₂ : EventSystem B C} {ε : ℝ≥0} (h₂ : P₂.IsEpsInertial ε) :
    (P₁.comp P₂).IsEpsInertial ε :=
  Machine.comp_isEpsInertial_of_right P₁ h₂

/-- Series composition of event-based systems inherits inertiality from the right factor. -/
theorem comp_isInertial_of_right {A B C : Type u} (P₁ : EventSystem A B)
    {P₂ : EventSystem B C} (h₂ : P₂.IsInertial) : (P₁.comp P₂).IsInertial :=
  Machine.comp_isInertial_of_right P₁ h₂

/-- Series composition preserves `Machine.IsTotal`. -/
theorem comp_isTotal {A B C : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem B C}
    (h₁ : P₁.IsTotal) (h₂ : P₂.IsTotal) : (P₁.comp P₂).IsTotal :=
  Machine.IsTotal.comp h₁ h₂

/-- Series composition preserves `Machine.IsDeterministic`. -/
theorem comp_isDeterministic {A B C : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem B C}
    (h₁ : P₁.IsDeterministic) (h₂ : P₂.IsDeterministic) :
    (P₁.comp P₂).IsDeterministic :=
  Machine.IsDeterministic.comp h₁ h₂

/-- Parallel tensor product of event-based systems, transporting
`Machine.prod P₁ P₂` to `(EventProd A C, EventProd B D)` along `eventMuIso`. -/
@[expose] noncomputable def tensor {A B C D : Type u}
    (P₁ : EventSystem A B) (P₂ : EventSystem C D) :
    EventSystem (EventProd A C) (EventProd B D) where
  apex := P₁.apex ⊗ P₂.apex
  fin := (P₁.fin ⊗ₘ P₂.fin) ≫ (eventMuIso A C).hom
  fout := (P₁.fout ⊗ₘ P₂.fout) ≫ (eventMuIso B D).hom

lemma tensor_def {A B C D : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem C D) :
    P₁.tensor P₂ =
      ⟨P₁.apex ⊗ P₂.apex, (P₁.fin ⊗ₘ P₂.fin) ≫ (eventMuIso A C).hom,
        (P₁.fout ⊗ₘ P₂.fout) ≫ (eventMuIso B D).hom⟩ := by
  rfl

@[simp]
lemma tensor_apex {A B C D : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem C D) :
    (P₁.tensor P₂).apex = (P₁.apex ⊗ P₂.apex) := by
  rfl

@[simp]
lemma tensor_fin {A B C D : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem C D) :
    (P₁.tensor P₂).fin = (P₁.fin ⊗ₘ P₂.fin) ≫ (eventMuIso A C).hom := by
  rfl

@[simp]
lemma tensor_fout {A B C D : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem C D) :
    (P₁.tensor P₂).fout = (P₁.fout ⊗ₘ P₂.fout) ≫ (eventMuIso B D).hom := by
  rfl

lemma tensor_fin_app {A B C D : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem C D)
    (x : IntervalCatᵒᵖ) (c : P₁.apex.obj.obj x × P₂.apex.obj.obj x) :
    (P₁.tensor P₂).fin.hom.app x c =
      (P₁.fin.hom.app x c.1).merge (P₂.fin.hom.app x c.2) := by
  rfl

lemma tensor_fout_app {A B C D : Type u} (P₁ : EventSystem A B) (P₂ : EventSystem C D)
    (x : IntervalCatᵒᵖ) (c : P₁.apex.obj.obj x × P₂.apex.obj.obj x) :
    (P₁.tensor P₂).fout.hom.app x c =
      (P₁.fout.hom.app x c.1).merge (P₂.fout.hom.app x c.2) := by
  rfl

/-- Consistent behaviors of `P₁.tensor P₂` on a merged input `e` split into independent consistent
behaviors for `e.fstProd` and `e.sndProd`. -/
theorem tensor_consistentBehaviors_iff {A B C D : Type u}
    (P₁ : EventSystem A B) (P₂ : EventSystem C D) (ℓ : ℝ≥0)
    (e : EventStream (EventProd A C) ℓ)
    (c : P₁.apex.obj.obj (op (IntervalCat.mk ℓ)) × P₂.apex.obj.obj (op (IntervalCat.mk ℓ))) :
    c ∈ (P₁.tensor P₂).consistentBehaviors ℓ e ↔
      c.1 ∈ P₁.consistentBehaviors ℓ e.fstProd ∧ c.2 ∈ P₂.consistentBehaviors ℓ e.sndProd := by
  let a₁ : EventStream A ℓ := P₁.fin.hom.app (op (IntervalCat.mk ℓ)) c.1
  let a₂ : EventStream C ℓ := P₂.fin.hom.app (op (IntervalCat.mk ℓ)) c.2
  change a₁.merge a₂ = e ↔ a₁ = e.fstProd ∧ a₂ = e.sndProd
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hf := congrArg EventStream.fstProd h
      rwa [EventStream.fstProd_merge] at hf
    · have hs := congrArg EventStream.sndProd h
      rwa [EventStream.sndProd_merge] at hs
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂, EventStream.merge_fstProd_sndProd]

/-- Parallel tensor product of event-based systems preserves input-totality. -/
theorem tensor_isInputTotal {A B C D : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem C D}
    (h₁ : P₁.IsInputTotal) (h₂ : P₂.IsInputTotal) : (P₁.tensor P₂).IsInputTotal := by
  rw [Machine.isInputTotal_iff] at h₁ h₂ ⊢
  exact isTotalMorph_comp (isTotalMorph_tensorHom h₁ h₂)
    (isTotalMorph_of_isIso (eventMuIso A C).hom)

/-- Parallel tensor product of event-based systems preserves input-determinism. -/
theorem tensor_isInputDeterministic {A B C D : Type u}
    {P₁ : EventSystem A B} {P₂ : EventSystem C D}
    (h₁ : P₁.IsInputDeterministic) (h₂ : P₂.IsInputDeterministic) :
    (P₁.tensor P₂).IsInputDeterministic := by
  rw [Machine.isInputDeterministic_iff] at h₁ h₂ ⊢
  exact isDeterministicMorph_comp (isDeterministicMorph_tensorHom h₁ h₂)
    (isDeterministicMorph_of_isIso (eventMuIso A C).hom)

/-- Parallel tensor product of event-based systems preserves $\varepsilon$-inertiality. -/
theorem tensor_isEpsInertial {ε : ℝ≥0} {A B C D : Type u}
    {P₁ : EventSystem A B} {P₂ : EventSystem C D}
    (h₁ : P₁.IsEpsInertial ε) (h₂ : P₂.IsEpsInertial ε) :
    (P₁.tensor P₂).IsEpsInertial ε := by
  have hp := Machine.prod_isEpsInertial h₁ h₂
  rw [Machine.isEpsInertial_iff, Machine.prod_fout] at hp
  rw [Machine.isEpsInertial_iff, tensor_fout]
  exact hp.comp_right (eventMuIso B D).hom

/-- Parallel tensor product of event-based systems preserves inertiality. -/
theorem tensor_isInertial {A B C D : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem C D}
    (h₁ : P₁.IsInertial) (h₂ : P₂.IsInertial) : (P₁.tensor P₂).IsInertial := by
  obtain ⟨ε₁, hε₁, hm₁⟩ := (isInertialMorph_iff _).mp ((Machine.isInertial_iff P₁).mp h₁)
  obtain ⟨ε₂, hε₂, hm₂⟩ := (isInertialMorph_iff _).mp ((Machine.isInertial_iff P₂).mp h₂)
  exact (tensor_isEpsInertial
    ((Machine.isEpsInertial_iff (min ε₁ ε₂) P₁).mpr (hm₁.mono (min_le_left _ _)))
    ((Machine.isEpsInertial_iff (min ε₁ ε₂) P₂).mpr (hm₂.mono (min_le_right _ _)))).isInertial
    (lt_min hε₁ hε₂)

/-- Parallel tensor product of event-based systems preserves `Machine.IsTotal`. -/
theorem tensor_isTotal {A B C D : Type u} {P₁ : EventSystem A B} {P₂ : EventSystem C D}
    (h₁ : P₁.IsTotal) (h₂ : P₂.IsTotal) : (P₁.tensor P₂).IsTotal := by
  rw [Machine.isTotal_iff] at h₁ h₂ ⊢
  exact ⟨(Machine.isInputTotal_iff _).mp (tensor_isInputTotal
      ((Machine.isInputTotal_iff _).mpr h₁.1) ((Machine.isInputTotal_iff _).mpr h₂.1)),
    tensor_isInertial h₁.2 h₂.2⟩

/-- Parallel tensor product of event-based systems preserves `Machine.IsDeterministic`. -/
theorem tensor_isDeterministic {A B C D : Type u}
    {P₁ : EventSystem A B} {P₂ : EventSystem C D}
    (h₁ : P₁.IsDeterministic) (h₂ : P₂.IsDeterministic) :
    (P₁.tensor P₂).IsDeterministic := by
  rw [Machine.isDeterministic_iff] at h₁ h₂ ⊢
  exact ⟨(Machine.isInputDeterministic_iff _).mp (tensor_isInputDeterministic
      ((Machine.isInputDeterministic_iff _).mpr h₁.1)
      ((Machine.isInputDeterministic_iff _).mpr h₂.1)),
    tensor_isInertial h₁.2 h₂.2⟩

/-- Feedback trace on two-port product wires `eventSheaf A ⊗ eventSheaf C` and
`eventSheaf B ⊗ eventSheaf C`. -/
@[expose] noncomputable def traceProd {A B C : Type u}
    (P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)) :
    EventSystem A B :=
  Machine.trace P

lemma traceProd_def {A B C : Type u}
    (P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)) :
    traceProd P = Machine.trace P := rfl

@[simp]
lemma traceProd_apex {A B C : Type u}
    (P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)) :
    (traceProd P).apex =
      IntSheaf.equalizerSheaf
        (P.fin ≫ snd (eventSheaf A) (eventSheaf C))
        (P.fout ≫ snd (eventSheaf B) (eventSheaf C)) := rfl

@[simp]
lemma traceProd_fin {A B C : Type u}
    (P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)) :
    (traceProd P).fin =
      IntSheaf.equalizerSheafIncl
          (P.fin ≫ snd (eventSheaf A) (eventSheaf C))
          (P.fout ≫ snd (eventSheaf B) (eventSheaf C)) ≫
        P.fin ≫ fst (eventSheaf A) (eventSheaf C) := rfl

@[simp]
lemma traceProd_fout {A B C : Type u}
    (P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)) :
    (traceProd P).fout =
      IntSheaf.equalizerSheafIncl
          (P.fin ≫ snd (eventSheaf A) (eventSheaf C))
          (P.fout ≫ snd (eventSheaf B) (eventSheaf C)) ≫
        P.fout ≫ fst (eventSheaf B) (eventSheaf C) := rfl

/-- Causal Trace Theorem for `traceProd`: $\varepsilon$-inertiality preservation. -/
theorem traceProd_isEpsInertial {A B C : Type u}
    {P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)}
    {ε : ℝ≥0} (hinert : P.IsEpsInertial ε) :
    (traceProd P).IsEpsInertial ε :=
  Machine.trace_isEpsInertial hinert

/-- Causal Trace Theorem for `traceProd`: input-totality preservation under $\varepsilon > 0$
inertiality. -/
theorem traceProd_isTotalFin {A B C : Type u}
    {P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)}
    (htot : IsTotalMorph P.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε) :
    IsTotalMorph (traceProd P).fin :=
  Machine.trace_isTotalFin htot hε hinert

/-- Causal Trace Theorem for `traceProd`: input-determinism preservation under $\varepsilon > 0$
inertiality. -/
theorem traceProd_isDeterministicFin {A B C : Type u}
    {P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)}
    (hdet : IsDeterministicMorph P.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε) :
    IsDeterministicMorph (traceProd P).fin :=
  Machine.trace_isDeterministicFin hdet hε hinert

/-- Causal Trace Theorem for `traceProd`: full `Machine.IsTotal` preservation. -/
theorem traceProd_isTotal {A B C : Type u}
    {P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)}
    (h : P.IsTotal) : (traceProd P).IsTotal :=
  Machine.IsTotal.trace h

/-- Causal Trace Theorem for `traceProd`: full `Machine.IsDeterministic` preservation. -/
theorem traceProd_isDeterministic {A B C : Type u}
    {P : Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C)}
    (h : P.IsDeterministic) : (traceProd P).IsDeterministic :=
  Machine.IsDeterministic.trace h

/-- Transports an `(EventProd A C, EventProd B C)`-event-based system to a two-port machine
between `eventSheaf A ⊗ eventSheaf C` and `eventSheaf B ⊗ eventSheaf C` via `(eventMuIso).inv`.
-/
@[expose] noncomputable def conjugateEventProd {A B C : Type u}
    (P : EventSystem (EventProd A C) (EventProd B C)) :
    Machine (eventSheaf A ⊗ eventSheaf C) (eventSheaf B ⊗ eventSheaf C) where
  apex := P.apex
  fin := P.fin ≫ (eventMuIso A C).inv
  fout := P.fout ≫ (eventMuIso B C).inv

/-- Feedback trace of an `(EventProd A C, EventProd B C)`-event-based system obtained via
`eventMuIso`. -/
@[expose] noncomputable def traceOnEventProd {A B C : Type u}
    (P : EventSystem (EventProd A C) (EventProd B C)) : EventSystem A B :=
  Machine.trace (conjugateEventProd P)

lemma traceOnEventProd_def {A B C : Type u} (P : EventSystem (EventProd A C) (EventProd B C)) :
    traceOnEventProd P = Machine.trace (conjugateEventProd P) := rfl

@[simp]
lemma traceOnEventProd_fin_app {A B C : Type u}
    (P : EventSystem (EventProd A C) (EventProd B C)) (x : IntervalCatᵒᵖ)
    (d : (traceOnEventProd P).apex.obj.obj x) :
    (traceOnEventProd P).fin.hom.app x d = (P.fin.hom.app x d.1).fstProd := rfl

@[simp]
lemma traceOnEventProd_fout_app {A B C : Type u}
    (P : EventSystem (EventProd A C) (EventProd B C)) (x : IntervalCatᵒᵖ)
    (d : (traceOnEventProd P).apex.obj.obj x) :
    (traceOnEventProd P).fout.hom.app x d = (P.fout.hom.app x d.1).fstProd := rfl

/-- Causal Trace Theorem for `traceOnEventProd`: $\varepsilon$-inertiality preservation. -/
theorem traceOnEventProd_isEpsInertial {A B C : Type u}
    {P : EventSystem (EventProd A C) (EventProd B C)} {ε : ℝ≥0} (hinert : P.IsEpsInertial ε) :
    (traceOnEventProd P).IsEpsInertial ε := by
  rw [Machine.isEpsInertial_iff] at hinert
  exact Machine.trace_isEpsInertial
    ((Machine.isEpsInertial_iff ε (conjugateEventProd P)).mpr
      (hinert.comp_right (eventMuIso B C).inv))

/-- Causal Trace Theorem for `traceOnEventProd`: input-totality preservation under
$\varepsilon > 0$ inertiality. -/
theorem traceOnEventProd_isTotalFin {A B C : Type u}
    {P : EventSystem (EventProd A C) (EventProd B C)}
    (htot : IsTotalMorph P.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε) :
    IsTotalMorph (traceOnEventProd P).fin := by
  rw [Machine.isEpsInertial_iff] at hinert
  exact Machine.trace_isTotalFin
    (isTotalMorph_comp htot (isTotalMorph_of_isIso (eventMuIso A C).inv))
    hε ((Machine.isEpsInertial_iff ε (conjugateEventProd P)).mpr
      (hinert.comp_right (eventMuIso B C).inv))

/-- Causal Trace Theorem for `traceOnEventProd`: input-determinism preservation under
$\varepsilon > 0$ inertiality. -/
theorem traceOnEventProd_isDeterministicFin {A B C : Type u}
    {P : EventSystem (EventProd A C) (EventProd B C)}
    (hdet : IsDeterministicMorph P.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε) :
    IsDeterministicMorph (traceOnEventProd P).fin := by
  rw [Machine.isEpsInertial_iff] at hinert
  exact Machine.trace_isDeterministicFin
    (isDeterministicMorph_comp hdet (isDeterministicMorph_of_isIso (eventMuIso A C).inv))
    hε ((Machine.isEpsInertial_iff ε (conjugateEventProd P)).mpr
      (hinert.comp_right (eventMuIso B C).inv))

/-- Causal Trace Theorem for `traceOnEventProd`: full `Machine.IsTotal` preservation. -/
theorem traceOnEventProd_isTotal {A B C : Type u}
    {P : EventSystem (EventProd A C) (EventProd B C)} (h : P.IsTotal) :
    (traceOnEventProd P).IsTotal := by
  obtain ⟨htot, hInert⟩ := (Machine.isTotal_iff P).mp h
  obtain ⟨ε, hε, hinert⟩ := (isInertialMorph_iff _).mp ((Machine.isInertial_iff P).mp hInert)
  have hinert' : P.IsEpsInertial ε := (Machine.isEpsInertial_iff ε P).mpr hinert
  exact (Machine.isTotal_iff _).mpr
    ⟨traceOnEventProd_isTotalFin htot hε hinert',
      (traceOnEventProd_isEpsInertial hinert').isInertial hε⟩

/-- Causal Trace Theorem for `traceOnEventProd`: full `Machine.IsDeterministic` preservation. -/
theorem traceOnEventProd_isDeterministic {A B C : Type u}
    {P : EventSystem (EventProd A C) (EventProd B C)} (h : P.IsDeterministic) :
    (traceOnEventProd P).IsDeterministic := by
  obtain ⟨hdet, hInert⟩ := (Machine.isDeterministic_iff P).mp h
  obtain ⟨ε, hε, hinert⟩ := (isInertialMorph_iff _).mp ((Machine.isInertial_iff P).mp hInert)
  have hinert' : P.IsEpsInertial ε := (Machine.isEpsInertial_iff ε P).mpr hinert
  exact (Machine.isDeterministic_iff _).mpr
    ⟨traceOnEventProd_isDeterministicFin hdet hε hinert',
      (traceOnEventProd_isEpsInertial hinert').isInertial hε⟩

/-- Closed-loop trace of an endomorphism-type event-based system `P : EventSystem C C`. -/
@[expose] noncomputable def loopTrace {C : Type u} (P : EventSystem C C) :
    Machine (𝟙_ IntSheaf.{u}) (𝟙_ IntSheaf.{u}) :=
  Machine.loopTrace P

lemma loopTrace_def {C : Type u} (P : EventSystem C C) :
    loopTrace P = Machine.loopTrace P := by
  rfl

@[simp]
lemma loopTrace_apex {C : Type u} (P : EventSystem C C) :
    (loopTrace P).apex = IntSheaf.equalizerSheaf P.fin P.fout := by
  rfl

@[simp]
lemma loopTrace_fin {C : Type u} (P : EventSystem C C) :
    (loopTrace P).fin = toUnit (IntSheaf.equalizerSheaf P.fin P.fout) := by
  rfl

@[simp]
lemma loopTrace_fout {C : Type u} (P : EventSystem C C) :
    (loopTrace P).fout = toUnit (IntSheaf.equalizerSheaf P.fin P.fout) := by
  rfl

/-- Closed-loop Causal Trace Theorem (input-totality) for `EventSystem.loopTrace`. -/
theorem loopTrace_isTotalFin {C : Type u} {P : EventSystem C C}
    (htot : IsTotalMorph P.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε) :
    IsTotalMorph (loopTrace P).fin :=
  Machine.loopTrace_isTotalFin htot hε hinert

/-- Closed-loop Causal Trace Theorem (input-determinism) for `EventSystem.loopTrace`. -/
theorem loopTrace_isDeterministicFin {C : Type u} {P : EventSystem C C}
    (hdet : IsDeterministicMorph P.fin) {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε) :
    IsDeterministicMorph (loopTrace P).fin :=
  Machine.loopTrace_isDeterministicFin hdet hε hinert

/-- Closed-loop Causal Trace Theorem (unique trajectory extension) for `EventSystem.loopTrace`. -/
theorem loopTrace_existsUnique_section {C : Type u} {P : EventSystem C C}
    (htot : IsTotalMorph P.fin) (hdet : IsDeterministicMorph P.fin)
    {ε : ℝ≥0} (hε : 0 < ε) (hinert : P.IsEpsInertial ε)
    (d₀ : (loopTrace P).apex.obj.obj (op (IntervalCat.mk 0))) (ℓ : ℝ≥0) :
    ∃! d : (loopTrace P).apex.obj.obj (op (IntervalCat.mk ℓ)),
      (loopTrace P).apex.obj.map (IntervalHom.leftEnd ℓ).op d = d₀ :=
  Machine.loopTrace_existsUnique_section htot hdet hε hinert d₀ ℓ

end EventSystem

end EventSystemOperations

end Papers.arxiv_2005_04715
