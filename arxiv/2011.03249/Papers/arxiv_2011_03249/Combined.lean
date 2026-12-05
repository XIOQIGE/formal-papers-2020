module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander Thuijsman, Michel Reniers,
   "Conversion of LSAT behavioral specifications to automata", arXiv:2011.03249,
   https://arxiv.org/abs/2011.03249. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_03249.Components

import Cslib.Computability.Languages.Language
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Combined LSAT System Behavior and Complete-Set Language Invariance

Formalizes Section 3.7 ("Combined system behavior") and the system-level behavioral guarantees of
Sections 2.2 and 3.4 of Thuijsman & Reniers, *"Conversion of LSAT behavioral specifications to
automata"* (`arXiv:2011.03249`).

## Main definitions

- `ComponentIdx`, `ComponentState`, `componentAutomaton`, `SystemState`, `systemAutomaton`:
  the combined system automaton `M^{seq}` for a single dispatching sequence `seq`, defined as the
  synchronous composition of `{A_r | r ∈ ℛ_∈} ∪ {C_r | r ∈ ℛ_∈} ∪ {B_{Act̃} | Act̃ ∈ 𝒜̃_∈} ∪
  {Q_p | p ∈ 𝒫_∈}` (`main.tex:651-654`).
- `IsCompleteFor`: completeness of a set of dispatching sequences `Seq` for a dispatching
  automaton `D` (`main.tex:664`).
- `CombinedSystemState`, `combinedSystemAutomaton`: the combined automaton `M^{Seq}` over a set
  of dispatching sequences `Seq` (`main.tex:704-711`).

## Main results

- `systemAutomaton_mutual_exclusion`: in any trace of `M^{seq}`, claims and releases of each
  resource `r` strictly alternate and every release matches the exact activity instance that
  performed the immediately preceding claim (`main.tex:294-296, 400-412`).
- `systemAutomaton_fifo_claiming`: projected claims on `r` follow the FIFO order of `ρ_r(seq)`
  (`main.tex:294, 432`).
- `systemAutomaton_action_while_claimed`: every action on peripheral `p` occurs while `R(p)` is
  held by that same activity instance (`main.tex:250, 295`).
- `exists_prefix_transfer_systemAutomaton`: every finite trace of `M^{seq₁}` is localized to a
  single finite prefix `v ∈ prefix(seq₁)` and transfers to every `M^{seq₂}` sharing prefix `v`.
- `systemAutomaton_same_prefixes_language_eq`, `systemAutomaton_unroll_language_eq`: dispatching
  sequences with identical prefix sets (including `A₁; A₂; (A₁; A₂)^∞` and `A₁; (A₂; A₁)^∞`)
  generate identical system languages (`main.tex:717-718`).
- `language_combinedSystemAutomaton`: `L(M^{Seq}) = ⋃_{seq ∈ Seq} L(M^{seq})` (`main.tex:713`).
- `language_combinedSystemAutomaton_eq_of_isCompleteFor`: any two complete sets `Seq₁, Seq₂` for
  a dispatching automaton `D` produce identical combined languages `L(M^{Seq₁}) = L(M^{Seq₂})`
  (`main.tex:716`).
-/

public section

namespace Papers.arxiv_2011_03249

open Cslib Cslib.Automata

universe u v

/-! ### Combined system automaton `M^{seq}` for a single dispatching sequence -/

/-- Index type for the four component families combined in `M^{seq}` (`main.tex:653`). -/
inductive ComponentIdx (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) where
  /-- Resource availability automaton `A_r` for `r ∈ ℛ_∈`. -/
  | availability (r : spec.Resource) (hr : r ∈ usedResources spec seq)
  /-- Resource claiming automaton `C_r` for `r ∈ ℛ_∈`. -/
  | claiming (r : spec.Resource) (hr : r ∈ usedResources spec seq)
  /-- Activity instance automaton `B_{Act̃}` for `Act̃ ∈ 𝒜̃_∈`. -/
  | activity (inst : ActivityInstance spec.ActivityId) (hinst : inst ∈ usedActivityInstances seq)
  /-- Peripheral automaton `Q_p` for `p ∈ 𝒫_∈`. -/
  | peripheral (p : spec.Periph) (hp : p ∈ usedPeripherals spec seq)

/-- State type of each component automaton indexed by `ComponentIdx`. -/
abbrev ComponentState (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) :
    ComponentIdx spec seq → Type u
  | .availability _ _ => ULift.{u} AvailabilityState
  | .claiming r _ => ClaimingState spec seq r
  | .activity inst _ => ActivityState spec inst.act
  | .peripheral p _ => PeriphState spec seq p

/-- Universe-lifted availability automaton aligning `AvailabilityState : Type 0` with `Type u`. -/
private def availabilityAutomatonULift (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    Automaton (ULift.{u} AvailabilityState) (LSATEvent spec) where
  alphabet := (availabilityAutomaton spec seq r).alphabet
  start := { s | s.down ∈ (availabilityAutomaton spec seq r).start }
  Tr s e t := (availabilityAutomaton spec seq r).Tr s.down e t.down
  tr_mem_alphabet h := (availabilityAutomaton spec seq r).tr_mem_alphabet h

private def availabilityAutomatonULift_iso (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    Automaton.Iso (availabilityAutomatonULift spec seq r)
      (availabilityAutomaton spec seq r) where
  toEquiv := Equiv.ulift
  alphabet_eq := rfl
  start_iff _ := Iff.rfl
  tr_iff _ _ _ := Iff.rfl

/-- Component automaton corresponding to each `idx : ComponentIdx spec seq`. -/
def componentAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (idx : ComponentIdx spec seq) :
    Automaton (ComponentState spec seq idx) (LSATEvent spec) :=
  match idx with
  | .availability r _ => availabilityAutomatonULift spec seq r
  | .claiming r _ => claimingAutomaton spec seq r
  | .activity inst _ => activityAutomaton spec inst
  | .peripheral p _ => peripheralAutomaton spec seq p

/-- State type of the combined system automaton `M^{seq}`. -/
abbrev SystemState (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) : Type u :=
  (idx : ComponentIdx spec seq) → ComponentState spec seq idx

/-- Combined system automaton `M^{seq}` for a single dispatching sequence `seq`
(Section 3.7, `main.tex:651-654`): synchronous composition of all used availability, claiming,
activity, and peripheral automata. -/
def systemAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) :
    Automaton (SystemState spec seq) (LSATEvent spec) :=
  syncFamily (componentAutomaton spec seq)

/-- Exact characterization of the event alphabet `M^{seq}.Σ`. -/
theorem mem_systemAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (e : LSATEvent spec) :
    e ∈ (systemAutomaton spec seq).alphabet ↔
      (∃ inst ∈ usedActivityInstances seq, ∃ r ∈ (spec.activity inst.act).usedResources,
        e = .resource inst .cl r ∨ e = .resource inst .rl r) ∨
      (∃ inst ∈ usedActivityInstances seq, ∃ n a p,
        (spec.activity inst.act).label n = .action a p ∧ e = .action inst a p) := by
  unfold systemAutomaton
  rw [syncFamily_alphabet, Set.mem_iUnion]
  constructor
  · rintro ⟨idx, hidx⟩
    cases idx with
    | availability r hr =>
      obtain ⟨inst, hinst, hr', hkind⟩ :=
        (mem_availabilityAutomaton_alphabet_iff spec seq r e).mp hidx
      exact Or.inl ⟨inst, hinst, r, hr', hkind⟩
    | claiming r hr =>
      obtain ⟨inst, hinst, hr', rfl⟩ :=
        (mem_claimingAutomaton_alphabet_iff spec seq r e).mp hidx
      exact Or.inl ⟨inst, hinst, r, hr', Or.inl rfl⟩
    | activity inst hinst =>
      obtain ⟨n, rfl⟩ := (mem_activityAutomaton_alphabet_iff spec inst e).mp hidx
      cases hlab : (spec.activity inst.act).label n with
      | action a p =>
        rw [nodeEvent_action]
        exact Or.inr ⟨inst, hinst, n, a, p, hlab, rfl⟩
      | resource r op =>
        rw [nodeEvent_resource]
        cases op with
        | cl =>
          exact Or.inl ⟨inst, hinst, r,
            ((spec.activity inst.act).mem_usedResources_iff_exists_claim r).mpr ⟨n, hlab⟩,
            Or.inl rfl⟩
        | rl =>
          exact Or.inl ⟨inst, hinst, r,
            ((spec.activity inst.act).mem_usedResources_iff_exists_release r).mpr ⟨n, hlab⟩,
            Or.inr rfl⟩
    | peripheral p hp =>
      obtain ⟨inst, hinst, n, a, hlab, rfl⟩ :=
        (mem_peripheralAutomaton_alphabet_iff spec seq p e).mp hidx
      exact Or.inr ⟨inst, hinst, n, a, p, hlab, rfl⟩
  · rintro (⟨inst, hinst, r, hr, hkind⟩ | ⟨inst, hinst, n, a, p, hlab, rfl⟩)
    · have hr_used : r ∈ usedResources spec seq :=
        (mem_usedResources_iff spec seq r).mpr
          ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst, hr⟩
      exact ⟨.availability r hr_used,
        (mem_availabilityAutomaton_alphabet_iff spec seq r e).mpr ⟨inst, hinst, hr, hkind⟩⟩
    · have hp_used : p ∈ usedPeripherals spec seq :=
        (mem_usedPeripherals_iff spec seq p).mpr
          ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst, n, a, hlab⟩
      exact ⟨.peripheral p hp_used,
        (mem_peripheralAutomaton_alphabet_iff spec seq p _).mpr ⟨inst, hinst, n, a, hlab, rfl⟩⟩

/-- Initial-state characterization for `systemAutomaton`. -/
theorem mem_systemAutomaton_start_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (f : SystemState spec seq) :
    f ∈ (systemAutomaton spec seq).start ↔
      (∀ r (hr : r ∈ usedResources spec seq), (f (.availability r hr)).down = .released) ∧
      (∀ r (hr : r ∈ usedResources spec seq), (f (.claiming r hr)).1 = []) ∧
      (∀ inst (hinst : inst ∈ usedActivityInstances seq), (f (.activity inst hinst)).1 = Set.univ) ∧
      (∀ p (hp : p ∈ usedPeripherals spec seq),
        f (.peripheral p hp) ∈ (peripheralAutomaton spec seq p).start) := by
  unfold systemAutomaton
  rw [mem_syncFamily_start_iff]
  constructor
  · intro hf
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, fun inst hinst ↦ ?_, fun p hp ↦ hf (.peripheral p hp)⟩
    · exact (mem_availabilityAutomaton_start_iff spec seq r _).mp (hf (.availability r hr))
    · exact (mem_claimingAutomaton_start_iff spec seq r _).mp (hf (.claiming r hr))
    · exact (mem_activityAutomaton_start_iff spec inst _).mp (hf (.activity inst hinst))
  · rintro ⟨hav, hcl, hact, hper⟩ idx
    cases idx with
    | availability r hr =>
      exact (mem_availabilityAutomaton_start_iff spec seq r _).mpr (hav r hr)
    | claiming r hr =>
      exact (mem_claimingAutomaton_start_iff spec seq r _).mpr (hcl r hr)
    | activity inst hinst =>
      exact (mem_activityAutomaton_start_iff spec inst _).mpr (hact inst hinst)
    | peripheral p hp =>
      exact hper p hp

/-- Multistep transition characterization for `systemAutomaton`. -/
theorem systemAutomaton_mtr_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId)
    {f g : SystemState spec seq} {w : List (LSATEvent spec)} :
    (systemAutomaton spec seq).MTr f w g ↔
      (∀ e ∈ w, e ∈ (systemAutomaton spec seq).alphabet) ∧
      (∀ r (hr : r ∈ usedResources spec seq),
        (availabilityAutomaton spec seq r).MTr (f (.availability r hr)).down
          (projectWord (availabilityAutomaton spec seq r).alphabet w)
          (g (.availability r hr)).down) ∧
      (∀ r (hr : r ∈ usedResources spec seq),
        (claimingAutomaton spec seq r).MTr (f (.claiming r hr))
          (projectWord (claimingAutomaton spec seq r).alphabet w)
          (g (.claiming r hr))) ∧
      (∀ inst (hinst : inst ∈ usedActivityInstances seq),
        (activityAutomaton spec inst).MTr (f (.activity inst hinst))
          (projectWord (activityAutomaton spec inst).alphabet w)
          (g (.activity inst hinst))) ∧
      (∀ p (hp : p ∈ usedPeripherals spec seq),
        (peripheralAutomaton spec seq p).MTr (f (.peripheral p hp))
          (projectWord (peripheralAutomaton spec seq p).alphabet w)
          (g (.peripheral p hp))) := by
  unfold systemAutomaton
  rw [syncFamily_mtr_iff, syncFamily_alphabet]
  constructor
  · rintro ⟨hall, hcomp⟩
    refine ⟨hall, fun r hr ↦ ?_, fun r hr ↦ hcomp (.claiming r hr),
      fun inst hinst ↦ hcomp (.activity inst hinst), fun p hp ↦ hcomp (.peripheral p hp)⟩
    exact (availabilityAutomatonULift_iso spec seq r).mtr_iff.mp (hcomp (.availability r hr))
  · rintro ⟨hall, hav, hcl, hact, hper⟩
    refine ⟨hall, fun idx ↦ ?_⟩
    cases idx with
    | availability r hr =>
      exact (availabilityAutomatonULift_iso spec seq r).mtr_iff.mpr (hav r hr)
    | claiming r hr => exact hcl r hr
    | activity inst hinst => exact hact inst hinst
    | peripheral p hp => exact hper p hp

/-- Every combined system automaton `M^{seq}` has a nonempty initial state set. -/
theorem systemAutomaton_start_nonempty (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) :
    (systemAutomaton spec seq).start.Nonempty := by
  have hex : ∀ idx : ComponentIdx spec seq,
      (componentAutomaton spec seq idx).start.Nonempty := by
    intro idx
    cases idx with
    | availability r _ =>
      exact ⟨ULift.up .released, (mem_availabilityAutomaton_start_iff spec seq r .released).mpr rfl⟩
    | claiming r _ => exact claimingAutomaton_start_nonempty spec seq r
    | activity inst _ => exact activityAutomaton_start_nonempty spec inst
    | peripheral p hp => exact peripheralAutomaton_start_nonempty spec seq p hp
  choose f hf using hex
  exact ⟨f, (mem_syncFamily_start_iff (componentAutomaton spec seq) f).mpr hf⟩

/-- Exact projection characterization of `L(M^{seq})`. -/
theorem mem_language_systemAutomaton_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (w : List (LSATEvent spec)) :
    w ∈ (systemAutomaton spec seq).language ↔
      (∀ e ∈ w, e ∈ (systemAutomaton spec seq).alphabet) ∧
      (∀ r ∈ usedResources spec seq,
        projectWord (availabilityAutomaton spec seq r).alphabet w ∈
          (availabilityAutomaton spec seq r).language) ∧
      (∀ r ∈ usedResources spec seq,
        projectWord (claimingAutomaton spec seq r).alphabet w ∈
          (claimingAutomaton spec seq r).language) ∧
      (∀ inst ∈ usedActivityInstances seq,
        projectWord (activityAutomaton spec inst).alphabet w ∈
          (activityAutomaton spec inst).language) ∧
      (∀ p ∈ usedPeripherals spec seq,
        projectWord (peripheralAutomaton spec seq p).alphabet w ∈
          (peripheralAutomaton spec seq p).language) := by
  unfold systemAutomaton
  rw [mem_language_syncFamily_iff, syncFamily_alphabet]
  constructor
  · rintro ⟨hall, hcomp⟩
    refine ⟨hall, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have h : projectWord (availabilityAutomatonULift spec seq r).alphabet w ∈
          (availabilityAutomatonULift spec seq r).language := hcomp (.availability r hr)
      rwa [(availabilityAutomatonULift_iso spec seq r).language_eq] at h
    · intro r hr
      exact hcomp (.claiming r hr)
    · intro inst hinst
      exact hcomp (.activity inst hinst)
    · intro p hp
      exact hcomp (.peripheral p hp)
  · rintro ⟨hall, havail, hclaim, hact, hperiph⟩
    refine ⟨hall, fun idx ↦ ?_⟩
    cases idx with
    | availability r hr =>
      change projectWord (availabilityAutomaton spec seq r).alphabet w ∈
        (availabilityAutomatonULift spec seq r).language
      rw [(availabilityAutomatonULift_iso spec seq r).language_eq]
      exact havail r hr
    | claiming r hr => exact hclaim r hr
    | activity inst hinst => exact hact inst hinst
    | peripheral p hp => exact hperiph p hp

/-! ### System-level behavioral safety guarantees -/

/-- Helper: if an element `x` occurs at two distinct indices of `l`, then `2 ≤ countOcc x l`. -/
private theorem two_le_countOcc_of_getElem_eq {α : Type u} {l : List α} {x : α}
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hlt : i < j)
    (hxi : l[i] = x) (hxj : l[j] = x) :
    2 ≤ countOcc x l := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero] at hxi
        subst hxi
        simp only [List.getElem_cons_succ] at hxj
        have hmem : a ∈ l := List.mem_of_getElem hxj
        have hpos : 0 < countOcc a l := countOcc_pos_iff_mem.mpr hmem
        rw [countOcc_cons_self]
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ] at hxi hxj
        have h2 := ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hlt) hxi hxj
        by_cases ha : a = x
        · subst ha; rw [countOcc_cons_self]; omega
        · rw [countOcc_cons_of_ne ha]; exact h2

/-- Helper: if `x` occurs strictly before `y` in `w` and both lie in `S`, then `x` occurs
strictly before `y` in `projectWord S w`. -/
private theorem projectWord_preserves_order {Event : Type v} {S : Set Event}
    {w w₁ w₂ : List Event} {x y : Event}
    (hsplit : w = w₁ ++ x :: w₂) (hx : x ∈ S) (hy : y ∈ S) (hy₂ : y ∈ w₂) :
    ∃ u₁ u₂, projectWord S w = u₁ ++ x :: u₂ ∧ y ∈ u₂ := by
  refine ⟨projectWord S w₁, projectWord S w₂, ?_, ?_⟩
  · rw [hsplit, projectWord_append, projectWord_cons_of_mem hx]
  · exact mem_projectWord_iff.mpr ⟨hy₂, hy⟩

/-- Helper: occurrence count in `projectWord S w` is at most the occurrence count in `w`. -/
private theorem countOcc_projectWord_le {Event : Type v} (S : Set Event) (x : Event)
    (w : List Event) :
    countOcc x (projectWord S w) ≤ countOcc x w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases hS : a ∈ S
    · rw [projectWord_cons_of_mem hS]
      by_cases ha : a = x
      · subst ha; simp [ih]
      · simp [countOcc_cons_of_ne ha, ih]
    · rw [projectWord_cons_of_not_mem hS]
      by_cases ha : a = x
      · subst ha; rw [countOcc_cons_self]; omega
      · rw [countOcc_cons_of_ne ha]; exact ih

/-- Helper: occurrence count of `x ∈ S` is preserved by `projectWord S`. -/
private theorem countOcc_projectWord_of_mem {Event : Type v} {S : Set Event} {x : Event}
    (hx : x ∈ S) (w : List Event) :
    countOcc x (projectWord S w) = countOcc x w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    by_cases hS : a ∈ S
    · rw [projectWord_cons_of_mem hS]
      by_cases ha : a = x
      · subst ha; simp [ih]
      · simp [countOcc_cons_of_ne ha, ih]
    · rw [projectWord_cons_of_not_mem hS]
      have ha : a ≠ x := fun h ↦ hS (h ▸ hx)
      rw [countOcc_cons_of_ne ha]
      exact ih

/-- Helper: if `w` splits as `u₁ ++ y :: u₂`, then `x ∈ u₁` implies `∃ m < u₁.length, w[m] = x`. -/
private theorem exists_lt_index_of_split {α : Type u} {u u₁ u₂ : List α} {x y : α}
    (hsplit : u = u₁ ++ y :: u₂) (hx : x ∈ u₁) :
    ∃ (m : ℕ) (hm : m < u.length), m < u₁.length ∧ u[m] = x := by
  obtain ⟨m, hm₁, hxm⟩ := List.mem_iff_getElem.mp hx
  have hmu : m < u.length := by
    rw [hsplit, List.length_append, List.length_cons]
    omega
  refine ⟨m, hmu, hm₁, ?_⟩
  subst hsplit
  rw [List.getElem_append_left hm₁]
  exact hxm

/-- Resource mutual exclusion in `M^{seq}` (`main.tex:294-296, 400-412`): in any trace of
`M^{seq}`, for every used resource `r`, the projected sequence `u` of claim/release events on `r`
strictly alternates claims at even indices and releases at odd indices, and every release
`u[2k + 1]` belongs to the exact same activity instance as the preceding claim `u[2k]`. -/
theorem systemAutomaton_mutual_exclusion (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (systemAutomaton spec seq).language)
    {r : spec.Resource} (hr : r ∈ usedResources spec seq) :
    let u := projectWord (availabilityAutomaton spec seq r).alphabet w
    ∀ (k : ℕ) (hodd : 2 * k + 1 < u.length),
      ∃ inst : ActivityInstance spec.ActivityId,
        u[2 * k]'(by omega) = .resource inst .cl r ∧
        u[2 * k + 1]'hodd = .resource inst .rl r := by
  intro u
  have hu_lang : u ∈ (availabilityAutomaton spec seq r).language :=
    ((mem_language_systemAutomaton_iff spec seq w).mp hw).2.1 r hr
  have hact_lang : ∀ inst ∈ usedActivityInstances seq,
      projectWord (activityAutomaton spec inst).alphabet w ∈
        (activityAutomaton spec inst).language :=
    ((mem_language_systemAutomaton_iff spec seq w).mp hw).2.2.2.1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hodd
    have heven : 2 * k < u.length := by omega
    obtain ⟨inst_cl, hcl⟩ :=
      (availabilityAutomaton_alternates spec seq r hu_lang (2 * k) heven).1 ⟨k, by omega⟩
    obtain ⟨inst_rl, hrl⟩ :=
      (availabilityAutomaton_alternates spec seq r hu_lang (2 * k + 1) hodd).2 ⟨k, rfl⟩
    suffices hEq : inst_rl = inst_cl by
      exact ⟨inst_cl, hcl, hEq ▸ hrl⟩
    -- `inst_rl` is a used activity instance whose activity uses `r`
    have hrl_mem_u : LSATEvent.resource inst_rl .rl r ∈ u := List.mem_of_getElem hrl
    have hrl_alpha : LSATEvent.resource inst_rl .rl r ∈
        (availabilityAutomaton spec seq r).alphabet :=
      (mem_projectWord_iff.mp hrl_mem_u).2
    obtain ⟨inst', hinst', hr', hkind'⟩ :=
      (mem_availabilityAutomaton_alphabet_iff spec seq r _).mp hrl_alpha
    have hinst_rl_used : inst_rl ∈ usedActivityInstances seq := by
      rcases hkind' with h1 | h2
      · cases h1
      · cases h2; exact hinst'
    have hr_inst_rl : r ∈ (spec.activity inst_rl.act).usedResources := by
      rcases hkind' with h1 | h2
      · cases h1
      · cases h2; exact hr'
    -- Claim and release of `r` by `inst_rl` belong to both `B_{inst_rl}` and `A_r`
    have hrl_in_B : LSATEvent.resource inst_rl .rl r ∈
        (activityAutomaton spec inst_rl).alphabet := by
      obtain ⟨l, hl⟩ := ((spec.activity inst_rl.act).mem_usedResources_iff_exists_release r).mp
        hr_inst_rl
      exact (mem_activityAutomaton_alphabet_iff spec inst_rl _).mpr
        ⟨l, by rw [hl, nodeEvent_resource]⟩
    have hcl_in_B : LSATEvent.resource inst_rl .cl r ∈
        (activityAutomaton spec inst_rl).alphabet := by
      obtain ⟨c, hc⟩ := ((spec.activity inst_rl.act).mem_usedResources_iff_exists_claim r).mp
        hr_inst_rl
      exact (mem_activityAutomaton_alphabet_iff spec inst_rl _).mpr
        ⟨c, by rw [hc, nodeEvent_resource]⟩
    have hcl_in_A : LSATEvent.resource inst_rl .cl r ∈
        (availabilityAutomaton spec seq r).alphabet :=
      (mem_availabilityAutomaton_alphabet_iff spec seq r _).mpr
        ⟨inst_rl, hinst_rl_used, hr_inst_rl, Or.inl rfl⟩
    -- Trace the unique release of `r` by `inst_rl` in `B_{inst_rl}`
    have hrl_in_w : LSATEvent.resource inst_rl .rl r ∈ w := (mem_projectWord_iff.mp hrl_mem_u).1
    have hrl_in_projB : LSATEvent.resource inst_rl .rl r ∈
        projectWord (activityAutomaton spec inst_rl).alphabet w :=
      mem_projectWord_iff.mpr ⟨hrl_in_w, hrl_in_B⟩
    have hB_lang := hact_lang inst_rl hinst_rl_used
    have hrl_count_le_one : countOcc (LSATEvent.resource inst_rl .rl r) u ≤ 1 := by
      have h1 : countOcc (LSATEvent.resource inst_rl .rl r) u =
          countOcc (LSATEvent.resource inst_rl .rl r) w :=
        countOcc_projectWord_of_mem hrl_alpha w
      have h2 : countOcc (LSATEvent.resource inst_rl .rl r)
            (projectWord (activityAutomaton spec inst_rl).alphabet w) =
          countOcc (LSATEvent.resource inst_rl .rl r) w :=
        countOcc_projectWord_of_mem hrl_in_B w
      have h3 := activityAutomaton_release_at_most_once spec inst_rl hB_lang r
      omega
    -- Claim precedes release in `B_{inst_rl}`, hence in `w`, hence in `u`.
    -- Since `u` has at most one release for `inst_rl` (at `2k + 1`), its claim precedes `2k + 1`.
    obtain ⟨b₁, b₂, hb_split, hrl_in_b₂⟩ :=
      activityAutomaton_claim_before_release spec inst_rl hB_lang hrl_in_projB
    -- Split `w` at the claim event `(.resource inst_rl .cl r)` so `rl` lies in the suffix
    have hsplit_w : ∃ w₁ w₂,
        w = w₁ ++ LSATEvent.resource inst_rl .cl r :: w₂ ∧
        LSATEvent.resource inst_rl .rl r ∈ w₂ := by
      -- Induct on `w` matching `projectWord B w = b₁ ++ cl :: b₂`
      have hgen : ∀ (l l₁ l₂ : List (LSATEvent spec)) (S : Set (LSATEvent spec))
          (x y : LSATEvent spec),
          projectWord S l = l₁ ++ x :: l₂ → y ∈ l₂ →
          ∃ p₁ p₂, l = p₁ ++ x :: p₂ ∧ y ∈ p₂ := by
        intro l
        induction l with
        | nil =>
          intro l₁ l₂ S x y heq _
          simp only [projectWord_nil] at heq
          have := congrArg List.length heq
          simp at this
        | cons a l ih =>
          intro l₁ l₂ S x y heq hy
          by_cases ha : a ∈ S
          · rw [projectWord_cons_of_mem ha] at heq
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              obtain ⟨rfl, rfl⟩ := heq
              exact ⟨[], l, rfl, (mem_projectWord_iff.mp hy).1⟩
            | cons c l₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              obtain ⟨rfl, hrest⟩ := heq
              obtain ⟨p₁, p₂, rfl, hyp₂⟩ := ih l₁' l₂ S x y hrest hy
              exact ⟨a :: p₁, p₂, rfl, hyp₂⟩
          · rw [projectWord_cons_of_not_mem ha] at heq
            obtain ⟨p₁, p₂, rfl, hyp₂⟩ := ih l₁ l₂ S x y heq hy
            exact ⟨a :: p₁, p₂, rfl, hyp₂⟩
      exact hgen w b₁ b₂ (activityAutomaton spec inst_rl).alphabet _ _ hb_split hrl_in_b₂
    obtain ⟨w₁, w₂, hw_split, hrl_in_w₂⟩ := hsplit_w
    obtain ⟨u₁, u₂, hu_split, hrl_in_u₂⟩ :=
      projectWord_preserves_order hw_split hcl_in_A hrl_alpha hrl_in_w₂
    change u = u₁ ++ LSATEvent.resource inst_rl .cl r :: u₂ at hu_split
    -- Find index of `rl` in `u₂` -> index `idx_rl > u₁.length` in `u`!
    obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hrl_in_u₂
    have hidx_rl_lt : u₁.length + 1 + t < u.length := by
      rw [hu_split, List.length_append, List.length_cons]
      omega
    have hidx_rl_eq : u[u₁.length + 1 + t]'hidx_rl_lt = LSATEvent.resource inst_rl .rl r := by
      have h1 : u[u₁.length + 1 + t]'hidx_rl_lt =
          (u₁ ++ LSATEvent.resource inst_rl .cl r :: u₂)[u₁.length + 1 + t]'(by
            rwa [← hu_split]) := by
        congr 1
      rw [h1, List.getElem_append_right (by omega)]
      have hsub : u₁.length + 1 + t - u₁.length = t + 1 := by omega
      simp [hsub, ht_eq]
    -- Since `rl` occurs at most once in `u`, `u₁.length + 1 + t = 2 * k + 1`!
    have hidx_eq : u₁.length + 1 + t = 2 * k + 1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := two_le_countOcc_of_getElem_eq hidx_rl_lt hodd hlt hidx_rl_eq hrl
        omega
      · have := two_le_countOcc_of_getElem_eq hodd hidx_rl_lt hgt hrl hidx_rl_eq
        omega
    -- Hence the claim `u[u₁.length] = .resource inst_rl .cl r` sits at `m = u₁.length < 2 * k + 1`!
    have hm_lt : u₁.length < u.length := by omega
    have hm_le : u₁.length ≤ 2 * k := by omega
    have hm_eq : u[u₁.length]'hm_lt = LSATEvent.resource inst_rl .cl r := by
      have h1 : u[u₁.length]'hm_lt =
          (u₁ ++ LSATEvent.resource inst_rl .cl r :: u₂)[u₁.length]'(by
            rwa [← hu_split]) := by
        congr 1
      rw [h1, List.getElem_append_right (le_refl _)]
      simp
    -- `u₁.length` must be even because `u[u₁.length]` is a claim (not a release)
    have hm_even : Even u₁.length := by
      by_contra hneven
      obtain ⟨inst_bad, hbad⟩ :=
        (availabilityAutomaton_alternates spec seq r hu_lang u₁.length hm_lt).2
          (Nat.not_even_iff_odd.mp hneven)
      rw [hm_eq] at hbad
      cases hbad
    obtain ⟨j, hj⟩ := hm_even
    have hj_eq : u₁.length = 2 * j := by omega
    have hj_le : j ≤ k := by omega
    by_cases hjk : j = k
    · subst hjk
      have : u[2 * j]'heven = u[u₁.length]'hm_lt := by
        congr 1; omega
      rw [hcl, hm_eq] at this
      cases this
      rfl
    · have hj_lt : j < k := lt_of_le_of_ne hj_le hjk
      have hj_odd_lt : 2 * j + 1 < u.length := by omega
      obtain ⟨inst_j, hj_cl, hj_rl⟩ := ih j hj_lt hj_odd_lt
      have hinst_eq : inst_j = inst_rl := by
        have : u[2 * j]'(by omega) = u[u₁.length]'hm_lt := by
          congr 1; omega
        rw [hj_cl, hm_eq] at this
        cases this
        rfl
      rw [hinst_eq] at hj_rl
      have h2 := two_le_countOcc_of_getElem_eq hj_odd_lt hodd (by omega) hj_rl hrl
      omega

/-- FIFO claiming guarantee in `M^{seq}` (`main.tex:294, 432`): for every used resource `r`, the
projected sequence of claim events on `r` is the FIFO instantiation of some prefix of `ρ_r(seq)`. -/
theorem systemAutomaton_fifo_claiming (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (systemAutomaton spec seq).language)
    {r : spec.Resource} (hr : r ∈ usedResources spec seq) :
    ∃ ωx ∈ (reduceDispatchingSeq spec seq r).prefixes,
      projectWord (claimingAutomaton spec seq r).alphabet w =
        instantiateClaims spec r ωx := by
  have hclaim := ((mem_language_systemAutomaton_iff spec seq w).mp hw).2.2.1 r hr
  exact (mem_language_claimingAutomaton_iff spec seq r _).mp hclaim

/-- Action-while-claimed guarantee in `M^{seq}` (`main.tex:250, 295`): whenever an action
`(Act̃, a, p)` occurs in a trace `w₁ ++ [(Act̃, a, p)] ++ w₂ ∈ L(M^{seq})`, the activity instance
`Act̃` has already claimed resource `R(p)` in `w₁`, has not yet released it in `w₁`, and is the
exact current holder of `R(p)` (the projection of `w₁` onto `A_{R(p)}` has odd length and ends
with `(Act̃, cl, R(p))`). -/
theorem systemAutomaton_action_while_claimed (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) {w₁ w₂ : List (LSATEvent spec)}
    {inst : ActivityInstance spec.ActivityId} {a : spec.Action} {p : spec.Periph}
    (hw : w₁ ++ LSATEvent.action inst a p :: w₂ ∈ (systemAutomaton spec seq).language) :
    LSATEvent.resource inst .cl (spec.resourceOf p) ∈ w₁ ∧
    LSATEvent.resource inst .rl (spec.resourceOf p) ∉ w₁ ∧
    spec.resourceOf p ∈ usedResources spec seq ∧
    let u₁ := projectWord (availabilityAutomaton spec seq (spec.resourceOf p)).alphabet w₁
    Odd u₁.length ∧
    ∃ hpos : 0 < u₁.length,
      u₁[u₁.length - 1]'(by omega) = LSATEvent.resource inst .cl (spec.resourceOf p) := by
  have hmem_a : LSATEvent.action inst a p ∈ (systemAutomaton spec seq).alphabet :=
    (systemAutomaton spec seq).mem_alphabet_of_mem_language hw _ (by simp)
  rcases (mem_systemAutomaton_alphabet_iff spec seq _).mp hmem_a with
    ⟨_, _, _, _, h1 | h2⟩ | ⟨inst', hinst', n, a', p', hlab, heq⟩
  · cases h1
  · cases h2
  · cases heq
    have hinst : inst ∈ usedActivityInstances seq := hinst'
    have hr_act : spec.resourceOf p ∈ (spec.activity inst.act).usedResources :=
      (spec.activity inst.act).resourceOf_mem_usedResources_of_action hlab
    have hr : spec.resourceOf p ∈ usedResources spec seq :=
      (mem_usedResources_iff spec seq _).mpr
        ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst, hr_act⟩
    have ha_in_B : LSATEvent.action inst a p ∈ (activityAutomaton spec inst).alphabet :=
      (mem_activityAutomaton_alphabet_iff spec inst _).mpr ⟨n, by rw [hlab, nodeEvent_action]⟩
    have hcl_in_B : LSATEvent.resource inst .cl (spec.resourceOf p) ∈
        (activityAutomaton spec inst).alphabet := by
      obtain ⟨c, hc⟩ :=
        ((spec.activity inst.act).mem_usedResources_iff_exists_claim _).mp hr_act
      exact (mem_activityAutomaton_alphabet_iff spec inst _).mpr
        ⟨c, by rw [hc, nodeEvent_resource]⟩
    have hrl_in_B : LSATEvent.resource inst .rl (spec.resourceOf p) ∈
        (activityAutomaton spec inst).alphabet := by
      obtain ⟨l, hl⟩ :=
        ((spec.activity inst.act).mem_usedResources_iff_exists_release _).mp hr_act
      exact (mem_activityAutomaton_alphabet_iff spec inst _).mpr
        ⟨l, by rw [hl, nodeEvent_resource]⟩
    have hB_lang : projectWord (activityAutomaton spec inst).alphabet
          (w₁ ++ LSATEvent.action inst a p :: w₂) ∈ (activityAutomaton spec inst).language :=
      ((mem_language_systemAutomaton_iff spec seq _).mp hw).2.2.2.1 inst hinst
    rw [projectWord_append, projectWord_cons_of_mem ha_in_B] at hB_lang
    -- Release has not occurred in `w₁`
    have hrl_not_w₁ : LSATEvent.resource inst .rl (spec.resourceOf p) ∉ w₁ := by
      intro hmem
      have hmem' : LSATEvent.resource inst .rl (spec.resourceOf p) ∈
          projectWord (activityAutomaton spec inst).alphabet w₁ :=
        mem_projectWord_iff.mpr ⟨hmem, hrl_in_B⟩
      exact activityAutomaton_action_before_release spec inst hB_lang hmem'
    -- Claim HAS occurred in `w₁`: consider the prefix `w₁ ++ [action]` in `B_{inst}`
    have hpref_B : projectWord (activityAutomaton spec inst).alphabet w₁ ++
          [LSATEvent.action inst a p] ∈ (activityAutomaton spec inst).language := by
      refine (activityAutomaton spec inst).language_prefix_closed ?_ hB_lang
      refine ⟨projectWord (activityAutomaton spec inst).alphabet w₂, ?_⟩
      simp [List.append_assoc]
    obtain ⟨b₁, b₂, hb_split, ha_in_b₂⟩ :=
      activityAutomaton_claim_before_action spec inst hpref_B (a := a) (p := p) (by simp)
    have hcl_in_proj_w₁ : LSATEvent.resource inst .cl (spec.resourceOf p) ∈
        projectWord (activityAutomaton spec inst).alphabet w₁ := by
      have hcl_in : LSATEvent.resource inst .cl (spec.resourceOf p) ∈
          projectWord (activityAutomaton spec inst).alphabet w₁ ++ [LSATEvent.action inst a p] := by
        rw [hb_split]; simp
      simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hcl_in
      exact hcl_in
    have hcl_in_w₁ : LSATEvent.resource inst .cl (spec.resourceOf p) ∈ w₁ :=
      (mem_projectWord_iff.mp hcl_in_proj_w₁).1
    -- Now examine `u₁` on prefix `w₁ ∈ L(M^{seq})`
    have hw₁ : w₁ ∈ (systemAutomaton spec seq).language :=
      (systemAutomaton spec seq).language_prefix_closed (List.prefix_append w₁ _) hw
    refine ⟨hcl_in_w₁, hrl_not_w₁, hr, ?_⟩
    set r := spec.resourceOf p
    set u₁ := projectWord (availabilityAutomaton spec seq r).alphabet w₁
    have hu₁_lang : u₁ ∈ (availabilityAutomaton spec seq r).language :=
      ((mem_language_systemAutomaton_iff spec seq w₁).mp hw₁).2.1 r hr
    have hcl_in_A : LSATEvent.resource inst .cl r ∈ (availabilityAutomaton spec seq r).alphabet :=
      (mem_availabilityAutomaton_alphabet_iff spec seq r _).mpr ⟨inst, hinst, hr_act, Or.inl rfl⟩
    have hcl_in_u₁ : LSATEvent.resource inst .cl r ∈ u₁ :=
      mem_projectWord_iff.mpr ⟨hcl_in_w₁, hcl_in_A⟩
    obtain ⟨m, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hcl_in_u₁
    have hm_even : Even m := by
      by_contra hne
      obtain ⟨_, hbad⟩ :=
        (availabilityAutomaton_alternates spec seq r hu₁_lang m hm_lt).2
          (Nat.not_even_iff_odd.mp hne)
      rw [hm_eq] at hbad
      cases hbad
    obtain ⟨k, hk⟩ := hm_even
    have hm_eq2 : m = 2 * k := by omega
    have hnot_odd : ¬ (2 * k + 1 < u₁.length) := by
      intro hodd
      obtain ⟨inst_k, hk_cl, hk_rl⟩ := systemAutomaton_mutual_exclusion spec seq hw₁ hr k hodd
      have hinst_eq : inst_k = inst := by
        have : u₁[2 * k]'(by omega) = u₁[m]'hm_lt := by congr 1; omega
        rw [hk_cl, hm_eq] at this
        cases this
        rfl
      rw [hinst_eq] at hk_rl
      exact hrl_not_w₁ (mem_projectWord_iff.mp (List.mem_of_getElem hk_rl)).1
    have hlen_eq : u₁.length = 2 * k + 1 := by
      have : 2 * k < u₁.length := hm_eq2 ▸ hm_lt
      omega
    have hpos : 0 < u₁.length := by omega
    refine ⟨⟨k, hlen_eq⟩, hpos, ?_⟩
    have hidx : u₁.length - 1 = m := by omega
    simpa [u₁, r, hidx] using hm_eq

/-! ### Finite-prefix localization and Section 3.7 invariance theorems -/

/-- Helper: extract the resource from a claim event, or `none` otherwise. -/
private def claimResource? (spec : LSATSpec.{u}) : LSATEvent spec → Option spec.Resource
  | .resource _ .cl r => some r
  | _ => none

/-- Finite-prefix localization of `M^{seq}`: every finite trace `w ∈ L(M^{seq₁})` depends only on
a single finite prefix `v ∈ prefix(seq₁)`, so `w ∈ L(M^{seq₂})` for every dispatching sequence
`seq₂` sharing the prefix `v`. -/
theorem exists_prefix_transfer_systemAutomaton (spec : LSATSpec.{u})
    (seq₁ : DispatchingSeq spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (systemAutomaton spec seq₁).language) :
    ∃ v ∈ seq₁.prefixes, ∀ seq₂ : DispatchingSeq spec.ActivityId,
      v ∈ seq₂.prefixes → w ∈ (systemAutomaton spec seq₂).language := by
  classical
  obtain ⟨hall₁, havail₁, hclaim₁, hact₁, hperiph₁⟩ :=
    (mem_language_systemAutomaton_iff spec seq₁ w).mp hw
  -- Finite set of resources that have a claim event in `w`
  let Rw : Finset spec.Resource := (w.filterMap (claimResource? spec)).toFinset
  have hmem_Rw : ∀ r, r ∈ Rw ↔ ∃ inst, LSATEvent.resource inst .cl r ∈ w := by
    intro r
    simp only [Rw, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨e, he, hcr⟩
      cases e with
      | action _ _ _ => cases hcr
      | resource inst op r' =>
        cases op with
        | cl =>
          simp only [claimResource?, Option.some.injEq] at hcr
          subst hcr
          exact ⟨inst, he⟩
        | rl => cases hcr
    · rintro ⟨inst, he⟩
      exact ⟨.resource inst .cl r, he, rfl⟩
  -- For every resource `r ∈ Rw`, pick a prefix `v_r ∈ seq₁.prefixes` witnessing `C_r`'s run
  have hRw_used : ∀ r ∈ Rw, r ∈ usedResources spec seq₁ := by
    intro r hr
    obtain ⟨inst, he⟩ := (hmem_Rw r).mp hr
    rcases (mem_systemAutomaton_alphabet_iff spec seq₁ _).mp (hall₁ _ he) with
      ⟨inst', hinst', r', hr', hcl | hrl⟩ | ⟨_, _, _, _, _, _, hbad⟩
    · cases hcl
      exact (mem_usedResources_iff spec seq₁ r).mpr
        ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst', hr'⟩
    · cases hrl
    · cases hbad
  have hclaim_pref : ∀ r : { r // r ∈ Rw },
      ∃ v_r ∈ seq₁.prefixes,
        projectWord (claimingAutomaton spec seq₁ r.1).alphabet w =
          instantiateClaims spec r.1 (reduceSeq spec r.1 v_r) := by
    intro r
    have hru := hRw_used r.1 r.2
    obtain ⟨ω_r, hω_r, hw_eq⟩ := (mem_language_claimingAutomaton_iff spec seq₁ r.1 _).mp
      (hclaim₁ r.1 hru)
    rw [prefixes_reduceDispatchingSeq] at hω_r
    obtain ⟨v_r, hv_r, hred⟩ := hω_r
    exact ⟨v_r, hv_r, hred ▸ hw_eq⟩
  choose v_r hv_r_mem hv_r_eq using hclaim_pref
  -- Take a single finite upper bound `v ∈ seq₁.prefixes` for all `v_r` (`r ∈ Rw`)
  let prefSet : Finset (List spec.ActivityId) :=
    Rw.attach.image (fun r ↦ v_r r)
  have hprefSet : ∀ u ∈ prefSet, u ∈ seq₁.prefixes := by
    intro u hu
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
    exact hv_r_mem r
  obtain ⟨v, hv_mem, hv_ub⟩ := seq₁.prefixes_finite_sup prefSet hprefSet
  refine ⟨v, hv_mem, fun seq₂ hv₂ ↦ ?_⟩
  -- Helper: every activity instance occurring in `w` belongs to `usedActivityInstances seq₂`
  have hinst_transfer : ∀ inst ∈ usedActivityInstances seq₁,
      (∃ e ∈ w, e ∈ (activityAutomaton spec inst).alphabet) →
      inst ∈ usedActivityInstances seq₂ := by
    intro inst hinst₁ ⟨e, he_w, he_B⟩
    have he_projB : e ∈ projectWord (activityAutomaton spec inst).alphabet w :=
      mem_projectWord_iff.mpr ⟨he_w, he_B⟩
    obtain ⟨r, hr_act, hcl_projB⟩ :=
      activityAutomaton_event_implies_claim spec inst (hact₁ inst hinst₁) he_projB
    have hcl_w : LSATEvent.resource inst .cl r ∈ w := (mem_projectWord_iff.mp hcl_projB).1
    have hr_Rw : r ∈ Rw := (hmem_Rw r).mpr ⟨inst, hcl_w⟩
    have hcl_C₁ : LSATEvent.resource inst .cl r ∈ (claimingAutomaton spec seq₁ r).alphabet :=
      (mem_claimingAutomaton_alphabet_iff spec seq₁ r _).mpr ⟨inst, hinst₁, hr_act, rfl⟩
    have hcl_projC : LSATEvent.resource inst .cl r ∈
        projectWord (claimingAutomaton spec seq₁ r).alphabet w :=
      mem_projectWord_iff.mpr ⟨hcl_w, hcl_C₁⟩
    rw [hv_r_eq ⟨r, hr_Rw⟩] at hcl_projC
    have hcnt : inst.index ≤ countOcc inst.act (reduceSeq spec r (v_r ⟨r, hr_Rw⟩)) :=
      index_le_countOcc_of_mem_instantiateClaims spec r hcl_projC
    rw [countOcc_reduceSeq_of_mem spec hr_act] at hcnt
    have hpre : v_r ⟨r, hr_Rw⟩ <+: v :=
      hv_ub _ (Finset.mem_image.mpr ⟨⟨r, hr_Rw⟩, Finset.mem_attach _ _, rfl⟩)
    have hcnt_v : inst.index ≤ countOcc inst.act v :=
      hcnt.trans (countOcc_le_of_isPrefix inst.act hpre)
    exact (mem_usedActivityInstances_iff_exists_prefix seq₂ inst).mpr ⟨v, hv₂, hcnt_v⟩
  -- Every event `e ∈ w` belongs to `(systemAutomaton spec seq₂).alphabet`
  have hall₂ : ∀ e ∈ w, e ∈ (systemAutomaton spec seq₂).alphabet := by
    intro e he_w
    rcases (mem_systemAutomaton_alphabet_iff spec seq₁ e).mp (hall₁ e he_w) with
      ⟨inst, hinst₁, r, hr_act, rfl | rfl⟩ | ⟨inst, hinst₁, n, a, p, hlab, rfl⟩
    · have he_B : LSATEvent.resource inst .cl r ∈ (activityAutomaton spec inst).alphabet := by
        obtain ⟨c, hc⟩ := ((spec.activity inst.act).mem_usedResources_iff_exists_claim r).mp hr_act
        exact (mem_activityAutomaton_alphabet_iff spec inst _).mpr
          ⟨c, by rw [hc, nodeEvent_resource]⟩
      have hinst₂ := hinst_transfer inst hinst₁ ⟨_, he_w, he_B⟩
      exact (mem_systemAutomaton_alphabet_iff spec seq₂ _).mpr
        (Or.inl ⟨inst, hinst₂, r, hr_act, Or.inl rfl⟩)
    · have he_B : LSATEvent.resource inst .rl r ∈ (activityAutomaton spec inst).alphabet := by
        obtain ⟨l, hl⟩ :=
        ((spec.activity inst.act).mem_usedResources_iff_exists_release r).mp hr_act
        exact (mem_activityAutomaton_alphabet_iff spec inst _).mpr
          ⟨l, by rw [hl, nodeEvent_resource]⟩
      have hinst₂ := hinst_transfer inst hinst₁ ⟨_, he_w, he_B⟩
      exact (mem_systemAutomaton_alphabet_iff spec seq₂ _).mpr
        (Or.inl ⟨inst, hinst₂, r, hr_act, Or.inr rfl⟩)
    · have he_B : LSATEvent.action inst a p ∈ (activityAutomaton spec inst).alphabet :=
        (mem_activityAutomaton_alphabet_iff spec inst _).mpr
          ⟨n, by rw [hlab, nodeEvent_action]⟩
      have hinst₂ := hinst_transfer inst hinst₁ ⟨_, he_w, he_B⟩
      exact (mem_systemAutomaton_alphabet_iff spec seq₂ _).mpr
        (Or.inr ⟨inst, hinst₂, n, a, p, hlab, rfl⟩)
  -- Helper: for any `e ∈ w`, `e` belongs to a resource/peripheral alphabet in `seq₂` iff in `seq₁`
  have havail_iff : ∀ r e, e ∈ w →
      (e ∈ (availabilityAutomaton spec seq₂ r).alphabet ↔
        e ∈ (availabilityAutomaton spec seq₁ r).alphabet) := by
    intro r e he_w
    constructor
    · intro h2
      obtain ⟨inst, _, hr_act, hkind⟩ :=
        (mem_availabilityAutomaton_alphabet_iff spec seq₂ r e).mp h2
      rcases (mem_systemAutomaton_alphabet_iff spec seq₁ e).mp (hall₁ e he_w) with
        ⟨inst₁, hinst₁, r₁, hr₁, hkind₁⟩ | ⟨_, _, _, _, _, _, hbad⟩
      · rcases hkind with rfl | rfl
        · rcases hkind₁ with hcl | hrl
          · cases hcl
            exact (mem_availabilityAutomaton_alphabet_iff spec seq₁ r _).mpr
              ⟨inst, hinst₁, hr_act, Or.inl rfl⟩
          · cases hrl
        · rcases hkind₁ with hcl | hrl
          · cases hcl
          · cases hrl
            exact (mem_availabilityAutomaton_alphabet_iff spec seq₁ r _).mpr
              ⟨inst, hinst₁, hr_act, Or.inr rfl⟩
      · rcases hkind with rfl | rfl <;> cases hbad
    · intro h1
      obtain ⟨inst, _, hr_act, hkind⟩ :=
        (mem_availabilityAutomaton_alphabet_iff spec seq₁ r e).mp h1
      rcases (mem_systemAutomaton_alphabet_iff spec seq₂ e).mp (hall₂ e he_w) with
        ⟨inst₂, hinst₂, r₂, hr₂, hkind₂⟩ | ⟨_, _, _, _, _, _, hbad⟩
      · rcases hkind with rfl | rfl
        · rcases hkind₂ with hcl | hrl
          · cases hcl
            exact (mem_availabilityAutomaton_alphabet_iff spec seq₂ r _).mpr
              ⟨inst, hinst₂, hr_act, Or.inl rfl⟩
          · cases hrl
        · rcases hkind₂ with hcl | hrl
          · cases hcl
          · cases hrl
            exact (mem_availabilityAutomaton_alphabet_iff spec seq₂ r _).mpr
              ⟨inst, hinst₂, hr_act, Or.inr rfl⟩
      · rcases hkind with rfl | rfl <;> cases hbad
  have hclaim_iff : ∀ r e, e ∈ w →
      (e ∈ (claimingAutomaton spec seq₂ r).alphabet ↔
        e ∈ (claimingAutomaton spec seq₁ r).alphabet) := by
    intro r e he_w
    constructor
    · intro h2
      obtain ⟨inst, _, hr_act, rfl⟩ :=
        (mem_claimingAutomaton_alphabet_iff spec seq₂ r e).mp h2
      rcases (mem_systemAutomaton_alphabet_iff spec seq₁ _).mp (hall₁ _ he_w) with
        ⟨inst₁, hinst₁, r₁, hr₁, h1 | h2⟩ | ⟨_, _, _, _, _, _, hbad⟩
      · cases h1
        exact (mem_claimingAutomaton_alphabet_iff spec seq₁ r _).mpr ⟨inst, hinst₁, hr_act, rfl⟩
      · cases h2
      · cases hbad
    · intro h1
      obtain ⟨inst, _, hr_act, rfl⟩ :=
        (mem_claimingAutomaton_alphabet_iff spec seq₁ r e).mp h1
      rcases (mem_systemAutomaton_alphabet_iff spec seq₂ _).mp (hall₂ _ he_w) with
        ⟨inst₂, hinst₂, r₂, hr₂, h1 | h2⟩ | ⟨_, _, _, _, _, _, hbad⟩
      · cases h1
        exact (mem_claimingAutomaton_alphabet_iff spec seq₂ r _).mpr ⟨inst, hinst₂, hr_act, rfl⟩
      · cases h2
      · cases hbad
  have hperiph_iff : ∀ p e, e ∈ w →
      (e ∈ (peripheralAutomaton spec seq₂ p).alphabet ↔
        e ∈ (peripheralAutomaton spec seq₁ p).alphabet) := by
    intro p e he_w
    constructor
    · intro h2
      obtain ⟨inst, _, n, a, hlab, rfl⟩ :=
        (mem_peripheralAutomaton_alphabet_iff spec seq₂ p e).mp h2
      rcases (mem_systemAutomaton_alphabet_iff spec seq₁ _).mp (hall₁ _ he_w) with
        ⟨_, _, _, _, h1 | h2⟩ | ⟨inst₁, hinst₁, n₁, a₁, p₁, hlab₁, heq⟩
      · cases h1
      · cases h2
      · cases heq
        exact (mem_peripheralAutomaton_alphabet_iff spec seq₁ p _).mpr
          ⟨inst, hinst₁, n, a, hlab, rfl⟩
    · intro h1
      obtain ⟨inst, _, n, a, hlab, rfl⟩ :=
        (mem_peripheralAutomaton_alphabet_iff spec seq₁ p e).mp h1
      rcases (mem_systemAutomaton_alphabet_iff spec seq₂ _).mp (hall₂ _ he_w) with
        ⟨_, _, _, _, h1 | h2⟩ | ⟨inst₂, hinst₂, n₂, a₂, p₂, hlab₂, heq⟩
      · cases h1
      · cases h2
      · cases heq
        exact (mem_peripheralAutomaton_alphabet_iff spec seq₂ p _).mpr
          ⟨inst, hinst₂, n, a, hlab, rfl⟩
  -- Verify all four component families of `M^{seq₂}`
  refine (mem_language_systemAutomaton_iff spec seq₂ w).mpr ⟨hall₂, ?_, ?_, ?_, ?_⟩
  · -- Availability automata `A_r`
    intro r hr₂
    by_cases hex : ∃ e ∈ w, e ∈ (availabilityAutomaton spec seq₂ r).alphabet
    · obtain ⟨e, he_w, he_A₂⟩ := hex
      have he_A₁ : e ∈ (availabilityAutomaton spec seq₁ r).alphabet :=
        (havail_iff r e he_w).mp he_A₂
      obtain ⟨inst, hinst₁, hr_act, _⟩ :=
        (mem_availabilityAutomaton_alphabet_iff spec seq₁ r e).mp he_A₁
      have hr₁ : r ∈ usedResources spec seq₁ :=
        (mem_usedResources_iff spec seq₁ r).mpr
          ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst₁, hr_act⟩
      have hproj_eq : projectWord (availabilityAutomaton spec seq₂ r).alphabet w =
          projectWord (availabilityAutomaton spec seq₁ r).alphabet w :=
        projectWord_congr (havail_iff r)
      rw [hproj_eq]
      refine availabilityAutomaton_transfer spec r (havail₁ r hr₁) (fun e' he' ↦ ?_)
      have hmem := mem_projectWord_iff.mp he'
      exact (havail_iff r e' hmem.1).mpr hmem.2
    · push Not at hex
      rw [projectWord_eq_nil hex]
      exact (Automaton.nil_mem_language_iff _).mpr
        (availabilityAutomaton_start_nonempty spec seq₂ r)
  · -- Claiming automata `C_r`
    intro r hr₂
    by_cases hex : ∃ e ∈ w, e ∈ (claimingAutomaton spec seq₂ r).alphabet
    · obtain ⟨e, he_w, he_C₂⟩ := hex
      obtain ⟨inst, _, _, rfl⟩ :=
        (mem_claimingAutomaton_alphabet_iff spec seq₂ r e).mp he_C₂
      have hr_Rw : r ∈ Rw := (hmem_Rw r).mpr ⟨inst, he_w⟩
      have hproj_eq : projectWord (claimingAutomaton spec seq₂ r).alphabet w =
          projectWord (claimingAutomaton spec seq₁ r).alphabet w :=
        projectWord_congr (hclaim_iff r)
      rw [hproj_eq, hv_r_eq ⟨r, hr_Rw⟩]
      have hpre : v_r ⟨r, hr_Rw⟩ <+: v :=
        hv_ub _ (Finset.mem_image.mpr ⟨⟨r, hr_Rw⟩, Finset.mem_attach _ _, rfl⟩)
      have hred_pre : reduceSeq spec r (v_r ⟨r, hr_Rw⟩) <+: reduceSeq spec r v :=
        reduceSeq_isPrefix_of_isPrefix spec r hpre
      have hred_v_mem : reduceSeq spec r v ∈ (reduceDispatchingSeq spec seq₂ r).prefixes := by
        rw [prefixes_reduceDispatchingSeq]
        exact ⟨v, hv₂, rfl⟩
      have hred_vr_mem :
          reduceSeq spec r (v_r ⟨r, hr_Rw⟩) ∈ (reduceDispatchingSeq spec seq₂ r).prefixes :=
        (reduceDispatchingSeq spec seq₂ r).prefixes_isPrefix_closed hred_pre hred_v_mem
      exact claimingAutomaton_transfer spec r rfl hred_vr_mem
    · push Not at hex
      rw [projectWord_eq_nil hex]
      exact (Automaton.nil_mem_language_iff _).mpr (claimingAutomaton_start_nonempty spec seq₂ r)
  · -- Activity automata `B_{Act̃}`
    intro inst hinst₂
    by_cases hex : ∃ e ∈ w, e ∈ (activityAutomaton spec inst).alphabet
    · obtain ⟨e, he_w, he_B⟩ := hex
      have hinst₁ : inst ∈ usedActivityInstances seq₁ := by
        obtain ⟨n, rfl⟩ := (mem_activityAutomaton_alphabet_iff spec inst e).mp he_B
        rcases (mem_systemAutomaton_alphabet_iff spec seq₁ _).mp (hall₁ _ he_w) with
          ⟨inst₁, hinst₁, _, _, h1 | h2⟩ | ⟨inst₁, hinst₁, _, _, _, _, heq⟩
        · cases hlab : (spec.activity inst.act).label n <;>
            simp only [hlab, nodeEvent_action, nodeEvent_resource, reduceCtorEq] at h1
          cases h1; exact hinst₁
        · cases hlab : (spec.activity inst.act).label n <;>
            simp only [hlab, nodeEvent_action, nodeEvent_resource, reduceCtorEq] at h2
          cases h2; exact hinst₁
        · cases hlab : (spec.activity inst.act).label n <;>
            simp only [hlab, nodeEvent_action, nodeEvent_resource, reduceCtorEq] at heq
          cases heq; exact hinst₁
      exact hact₁ inst hinst₁
    · push Not at hex
      rw [projectWord_eq_nil hex]
      exact (Automaton.nil_mem_language_iff _).mpr (activityAutomaton_start_nonempty spec inst)
  · -- Peripheral automata `Q_p`
    intro p hp₂
    by_cases hex : ∃ e ∈ w, e ∈ (peripheralAutomaton spec seq₂ p).alphabet
    · obtain ⟨e, he_w, he_Q₂⟩ := hex
      have he_Q₁ : e ∈ (peripheralAutomaton spec seq₁ p).alphabet :=
        (hperiph_iff p e he_w).mp he_Q₂
      obtain ⟨inst, hinst₁, n, a, hlab, _⟩ :=
        (mem_peripheralAutomaton_alphabet_iff spec seq₁ p e).mp he_Q₁
      have hp₁ : p ∈ usedPeripherals spec seq₁ :=
        (mem_usedPeripherals_iff spec seq₁ p).mpr
          ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst₁, n, a, hlab⟩
      have hproj_eq : projectWord (peripheralAutomaton spec seq₂ p).alphabet w =
          projectWord (peripheralAutomaton spec seq₁ p).alphabet w :=
        projectWord_congr (hperiph_iff p)
      rw [hproj_eq]
      refine peripheralAutomaton_transfer spec p hp₂ (hperiph₁ p hp₁) (fun e' he' ↦ ?_)
      have hmem := mem_projectWord_iff.mp he'
      exact (hperiph_iff p e' hmem.1).mpr hmem.2
    · push Not at hex
      rw [projectWord_eq_nil hex]
      exact (Automaton.nil_mem_language_iff _).mpr
        (peripheralAutomaton_start_nonempty spec seq₂ p hp₂)

/-- Dispatching sequences with identical prefix sets produce identical system languages
(`main.tex:717-718`). -/
theorem systemAutomaton_same_prefixes_language_eq (spec : LSATSpec.{u})
    {seq₁ seq₂ : DispatchingSeq spec.ActivityId} (h : seq₁.prefixes = seq₂.prefixes) :
    (systemAutomaton spec seq₁).language = (systemAutomaton spec seq₂).language := by
  ext w
  constructor
  · intro hw
    obtain ⟨v, hv, htr⟩ := exists_prefix_transfer_systemAutomaton spec seq₁ hw
    exact htr seq₂ (h ▸ hv)
  · intro hw
    obtain ⟨v, hv, htr⟩ := exists_prefix_transfer_systemAutomaton spec seq₂ hw
    exact htr seq₁ (h.symm ▸ hv)

/-- Concrete unrolling corollary (`main.tex:718`): `seq₁ = A₁ ; A₂ ; (A₁ ; A₂)^∞` and
`seq₂ = A₁ ; (A₂ ; A₁)^∞` yield identical system languages. -/
theorem systemAutomaton_unroll_language_eq (spec : LSATSpec.{u})
    (a₁ a₂ : spec.ActivityId) :
    (systemAutomaton spec ⟨[a₁, a₂], [a₁, a₂]⟩).language =
      (systemAutomaton spec ⟨[a₁], [a₂, a₁]⟩).language :=
  systemAutomaton_same_prefixes_language_eq spec (DispatchingSeq.prefixes_unroll_example a₁ a₂)

/-! ### Complete dispatching-sequence sets and combined automaton `M^{Seq}` -/

/-- Completeness of a set of dispatching sequences `Seq` for a dispatching automaton `D`
(Section 3.7, `main.tex:664`):
(1) every word in `L(D)` is a prefix of some `seq ∈ Seq`, and
(2) every prefix of every `seq ∈ Seq` lies in `L(D)`. -/
def IsCompleteFor {State : Type v} {α : Type u}
    (Seq : Set (DispatchingSeq α)) (D : Automaton State α) : Prop :=
  (∀ w ∈ D.language, ∃ seq ∈ Seq, w ∈ seq.prefixes) ∧
  (∀ seq ∈ Seq, ∀ w ∈ seq.prefixes, w ∈ D.language)

/-- Completeness of `Seq` for `D` is equivalent to `⋃_{seq ∈ Seq} prefix(seq) = L(D)`. -/
theorem isCompleteFor_iff_biUnion_eq {State : Type v} {α : Type u}
    (Seq : Set (DispatchingSeq α)) (D : Automaton State α) :
    IsCompleteFor Seq D ↔ (⋃ seq ∈ Seq, seq.prefixes) = (D.language : Set (List α)) := by
  constructor
  · rintro ⟨h1, h2⟩
    ext w
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨seq, hseq, hw⟩ ↦ h2 seq hseq w hw, fun hw ↦ h1 w hw⟩
  · intro hEq
    constructor
    · intro w hw
      have hw' : w ∈ ⋃ seq ∈ Seq, seq.prefixes := hEq.symm ▸ hw
      simpa only [Set.mem_iUnion, exists_prop] using hw'
    · intro seq hseq w hw
      have hw' : w ∈ ⋃ s ∈ Seq, s.prefixes := Set.mem_biUnion hseq hw
      exact hEq ▸ hw'

/-- State type `{ x^{seq} | x ∈ M^{seq}.X, seq ∈ Seq }` of `M^{Seq}` (`main.tex:707`). -/
abbrev CombinedSystemState (spec : LSATSpec.{u})
    (Seq : Set (DispatchingSeq spec.ActivityId)) : Type u :=
  (s : Seq) × SystemState spec s.1

/-- Combined system automaton `M^{Seq}` for a set of dispatching sequences `Seq`
(Section 3.7, `main.tex:704-711`), constructed as the tagged disjoint union of
`{M^{seq} | seq ∈ Seq}`. -/
def combinedSystemAutomaton (spec : LSATSpec.{u})
    (Seq : Set (DispatchingSeq spec.ActivityId)) :
    Automaton (CombinedSystemState spec Seq) (LSATEvent spec) :=
  disjointUnion (fun s : Seq ↦ systemAutomaton spec s.1)

/-- Membership in `L(M^{Seq})` holds iff `w ∈ L(M^{seq})` for some `seq ∈ Seq`
(`main.tex:713`). -/
theorem mem_language_combinedSystemAutomaton_iff (spec : LSATSpec.{u})
    (Seq : Set (DispatchingSeq spec.ActivityId)) (w : List (LSATEvent spec)) :
    w ∈ (combinedSystemAutomaton spec Seq).language ↔
      ∃ seq ∈ Seq, w ∈ (systemAutomaton spec seq).language := by
  unfold combinedSystemAutomaton
  rw [mem_language_disjointUnion_iff]
  exact ⟨fun ⟨⟨seq, hseq⟩, hw⟩ ↦ ⟨seq, hseq, hw⟩, fun ⟨seq, hseq, hw⟩ ↦ ⟨⟨seq, hseq⟩, hw⟩⟩

/-- Union language theorem for `M^{Seq}` (`main.tex:713`):
`L(M^{Seq}) = ⋃_{seq ∈ Seq} L(M^{seq})`. -/
theorem language_combinedSystemAutomaton (spec : LSATSpec.{u})
    (Seq : Set (DispatchingSeq spec.ActivityId)) :
    (combinedSystemAutomaton spec Seq).language =
      ⨆ seq ∈ Seq, (systemAutomaton spec seq).language := by
  ext w
  rw [mem_language_combinedSystemAutomaton_iff]
  exact (Language.mem_biSup Seq (fun seq ↦ (systemAutomaton spec seq).language) w).symm

/-- **Main Invariance Theorem** (Section 3.7, `main.tex:716`): for any dispatching automaton `D`
and any two sets of dispatching sequences `Seq₁, Seq₂` that are both complete for `D`, the
resulting combined automata `M^{Seq₁}` and `M^{Seq₂}` have the exact same language. -/
theorem language_combinedSystemAutomaton_eq_of_isCompleteFor {State : Type v}
    (spec : LSATSpec.{u}) (D : Automaton State spec.ActivityId)
    {Seq₁ Seq₂ : Set (DispatchingSeq spec.ActivityId)}
    (h₁ : IsCompleteFor Seq₁ D) (h₂ : IsCompleteFor Seq₂ D) :
    (combinedSystemAutomaton spec Seq₁).language =
      (combinedSystemAutomaton spec Seq₂).language := by
  ext w
  rw [mem_language_combinedSystemAutomaton_iff, mem_language_combinedSystemAutomaton_iff]
  constructor
  · rintro ⟨seq₁, hseq₁, hw₁⟩
    obtain ⟨v, hv₁, htr⟩ := exists_prefix_transfer_systemAutomaton spec seq₁ hw₁
    have hvD : v ∈ D.language := h₁.2 seq₁ hseq₁ v hv₁
    obtain ⟨seq₂, hseq₂, hv₂⟩ := h₂.1 v hvD
    exact ⟨seq₂, hseq₂, htr seq₂ hv₂⟩
  · rintro ⟨seq₂, hseq₂, hw₂⟩
    obtain ⟨v, hv₂, htr⟩ := exists_prefix_transfer_systemAutomaton spec seq₂ hw₂
    have hvD : v ∈ D.language := h₂.2 seq₂ hseq₂ v hv₂
    obtain ⟨seq₁, hseq₁, hv₁⟩ := h₁.1 v hvD
    exact ⟨seq₁, hseq₁, htr seq₁ hv₁⟩

end Papers.arxiv_2011_03249
