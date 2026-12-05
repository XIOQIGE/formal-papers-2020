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

public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2011_03249.Automata
public import Papers.arxiv_2011_03249.Specification

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Component Automata of the LSAT Behavioral Model

Formalizes Sections 3.4 ("Resource handler": availability automata `A_r` and claiming automata
`C_r`), 3.5 ("Resource controller": DAG postsets and activity automata `B_{Act̃}`), and 3.6
("Peripherals": unmovable and movable peripheral automata `Q_p`) of Thuijsman & Reniers,
*"Conversion of LSAT behavioral specifications to automata"* (`arXiv:2011.03249`).

## Main definitions

- `LSATEvent`, `nodeEvent`: action-level events `(Act^j, a, p)` and `(Act^j, cl/rl, r)`.
- `AvailabilityState`, `availabilityAutomaton`: resource availability automaton `A_r`
  (Section 3.4.1, `main.tex:399-413`).
- `reduceSeq`, `reduceDispatchingSeq`, `instantiateClaims`, `claimingAutomaton`: resource
  reduction `ρ_r`, FIFO claim instantiation, and claiming automaton `C_r`
  (Section 3.4.2, `main.tex:430-456`).
- `Activity.IsPostset`, `Activity.IsIterPostset`, `activityAutomaton`: DAG postsets (both
  order-theoretic and iterative-removal definitions) and activity instance automaton `B_{Act̃}`
  (Section 3.5, `main.tex:505-530`).
- `unmovablePeripheralAutomaton`, `movablePeripheralAutomaton`, `peripheralAutomaton`: peripheral
  automata `Q_p` for `p ∈ 𝒫_u` and `p ∈ 𝒫_m` (Section 3.6, `main.tex:580-609`).

## Main results

- `availabilityAutomaton_alternates`: strict alternation of claim and release events in `L(A_r)`.
- `prefixes_reduceDispatchingSeq`: `prefix(ρ_r(ω₁) ; (ρ_r(ω₂))^∞) = ρ_r '' prefix(ω₁ ; (ω₂)^∞)`.
- `claimingAutomaton_deterministic`, `claimingAutomaton_mtr_iff`: determinism and exact FIFO
  instantiation characterization of `C_r`.
- `Activity.isIterPostset_iff_isPostset`: equivalence of iterative-removal postsets and
  upward-closed postsets for every finite activity DAG (`main.tex:513-514`).
- `activityAutomaton_claim_before_action`, `activityAutomaton_claim_before_release`,
  `activityAutomaton_action_before_release`, `activityAutomaton_claim_at_most_once`,
  `activityAutomaton_release_at_most_once`: precedence and uniqueness guarantees of `B_{Act̃}`.
- `activityAutomaton_reaches_empty`: every finite activity DAG reaches `∅`.
- `unmovablePeripheralAutomaton_language_iff`, `peripheralAutomaton_transfer`: language and
  transfer characterizations for peripheral automata `Q_p`.
-/

public section

namespace Papers.arxiv_2011_03249

open Cslib Cslib.Automata

universe u

/-! ### Action-level events -/

/-- Action-level events of the LSAT behavioral model (Sections 3.4–3.6):
either an action execution `(Act^j, a, p)` or a resource claim/release `(Act^j, cl/rl, r)`. -/
inductive LSATEvent (spec : LSATSpec.{u}) where
  /-- Execution of action `a` on peripheral `p` by activity instance `inst`. -/
  | action (inst : ActivityInstance spec.ActivityId) (a : spec.Action) (p : spec.Periph)
  /-- Claim or release (`op`) of resource `r` by activity instance `inst`. -/
  | resource (inst : ActivityInstance spec.ActivityId) (op : ClaimOp) (r : spec.Resource)

/-- Converts a node label of an activity into the corresponding action-level event for a given
activity instance `inst` (`main.tex:525, 554-570`). -/
def nodeEvent (spec : LSATSpec.{u}) (inst : ActivityInstance spec.ActivityId) :
    NodeLabel spec.Action spec.Periph spec.Resource → LSATEvent spec
  | .action a p => .action inst a p
  | .resource r op => .resource inst op r

@[simp]
theorem nodeEvent_action (spec : LSATSpec.{u}) (inst : ActivityInstance spec.ActivityId)
    (a : spec.Action) (p : spec.Periph) :
    nodeEvent spec inst (.action a p) = .action inst a p := by
  simp only [nodeEvent]

@[simp]
theorem nodeEvent_resource (spec : LSATSpec.{u}) (inst : ActivityInstance spec.ActivityId)
    (r : spec.Resource) (op : ClaimOp) :
    nodeEvent spec inst (.resource r op) = .resource inst op r := by
  simp only [nodeEvent]

/-- `nodeEvent spec inst` is injective on node labels. -/
theorem nodeEvent_injective (spec : LSATSpec.{u}) (inst : ActivityInstance spec.ActivityId) :
    Function.Injective (nodeEvent spec inst) := by
  intro l₁ l₂ h
  cases l₁ <;> cases l₂ <;> simp only [nodeEvent_action, nodeEvent_resource, reduceCtorEq] at h
  · rcases h with ⟨_, rfl, rfl⟩; rfl
  · rcases h with ⟨_, rfl, rfl⟩; rfl

/-! ### Section 3.4.1: Resource availability automata `A_r` -/

/-- Two-state carrier `{released, claimed}` of a resource availability automaton
(`main.tex:403`). -/
inductive AvailabilityState where
  /-- Resource is available to be claimed. -/
  | released
  /-- Resource is currently held by an activity instance. -/
  | claimed
  deriving DecidableEq, Repr

/-- Resource availability automaton `A_r = (X, Σ, T, X₀)` for resource `r`
(Section 3.4.1, `main.tex:401-407`). -/
def availabilityAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (r : spec.Resource) : Automaton AvailabilityState (LSATEvent spec) where
  alphabet := { e | ∃ inst ∈ usedActivityInstances seq,
    r ∈ (spec.activity inst.act).usedResources ∧
    (e = .resource inst .cl r ∨ e = .resource inst .rl r) }
  start := { .released }
  Tr s e t := ∃ inst ∈ usedActivityInstances seq,
    r ∈ (spec.activity inst.act).usedResources ∧
    ((s = .released ∧ e = .resource inst .cl r ∧ t = .claimed) ∨
     (s = .claimed ∧ e = .resource inst .rl r ∧ t = .released))
  tr_mem_alphabet := by
    rintro s e t ⟨inst, hinst, hr, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩
    · exact ⟨inst, hinst, hr, Or.inl rfl⟩
    · exact ⟨inst, hinst, hr, Or.inr rfl⟩

/-- Alphabet membership characterization for `availabilityAutomaton`. -/
theorem mem_availabilityAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) (e : LSATEvent spec) :
    e ∈ (availabilityAutomaton spec seq r).alphabet ↔
      ∃ inst ∈ usedActivityInstances seq,
        r ∈ (spec.activity inst.act).usedResources ∧
        (e = .resource inst .cl r ∨ e = .resource inst .rl r) :=
  Iff.rfl

/-- Initial state characterization for `availabilityAutomaton`. -/
@[simp]
theorem mem_availabilityAutomaton_start_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) (s : AvailabilityState) :
    s ∈ (availabilityAutomaton spec seq r).start ↔ s = .released :=
  Iff.rfl

/-- Every availability automaton has a nonempty initial state set `{released}`. -/
theorem availabilityAutomaton_start_nonempty (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    (availabilityAutomaton spec seq r).start.Nonempty :=
  ⟨.released, rfl⟩

/-- Transition characterization for `availabilityAutomaton`. -/
theorem availabilityAutomaton_tr_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    (s : AvailabilityState) (e : LSATEvent spec) (t : AvailabilityState) :
    (availabilityAutomaton spec seq r).Tr s e t ↔
      ∃ inst ∈ usedActivityInstances seq,
        r ∈ (spec.activity inst.act).usedResources ∧
        ((s = .released ∧ e = .resource inst .cl r ∧ t = .claimed) ∨
         (s = .claimed ∧ e = .resource inst .rl r ∧ t = .released)) :=
  Iff.rfl

/-- Helper: parity of the reached state in `availabilityAutomaton` along any multistep run. -/
private theorem availabilityAutomaton_mtr_parity_aux (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    {s t : AvailabilityState} {w : List (LSATEvent spec)}
    (h : (availabilityAutomaton spec seq r).MTr s w t) :
    (s = .released → (t = .released ↔ Even w.length) ∧
      (∀ i (hi : i < w.length),
        (Even i → ∃ inst, w[i] = .resource inst .cl r) ∧
        (Odd i → ∃ inst, w[i] = .resource inst .rl r))) ∧
    (s = .claimed → (t = .released ↔ Odd w.length) ∧
      (∀ i (hi : i < w.length),
        (Even i → ∃ inst, w[i] = .resource inst .rl r) ∧
        (Odd i → ∃ inst, w[i] = .resource inst .cl r))) := by
  induction h with
  | @refl s₀ =>
    refine ⟨fun hs ↦ ⟨by simp [hs], fun i hi ↦ by simp at hi⟩,
      fun hs ↦ ⟨by simp [hs], fun i hi ↦ by simp at hi⟩⟩
  | @stepL s₁ e s₂ w' s₃ htr _ ih =>
    obtain ⟨inst, _, _, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := htr
    · refine ⟨fun _ ↦ ?_, fun h ↦ by cases h⟩
      obtain ⟨hpar, halt⟩ := ih.2 rfl
      refine ⟨by simpa [Nat.even_add_one, Nat.not_odd_iff_even] using hpar, fun i hi ↦ ?_⟩
      cases i with
      | zero =>
        exact ⟨fun _ ↦ ⟨inst, rfl⟩, fun hodd ↦ by simp at hodd⟩
      | succ j =>
        have hj : j < w'.length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨heven, hodd⟩ := halt j hj
        refine ⟨fun hje ↦ hodd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hje)),
          fun hjo ↦ heven (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hjo))⟩
    · refine ⟨fun h ↦ (by cases h), fun _ ↦ ?_⟩
      obtain ⟨hpar, halt⟩ := ih.1 rfl
      refine ⟨by simpa [Nat.odd_add_one, Nat.not_even_iff_odd] using hpar, fun i hi ↦ ?_⟩
      cases i with
      | zero =>
        exact ⟨fun _ ↦ ⟨inst, rfl⟩, fun hodd ↦ by simp at hodd⟩
      | succ j =>
        have hj : j < w'.length := Nat.lt_of_succ_lt_succ hi
        obtain ⟨heven, hodd⟩ := halt j hj
        refine ⟨fun hje ↦ hodd (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hje)),
          fun hjo ↦ heven (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hjo))⟩

/-- Strict alternation of claim and release events in `L(A_r)` (`main.tex:400, 409-411`):
even positions are claims of `r` and odd positions are releases of `r`. -/
theorem availabilityAutomaton_alternates (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    {w : List (LSATEvent spec)} (hw : w ∈ (availabilityAutomaton spec seq r).language)
    (i : ℕ) (hi : i < w.length) :
    (Even i → ∃ inst, w[i] = .resource inst .cl r) ∧
    (Odd i → ∃ inst, w[i] = .resource inst .rl r) := by
  obtain ⟨s₀, hs₀, sₜ, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  rw [mem_availabilityAutomaton_start_iff] at hs₀
  exact ((availabilityAutomaton_mtr_parity_aux spec seq r hmtr).1 hs₀).2 i hi

/-- Reachability parity in `A_r`: starting from `released`, a trace reaches `released` iff it has
even length, and reaches `claimed` iff it has odd length. -/
theorem availabilityAutomaton_mtr_state_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    {w : List (LSATEvent spec)} {t : AvailabilityState}
    (h : (availabilityAutomaton spec seq r).MTr .released w t) :
    (t = .released ↔ Even w.length) ∧ (t = .claimed ↔ Odd w.length) := by
  have hrel := ((availabilityAutomaton_mtr_parity_aux spec seq r h).1 rfl).1
  refine ⟨hrel, ?_⟩
  cases t with
  | released =>
    simp only [reduceCtorEq, false_iff]
    exact Nat.not_odd_iff_even.mpr (hrel.mp rfl)
  | claimed =>
    simp only [true_iff]
    exact Nat.not_even_iff_odd.mp (fun he ↦ by cases hrel.mpr he)

/-- Language transfer for availability automata across dispatching sequences: any run of `A_r(seq₁)`
whose events all belong to `A_r(seq₂).alphabet` is also a run of `A_r(seq₂)`. -/
theorem availabilityAutomaton_transfer (spec : LSATSpec.{u})
    {seq₁ seq₂ : DispatchingSeq spec.ActivityId} (r : spec.Resource)
    {w : List (LSATEvent spec)}
    (hw : w ∈ (availabilityAutomaton spec seq₁ r).language)
    (hmem : ∀ e ∈ w, e ∈ (availabilityAutomaton spec seq₂ r).alphabet) :
    w ∈ (availabilityAutomaton spec seq₂ r).language := by
  obtain ⟨s₀, hs₀, sₜ, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  refine (Automaton.mem_language_iff _ _).mpr ⟨s₀, hs₀, sₜ, ?_⟩
  clear hw hs₀
  induction hmtr with
  | refl => exact .refl
  | @stepL s₁ e s₂ w' s₃ htr _ ih =>
    have he2 := hmem e (List.mem_cons_self ..)
    obtain ⟨inst₂, hinst₂, hr₂, hkind₂⟩ := he2
    obtain ⟨inst₁, _, _, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := htr
    · rcases hkind₂ with hcl | hrl
      · cases hcl
        exact .stepL ⟨inst₂, hinst₂, hr₂, Or.inl ⟨rfl, rfl, rfl⟩⟩
          (ih (fun e' he' ↦ hmem e' (List.mem_cons_of_mem _ he')))
      · cases hrl
    · rcases hkind₂ with hcl | hrl
      · cases hcl
      · cases hrl
        exact .stepL ⟨inst₂, hinst₂, hr₂, Or.inr ⟨rfl, rfl, rfl⟩⟩
          (ih (fun e' he' ↦ hmem e' (List.mem_cons_of_mem _ he')))

/-! ### Section 3.4.2: Resource reduction `ρ_r` and claiming automata `C_r` -/

/-- Resource reduction function `ρ_r` on finite activity sequences (Section 3.4.2,
`main.tex:435-441`): retains only activities that use resource `r`. -/
noncomputable def reduceSeq (spec : LSATSpec.{u}) (r : spec.Resource) :
    List spec.ActivityId → List spec.ActivityId
  | [] => []
  | act :: ω =>
    by
      classical
      exact if r ∈ (spec.activity act).usedResources then
        act :: reduceSeq spec r ω
      else
        reduceSeq spec r ω

@[simp]
theorem reduceSeq_nil (spec : LSATSpec.{u}) (r : spec.Resource) :
    reduceSeq spec r [] = [] := by
  simp only [reduceSeq]

@[simp]
theorem reduceSeq_cons_of_mem (spec : LSATSpec.{u}) {r : spec.Resource} {act : spec.ActivityId}
    (h : r ∈ (spec.activity act).usedResources) (ω : List spec.ActivityId) :
    reduceSeq spec r (act :: ω) = act :: reduceSeq spec r ω := by
  classical
  simp [reduceSeq, h]

@[simp]
theorem reduceSeq_cons_of_not_mem (spec : LSATSpec.{u}) {r : spec.Resource} {act : spec.ActivityId}
    (h : r ∉ (spec.activity act).usedResources) (ω : List spec.ActivityId) :
    reduceSeq spec r (act :: ω) = reduceSeq spec r ω := by
  classical
  simp [reduceSeq, h]

@[simp]
theorem reduceSeq_append (spec : LSATSpec.{u}) (r : spec.Resource)
    (ω₁ ω₂ : List spec.ActivityId) :
    reduceSeq spec r (ω₁ ++ ω₂) = reduceSeq spec r ω₁ ++ reduceSeq spec r ω₂ := by
  induction ω₁ with
  | nil => simp
  | cons act ω₁ ih =>
    by_cases h : r ∈ (spec.activity act).usedResources
    · simp [h, ih]
    · simp [h, ih]

@[simp]
theorem reduceSeq_seqPow (spec : LSATSpec.{u}) (r : spec.Resource)
    (ω : List spec.ActivityId) (n : ℕ) :
    reduceSeq spec r (seqPow ω n) = seqPow (reduceSeq spec r ω) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Membership in `ρ_r(ω)` holds iff `act ∈ ω` and `r ∈ R(act)`. -/
theorem mem_reduceSeq_iff (spec : LSATSpec.{u}) (r : spec.Resource)
    (ω : List spec.ActivityId) (act : spec.ActivityId) :
    act ∈ reduceSeq spec r ω ↔ act ∈ ω ∧ r ∈ (spec.activity act).usedResources := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    by_cases h : r ∈ (spec.activity a).usedResources
    · simp only [reduceSeq_cons_of_mem spec h, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hm, hr⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hm, hr⟩
      · rintro ⟨rfl | hm, hr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hr⟩
    · simp only [reduceSeq_cons_of_not_mem spec h, List.mem_cons, ih]
      constructor
      · rintro ⟨hm, hr⟩
        exact ⟨Or.inr hm, hr⟩
      · rintro ⟨rfl | hm, hr⟩
        · exact (h hr).elim
        · exact ⟨hm, hr⟩

/-- `ρ_r` preserves occurrence counts of every activity that uses `r`. -/
theorem countOcc_reduceSeq_of_mem (spec : LSATSpec.{u}) {r : spec.Resource}
    {act : spec.ActivityId} (hr : r ∈ (spec.activity act).usedResources)
    (ω : List spec.ActivityId) :
    countOcc act (reduceSeq spec r ω) = countOcc act ω := by
  induction ω with
  | nil => simp
  | cons a ω ih =>
    by_cases ha : r ∈ (spec.activity a).usedResources
    · rw [reduceSeq_cons_of_mem spec ha]
      by_cases heq : a = act
      · subst heq; simp [ih]
      · simp [countOcc_cons_of_ne heq, ih]
    · rw [reduceSeq_cons_of_not_mem spec ha]
      have hne : a ≠ act := fun h ↦ ha (h ▸ hr)
      simp [countOcc_cons_of_ne hne, ih]

/-- `ρ_r` is monotone with respect to list prefixes. -/
theorem reduceSeq_isPrefix_of_isPrefix (spec : LSATSpec.{u}) (r : spec.Resource)
    {ω₁ ω₂ : List spec.ActivityId} (h : ω₁ <+: ω₂) :
    reduceSeq spec r ω₁ <+: reduceSeq spec r ω₂ := by
  obtain ⟨t, rfl⟩ := h
  rw [reduceSeq_append]
  exact List.prefix_append _ _

/-- Every prefix of `ρ_r(ω)` is the `ρ_r`-image of some prefix of `ω`. -/
theorem exists_isPrefix_of_isPrefix_reduceSeq (spec : LSATSpec.{u}) (r : spec.Resource)
    {ω p : List spec.ActivityId} (hp : p <+: reduceSeq spec r ω) :
    ∃ u, u <+: ω ∧ reduceSeq spec r u = p := by
  induction ω generalizing p with
  | nil =>
    have hnil : p = [] := List.prefix_nil.mp (by simpa using hp)
    subst hnil
    exact ⟨[], List.nil_prefix, rfl⟩
  | cons a ω ih =>
    by_cases ha : r ∈ (spec.activity a).usedResources
    · rw [reduceSeq_cons_of_mem spec ha] at hp
      cases p with
      | nil => exact ⟨[], List.nil_prefix, rfl⟩
      | cons b p' =>
        obtain ⟨rfl, hp'⟩ := List.cons_prefix_cons.mp hp
        obtain ⟨u, hu, hru⟩ := ih hp'
        exact ⟨b :: u, List.cons_prefix_cons.mpr ⟨rfl, hu⟩, by simp [ha, hru]⟩
    · rw [reduceSeq_cons_of_not_mem spec ha] at hp
      obtain ⟨u, hu, hru⟩ := ih hp
      exact ⟨a :: u, List.cons_prefix_cons.mpr ⟨rfl, hu⟩, by simp [ha, hru]⟩

/-- Reduced dispatching sequence `seq_r = ρ_r(ω₁) ; (ρ_r(ω₂))^∞` (`main.tex:446`). -/
noncomputable def reduceDispatchingSeq (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (r : spec.Resource) : DispatchingSeq spec.ActivityId :=
  ⟨reduceSeq spec r seq.transient, reduceSeq spec r seq.periodic⟩

/-- Exact image characterization of reduced prefixes:
`prefix(ρ_r(ω₁) ; (ρ_r(ω₂))^∞) = ρ_r '' prefix(ω₁ ; (ω₂)^∞)`. -/
theorem prefixes_reduceDispatchingSeq (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    (reduceDispatchingSeq spec seq r).prefixes = reduceSeq spec r '' seq.prefixes := by
  ext p
  rw [DispatchingSeq.mem_prefixes_iff]
  constructor
  · rintro (htr | ⟨n, q, hq, rfl⟩)
    · obtain ⟨u, hu, hru⟩ := exists_isPrefix_of_isPrefix_reduceSeq spec r htr
      exact ⟨u, (DispatchingSeq.mem_prefixes_iff seq u).mpr (Or.inl hu), hru⟩
    · obtain ⟨u, hu, hru⟩ := exists_isPrefix_of_isPrefix_reduceSeq spec r hq
      refine ⟨seq.transient ++ seqPow seq.periodic n ++ u,
        (DispatchingSeq.mem_prefixes_iff seq _).mpr (Or.inr ⟨n, u, hu, rfl⟩), ?_⟩
      simp [reduceDispatchingSeq, hru]
  · rintro ⟨w, hw, rfl⟩
    rw [DispatchingSeq.mem_prefixes_iff] at hw
    rcases hw with htr | ⟨n, ωp, hωp, rfl⟩
    · exact Or.inl (reduceSeq_isPrefix_of_isPrefix spec r htr)
    · refine Or.inr ⟨n, reduceSeq spec r ωp, reduceSeq_isPrefix_of_isPrefix spec r hωp, ?_⟩
      simp [reduceDispatchingSeq]

/-- Every activity appearing in a prefix of `seq_r` uses resource `r`. -/
theorem mem_usedResources_of_mem_reduceDispatchingSeq_prefix (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    {ω : List spec.ActivityId} (hω : ω ∈ (reduceDispatchingSeq spec seq r).prefixes)
    {act : spec.ActivityId} (hact : act ∈ ω) :
    r ∈ (spec.activity act).usedResources := by
  rw [prefixes_reduceDispatchingSeq] at hω
  obtain ⟨u, _, rfl⟩ := hω
  exact ((mem_reduceSeq_iff spec r u act).mp hact).2

/-- Auxiliary recursive builder for `instantiateClaims`, tracking the prefix already processed. -/
private noncomputable def instantiateClaimsAux (spec : LSATSpec.{u}) (r : spec.Resource) :
    List spec.ActivityId → List spec.ActivityId → List (LSATEvent spec)
  | _, [] => []
  | acc, act :: rest =>
    .resource ⟨act, 1 + countOcc act acc, Nat.add_pos_left Nat.one_pos _⟩ .cl r ::
      instantiateClaimsAux spec r (acc ++ [act]) rest

private theorem instantiateClaimsAux_append (spec : LSATSpec.{u}) (r : spec.Resource)
    (acc ω₁ ω₂ : List spec.ActivityId) :
    instantiateClaimsAux spec r acc (ω₁ ++ ω₂) =
      instantiateClaimsAux spec r acc ω₁ ++ instantiateClaimsAux spec r (acc ++ ω₁) ω₂ := by
  induction ω₁ generalizing acc with
  | nil => simp [instantiateClaimsAux]
  | cons act ω₁ ih =>
    simp only [List.cons_append, instantiateClaimsAux, ih, List.append_assoc, List.nil_append]

private theorem length_instantiateClaimsAux (spec : LSATSpec.{u}) (r : spec.Resource)
    (acc ω : List spec.ActivityId) :
    (instantiateClaimsAux spec r acc ω).length = ω.length := by
  induction ω generalizing acc with
  | nil => simp [instantiateClaimsAux]
  | cons act ω ih => simp [instantiateClaimsAux, ih]

/-- The FIFO sequence of claim events on resource `r` corresponding to a finite activity sequence
`ω` (`main.tex:448-456`): each occurrence of `act` receives its 1-based instance number. -/
noncomputable def instantiateClaims (spec : LSATSpec.{u}) (r : spec.Resource)
    (ω : List spec.ActivityId) : List (LSATEvent spec) :=
  instantiateClaimsAux spec r [] ω

@[simp]
theorem instantiateClaims_nil (spec : LSATSpec.{u}) (r : spec.Resource) :
    instantiateClaims spec r [] = [] := by
  simp [instantiateClaims, instantiateClaimsAux]

@[simp]
theorem length_instantiateClaims (spec : LSATSpec.{u}) (r : spec.Resource)
    (ω : List spec.ActivityId) :
    (instantiateClaims spec r ω).length = ω.length :=
  length_instantiateClaimsAux spec r [] ω

/-- Snoc equation for `instantiateClaims` matching transitions of `C_r` (`main.tex:448`). -/
theorem instantiateClaims_append_singleton (spec : LSATSpec.{u}) (r : spec.Resource)
    (ω : List spec.ActivityId) (act : spec.ActivityId) :
    instantiateClaims spec r (ω ++ [act]) =
      instantiateClaims spec r ω ++
        [.resource ⟨act, 1 + countOcc act ω, Nat.add_pos_left Nat.one_pos _⟩ .cl r] := by
  unfold instantiateClaims
  rw [instantiateClaimsAux_append]
  simp [instantiateClaimsAux]

/-- Every claim event occurring in `instantiateClaims spec r ω` has
`inst.index ≤ countOcc inst.act ω`. -/
theorem index_le_countOcc_of_mem_instantiateClaims (spec : LSATSpec.{u}) (r : spec.Resource)
    {ω : List spec.ActivityId} {inst : ActivityInstance spec.ActivityId}
    (h : LSATEvent.resource inst .cl r ∈ instantiateClaims spec r ω) :
    inst.index ≤ countOcc inst.act ω := by
  induction ω using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ω act ih =>
    rw [instantiateClaims_append_singleton, List.mem_append, List.mem_singleton] at h
    rcases h with hpre | heq
    · exact (ih hpre).trans (countOcc_le_of_isPrefix inst.act (List.prefix_append ω [act]))
    · cases heq
      simp only [countOcc_append, countOcc_cons_self, countOcc_nil, zero_add]
      omega

/-- State type `prefix(seq_r)` of the resource claiming automaton `C_r` (`main.tex:446`). -/
abbrev ClaimingState (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (r : spec.Resource) : Type u :=
  { ω : List spec.ActivityId // ω ∈ (reduceDispatchingSeq spec seq r).prefixes }

/-- Resource claiming automaton `C_r = (X, Σ, T, X₀)` for resource `r`
(Section 3.4.2, `main.tex:443-450`). -/
def claimingAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (r : spec.Resource) : Automaton (ClaimingState spec seq r) (LSATEvent spec) where
  alphabet := { e | ∃ inst ∈ usedActivityInstances seq,
    r ∈ (spec.activity inst.act).usedResources ∧ e = .resource inst .cl r }
  start := { ⟨[], (reduceDispatchingSeq spec seq r).nil_mem_prefixes⟩ }
  Tr ωx e ωy := ∃ act : spec.ActivityId,
    ωy.1 = ωx.1 ++ [act] ∧
    e = .resource ⟨act, 1 + countOcc act ωx.1, Nat.add_pos_left Nat.one_pos _⟩ .cl r
  tr_mem_alphabet := by
    rintro ωx e ωy ⟨act, hstep, rfl⟩
    have hact_mem : act ∈ ωy.1 := by rw [hstep]; simp
    have hr : r ∈ (spec.activity act).usedResources :=
      mem_usedResources_of_mem_reduceDispatchingSeq_prefix spec seq r ωy.2 hact_mem
    have hinst : ⟨act, 1 + countOcc act ωx.1, Nat.add_pos_left Nat.one_pos _⟩ ∈
        usedActivityInstances seq := by
      rw [mem_usedActivityInstances_iff_exists_prefix]
      have hy : ωy.1 ∈ reduceSeq spec r '' seq.prefixes := by
        rw [← prefixes_reduceDispatchingSeq spec seq r]
        exact ωy.2
      obtain ⟨u, hu, hru⟩ := hy
      refine ⟨u, hu, ?_⟩
      rw [← countOcc_reduceSeq_of_mem spec hr u, hru, hstep, countOcc_append,
        countOcc_cons_self, countOcc_nil, zero_add]
      dsimp only
      omega
    exact ⟨⟨act, 1 + countOcc act ωx.1, Nat.add_pos_left Nat.one_pos _⟩, hinst, hr, rfl⟩

/-- Alphabet membership characterization for `claimingAutomaton`. -/
theorem mem_claimingAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) (e : LSATEvent spec) :
    e ∈ (claimingAutomaton spec seq r).alphabet ↔
      ∃ inst ∈ usedActivityInstances seq,
        r ∈ (spec.activity inst.act).usedResources ∧ e = .resource inst .cl r :=
  Iff.rfl

/-- Initial state characterization for `claimingAutomaton`. -/
@[simp]
theorem mem_claimingAutomaton_start_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    (ω : ClaimingState spec seq r) :
    ω ∈ (claimingAutomaton spec seq r).start ↔ ω.1 = [] := by
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

/-- Every claiming automaton has nonempty initial state set `{ε}`. -/
theorem claimingAutomaton_start_nonempty (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    (claimingAutomaton spec seq r).start.Nonempty :=
  ⟨⟨[], (reduceDispatchingSeq spec seq r).nil_mem_prefixes⟩, rfl⟩

/-- Transition characterization for `claimingAutomaton`. -/
theorem claimingAutomaton_tr_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    (ωx : ClaimingState spec seq r) (e : LSATEvent spec) (ωy : ClaimingState spec seq r) :
    (claimingAutomaton spec seq r).Tr ωx e ωy ↔
      ∃ act : spec.ActivityId,
        ωy.1 = ωx.1 ++ [act] ∧
        e = .resource ⟨act, 1 + countOcc act ωx.1, Nat.add_pos_left Nat.one_pos _⟩ .cl r :=
  Iff.rfl

/-- Every claiming automaton `C_r` is deterministic (`Cslib.LTS.Deterministic`). -/
theorem claimingAutomaton_deterministic (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    (claimingAutomaton spec seq r).toLTS.Deterministic := by
  refine ⟨fun s e t₁ t₂ h₁ h₂ ↦ ?_⟩
  obtain ⟨act₁, hs₁, rfl⟩ := h₁
  obtain ⟨act₂, hs₂, heq⟩ := h₂
  cases heq
  exact Subtype.ext (hs₁.trans hs₂.symm)

/-- Exact characterization of runs from `ε` in `C_r`: `⟨[], _⟩ —w→ ωx` iff
`w = instantiateClaims spec r ωx.1` (formalizing FIFO claim ordering, `main.tex:448-456`). -/
theorem claimingAutomaton_mtr_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    (w : List (LSATEvent spec)) (ωx : ClaimingState spec seq r) :
    (claimingAutomaton spec seq r).MTr
        ⟨[], (reduceDispatchingSeq spec seq r).nil_mem_prefixes⟩ w ωx ↔
      w = instantiateClaims spec r ωx.1 := by
  induction w using List.reverseRecOn generalizing ωx with
  | nil =>
    rw [LTS.MTr.nil_iff]
    constructor
    · intro h
      have hval : ωx.1 = [] := (congrArg Subtype.val h).symm
      rw [hval, instantiateClaims_nil]
    · intro h
      have hlen : ωx.1.length = 0 := by
        have := congrArg List.length h
        simpa using this.symm
      exact Subtype.ext (List.eq_nil_of_length_eq_zero hlen).symm
  | append_singleton w e ih =>
    rw [Automaton.mtr_append_singleton_iff]
    constructor
    · rintro ⟨ωi, hmtr, act, hstep, rfl⟩
      have hw := (ih ωi).mp hmtr
      rw [hstep, instantiateClaims_append_singleton, hw]
    · intro heq
      have hlen : ωx.1.length = w.length + 1 := by
        have := congrArg List.length heq
        simpa using this.symm
      have hne : ωx.1 ≠ [] := fun h ↦ by simp [h] at hlen
      rcases List.eq_nil_or_concat ωx.1 with hnil | ⟨ωi, act, hsplit⟩
      · exact (hne hnil).elim
      · rw [List.concat_eq_append] at hsplit
        have hωi_mem : ωi ∈ (reduceDispatchingSeq spec seq r).prefixes :=
          (reduceDispatchingSeq spec seq r).prefixes_isPrefix_closed
            (hsplit ▸ List.prefix_append ωi [act]) ωx.2
        rw [hsplit, instantiateClaims_append_singleton] at heq
        obtain ⟨hw_eq, he_eq⟩ := List.append_inj heq (by
          have hlen' : ωi.length + 1 = w.length + 1 := by simpa [hsplit] using hlen
          have : ωi.length = w.length := Nat.succ.inj hlen'
          simpa [length_instantiateClaims] using this.symm)
        have he_single :
            e = .resource ⟨act, 1 + countOcc act ωi, Nat.add_pos_left Nat.one_pos _⟩ .cl r :=
          List.singleton_injective he_eq
        refine ⟨⟨ωi, hωi_mem⟩, (ih ⟨ωi, hωi_mem⟩).mpr hw_eq, act, hsplit, he_single⟩

/-- Exact language characterization of `C_r`: `w ∈ L(C_r)` iff `w` is the FIFO claim instantiation
of some prefix `ωx ∈ prefix(seq_r)`. -/
theorem mem_language_claimingAutomaton_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource)
    (w : List (LSATEvent spec)) :
    w ∈ (claimingAutomaton spec seq r).language ↔
      ∃ ωx ∈ (reduceDispatchingSeq spec seq r).prefixes,
        w = instantiateClaims spec r ωx := by
  rw [Automaton.mem_language_iff]
  constructor
  · rintro ⟨s₀, hs₀, ωx, hmtr⟩
    have h0 : s₀ = ⟨[], (reduceDispatchingSeq spec seq r).nil_mem_prefixes⟩ :=
      Subtype.ext ((mem_claimingAutomaton_start_iff spec seq r s₀).mp hs₀)
    subst h0
    exact ⟨ωx.1, ωx.2, (claimingAutomaton_mtr_iff spec seq r w ωx).mp hmtr⟩
  · rintro ⟨ωx, hωx, hw⟩
    exact ⟨⟨[], (reduceDispatchingSeq spec seq r).nil_mem_prefixes⟩, rfl, ⟨ωx, hωx⟩,
      (claimingAutomaton_mtr_iff spec seq r w ⟨ωx, hωx⟩).mpr hw⟩

/-- Transfer of a claiming trace to `C_r(seq₂)` whenever the target reduced prefix belongs to
`prefix(seq₂_r)`. -/
theorem claimingAutomaton_transfer (spec : LSATSpec.{u})
    {seq₂ : DispatchingSeq spec.ActivityId} (r : spec.Resource)
    {w : List (LSATEvent spec)} {ωx : List spec.ActivityId}
    (hw : w = instantiateClaims spec r ωx)
    (hωx : ωx ∈ (reduceDispatchingSeq spec seq₂ r).prefixes) :
    w ∈ (claimingAutomaton spec seq₂ r).language :=
  (mem_language_claimingAutomaton_iff spec seq₂ r w).mpr ⟨ωx, hωx, hw⟩

/-! ### Section 3.5: DAG postsets and activity automata `B_{Act̃}` -/

namespace Activity

variable {hw : LSATHardware.{u}} {Node : Type u}

/-- Order-theoretic definition of a postset of an activity DAG `(N, →)` (Section 3.5,
`main.tex:514`): `N'` is a postset of `N` if for every `n ∉ N'` and `(m, n) ∈ →`, `m ∉ N'`. -/
def IsPostset (act : Activity hw Node) (N' : Set Node) : Prop :=
  ∀ ⦃m n : Node⦄, act.edge m n → n ∉ N' → m ∉ N'

/-- Characterization of `Activity.IsPostset`. -/
theorem isPostset_iff (act : Activity hw Node) (N' : Set Node) :
    act.IsPostset N' ↔ ∀ ⦃m n : Node⦄, act.edge m n → n ∉ N' → m ∉ N' :=
  Iff.rfl

/-- `N` (i.e. `Set.univ`) is a postset (`main.tex:515`). -/
theorem isPostset_univ (act : Activity hw Node) : act.IsPostset Set.univ :=
  fun _ _ _ h ↦ (h trivial).elim

/-- `∅` is a postset (`main.tex:515`). -/
theorem isPostset_empty (act : Activity hw Node) : act.IsPostset ∅ :=
  fun _ _ _ _ h ↦ h

/-- Postsets are upward-closed under the transitive closure `→⁺` of dependencies. -/
theorem isPostset_transGen (act : Activity hw Node) {N' : Set Node}
    (hN' : act.IsPostset N') {m n : Node} (h : Relation.TransGen act.edge m n)
    (hm : m ∈ N') : n ∈ N' := by
  induction h with
  | single he =>
    by_contra hn
    exact hN' he hn hm
  | tail _ he ih =>
    by_contra hn
    exact hN' he hn ih

/-- Removing a single node `n ∈ N'` from a postset `N'` yields a postset iff `n` has no
remaining incoming dependencies from `N'`. -/
theorem isPostset_diff_singleton_iff (act : Activity hw Node) {N' : Set Node}
    (hN' : act.IsPostset N') {n : Node} (hn : n ∈ N') :
    act.IsPostset (N' \ {n}) ↔ ∀ m ∈ N', ¬ act.edge m n := by
  constructor
  · intro hdiff m hm hedge
    have hnot : n ∉ N' \ {n} := fun h ↦ h.2 rfl
    have hmnot : m ∉ N' \ {n} := hdiff hedge hnot
    have hmeq : m = n := by
      by_contra hne
      exact hmnot ⟨hm, hne⟩
    subst hmeq
    exact act.acyclic.irrefl m (.single hedge)
  · intro hno u v hedge hv hu
    rcases hu with ⟨huN, hune⟩
    by_cases hveq : v = n
    · subst hveq
      exact hno u huN hedge
    · have hvN : v ∉ N' := fun hv' ↦ hv ⟨hv', hveq⟩
      exact hN' hedge hvN huN

/-- Operational definition of a postset by iteratively removing nodes with no remaining incoming
dependencies (`main.tex:513`). -/
inductive IsIterPostset (act : Activity hw Node) : Set Node → Prop where
  /-- The full node set `N` is reachable in zero removals. -/
  | univ : act.IsIterPostset Set.univ
  /-- Removing a node `n ∈ S` with no incoming edges from `S` preserves reachability. -/
  | remove {S : Set Node} {n : Node} :
      act.IsIterPostset S → n ∈ S → (∀ m ∈ S, ¬ act.edge m n) →
      act.IsIterPostset (S \ {n})

/-- Every operationally reachable postset is an order-theoretic postset (for any finite or
infinite DAG). -/
theorem isIterPostset_implies_isPostset (act : Activity hw Node) {N' : Set Node}
    (h : act.IsIterPostset N') : act.IsPostset N' := by
  induction h with
  | univ => exact act.isPostset_univ
  | remove _ hn hno ih =>
    exact (act.isPostset_diff_singleton_iff ih hn).mpr hno

/-- Helper: every nonempty finite set admits a minimal element under an acyclic relation. -/
private theorem exists_minimal_of_acyclic {α : Type u} {r : α → α → Prop}
    (hacyc : Relation.Acyclic r) (s : Finset α) (hs : s.Nonempty) :
    ∃ n ∈ s, ∀ m ∈ s, ¬ Relation.TransGen r m n := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hbt, hbmin⟩ := ih ht
      by_cases hab : Relation.TransGen r a b
      · refine ⟨a, Finset.mem_insert_self a t, fun m hm hma ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hmt
        · exact hacyc.irrefl m hma
        · exact hbmin m hmt (Relation.TransGen.trans hma hab)
      · refine ⟨b, Finset.mem_insert_of_mem hbt, fun m hm hmb ↦ ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hmt
        · exact hab hmb
        · exact hbmin m hmt hmb
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_singleton_self a, fun m hm hma ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hm
      subst hm
      exact hacyc.irrefl m hma

/-- Equivalence of the operational iterative-removal definition (`main.tex:513`) and the
order-theoretic definition (`main.tex:514`) of DAG postsets for every finite activity DAG. -/
theorem isIterPostset_iff_isPostset [Finite Node] (act : Activity hw Node) (N' : Set Node) :
    act.IsIterPostset N' ↔ act.IsPostset N' := by
  refine ⟨act.isIterPostset_implies_isPostset, fun hpost ↦ ?_⟩
  classical
  have : Fintype Node := Fintype.ofFinite Node
  have haux : ∀ k (S : Set Node), act.IsIterPostset S → N' ⊆ S →
      (Finset.univ.filter (fun x ↦ x ∈ S ∧ x ∉ N')).card = k →
      act.IsIterPostset N' := by
    intro k
    induction k with
    | zero =>
      intro S hS hsub hcard
      have hEq : S = N' := by
        ext x
        refine ⟨fun hx ↦ ?_, fun hx ↦ hsub hx⟩
        by_contra hxN
        have hmem : x ∈ Finset.univ.filter (fun y ↦ y ∈ S ∧ y ∉ N') :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hxN⟩
        have hpos : 0 < (Finset.univ.filter (fun y ↦ y ∈ S ∧ y ∉ N')).card :=
          Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      rwa [← hEq]
    | succ k ih =>
      intro S hS hsub hcard
      set D := Finset.univ.filter (fun x ↦ x ∈ S ∧ x ∉ N')
      have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨n, hnD, hnmin⟩ := exists_minimal_of_acyclic act.acyclic D hDne
      have hnS : n ∈ S := (Finset.mem_filter.mp hnD).2.1
      have hnN : n ∉ N' := (Finset.mem_filter.mp hnD).2.2
      have hno : ∀ m ∈ S, ¬ act.edge m n := by
        intro m hmS hedge
        by_cases hmN : m ∈ N'
        · exact hpost hedge hnN hmN
        · have hmD : m ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmS, hmN⟩
          exact hnmin m hmD (.single hedge)
      have hS' : act.IsIterPostset (S \ {n}) := .remove hS hnS hno
      have hsub' : N' ⊆ S \ {n} := fun x hx ↦
        ⟨hsub hx, fun hxe ↦ hnN (hxe ▸ hx)⟩
      have hfilt : Finset.univ.filter (fun x ↦ x ∈ S \ {n} ∧ x ∉ N') = D.erase n := by
        ext x
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_sdiff,
          Set.mem_singleton_iff, Finset.mem_erase]
        tauto
      have hcard' : (Finset.univ.filter (fun x ↦ x ∈ S \ {n} ∧ x ∉ N')).card = k := by
        rw [hfilt, Finset.card_erase_of_mem hnD]
        omega
      exact ih (S \ {n}) hS' hsub' (by convert hcard')
  exact haux _ Set.univ .univ (Set.subset_univ N') rfl

end Activity

/-- State type `{ N' | N' is a postset of N }` of the activity automaton `B_{Act̃}`
(`main.tex:524`). -/
abbrev ActivityState (spec : LSATSpec.{u}) (act : spec.ActivityId) : Type u :=
  { N' : Set (spec.ActNode act) // (spec.activity act).IsPostset N' }

/-- Activity automaton `B_{Act̃} = (X, Σ, T, X₀)` for activity instance `Act̃`
(Section 3.5, `main.tex:521-529`). Because `ActivityState` carries the postset invariant
`IsPostset`, every transition `(N', e, N' \ {n})` automatically satisfies `N' \ {n} ∈ X`,
enforcing both `T ⊆ X × Σ × X` (`main.tex:341`) and the DAG precedence semantics illustrated
in Figure 5 (`main.tex:533-577`). -/
def activityAutomaton (spec : LSATSpec.{u}) (inst : ActivityInstance spec.ActivityId) :
    Automaton (ActivityState spec inst.act) (LSATEvent spec) where
  alphabet := { e | ∃ n : spec.ActNode inst.act,
    e = nodeEvent spec inst ((spec.activity inst.act).label n) }
  start := { ⟨Set.univ, (spec.activity inst.act).isPostset_univ⟩ }
  Tr N' e N'' := ∃ n ∈ N'.1,
    e = nodeEvent spec inst ((spec.activity inst.act).label n) ∧
    N''.1 = N'.1 \ {n}
  tr_mem_alphabet := by
    rintro N' e N'' ⟨n, _, rfl, _⟩
    exact ⟨n, rfl⟩

/-- Alphabet membership characterization for `activityAutomaton`. -/
theorem mem_activityAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) (e : LSATEvent spec) :
    e ∈ (activityAutomaton spec inst).alphabet ↔
      ∃ n : spec.ActNode inst.act,
        e = nodeEvent spec inst ((spec.activity inst.act).label n) :=
  Iff.rfl

/-- Initial state characterization for `activityAutomaton`. -/
@[simp]
theorem mem_activityAutomaton_start_iff (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) (N' : ActivityState spec inst.act) :
    N' ∈ (activityAutomaton spec inst).start ↔ N'.1 = Set.univ := by
  constructor
  · intro h; exact congrArg Subtype.val h
  · intro h; exact Subtype.ext h

/-- Every activity automaton has nonempty initial state set `{N}`. -/
theorem activityAutomaton_start_nonempty (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) :
    (activityAutomaton spec inst).start.Nonempty :=
  ⟨⟨Set.univ, (spec.activity inst.act).isPostset_univ⟩, rfl⟩

/-- Transition characterization for `activityAutomaton`. -/
theorem activityAutomaton_tr_iff (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId)
    (N' : ActivityState spec inst.act) (e : LSATEvent spec)
    (N'' : ActivityState spec inst.act) :
    (activityAutomaton spec inst).Tr N' e N'' ↔
      ∃ n ∈ N'.1,
        e = nodeEvent spec inst ((spec.activity inst.act).label n) ∧
        N''.1 = N'.1 \ {n} :=
  Iff.rfl

/-- Multistep runs of `B_{Act̃}` monotonically shrink the remaining postset. -/
theorem activityAutomaton_mtr_subset (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId)
    {N₁ N₂ : ActivityState spec inst.act} {w : List (LSATEvent spec)}
    (h : (activityAutomaton spec inst).MTr N₁ w N₂) :
    N₂.1 ⊆ N₁.1 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | stepL htr _ ih =>
    obtain ⟨n, _, _, hdiff⟩ := htr
    exact ih.trans (hdiff ▸ Set.sdiff_subset)

/-- Every node removed during a multistep run of `B_{Act̃}` emits its event in the trace. -/
theorem activityAutomaton_mtr_mem_of_removed (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId)
    {N₁ N₂ : ActivityState spec inst.act} {w : List (LSATEvent spec)}
    (h : (activityAutomaton spec inst).MTr N₁ w N₂)
    {n : spec.ActNode inst.act} (hn₁ : n ∈ N₁.1) (hn₂ : n ∉ N₂.1) :
    nodeEvent spec inst ((spec.activity inst.act).label n) ∈ w := by
  induction h with
  | refl => exact (hn₂ hn₁).elim
  | @stepL S₁ e S₂ w' S₃ htr _ ih =>
    obtain ⟨m, hm, rfl, hdiff⟩ := htr
    by_cases heq : n = m
    · subst heq; exact List.mem_cons_self ..
    · have hnS₂ : n ∈ S₂.1 := hdiff ▸ ⟨hn₁, heq⟩
      exact List.mem_cons_of_mem _ (ih hnS₂ hn₂)

/-- Precedence along runs of `B_{Act̃}`: if `(m, n) ∈ →⁺` and `n` is executed along a run starting
at a state containing `m`, then `m`'s event appears strictly before `n`'s event in the trace. -/
theorem activityAutomaton_mtr_strict_precedence (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId)
    {N₁ N₂ : ActivityState spec inst.act} {w : List (LSATEvent spec)}
    (h : (activityAutomaton spec inst).MTr N₁ w N₂)
    {m n : spec.ActNode inst.act}
    (hprec : Relation.TransGen (spec.activity inst.act).edge m n)
    (hm₁ : m ∈ N₁.1) (hn₂ : n ∉ N₂.1) :
    ∃ w₁ w₂,
      w = w₁ ++ nodeEvent spec inst ((spec.activity inst.act).label m) :: w₂ ∧
      nodeEvent spec inst ((spec.activity inst.act).label n) ∈ w₂ := by
  induction h with
  | @refl S =>
    have hn₁ : n ∈ S.1 := (spec.activity inst.act).isPostset_transGen S.2 hprec hm₁
    exact (hn₂ hn₁).elim
  | @stepL S₁ e S₂ w' S₃ htr hmtr ih =>
    obtain ⟨k, hk, rfl, hdiff⟩ := htr
    by_cases hkm : k = m
    · subst hkm
      have hnm : n ≠ k := fun h ↦ (spec.activity inst.act).acyclic.irrefl k (h ▸ hprec)
      have hnS₁ : n ∈ S₁.1 := (spec.activity inst.act).isPostset_transGen S₁.2 hprec hk
      have hnS₂ : n ∈ S₂.1 := hdiff ▸ ⟨hnS₁, hnm⟩
      exact ⟨[], w', rfl, activityAutomaton_mtr_mem_of_removed spec inst hmtr hnS₂ hn₂⟩
    · have hmS₂ : m ∈ S₂.1 := hdiff ▸ ⟨hm₁, Ne.symm hkm⟩
      obtain ⟨w₁, w₂, hw', hn_in⟩ := ih hmS₂ hn₂
      exact ⟨nodeEvent spec inst ((spec.activity inst.act).label k) :: w₁, w₂,
        by simp [hw'], hn_in⟩

/-- Helper: if an event `e` occurs in a trace `w` of `B_{Act̃}` from `N₁` to `N₂`, then some node
`n ∈ N₁.1 \ N₂.1` carries event `e`. -/
theorem activityAutomaton_exists_removed_of_mem (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId)
    {N₁ N₂ : ActivityState spec inst.act} {w : List (LSATEvent spec)}
    (h : (activityAutomaton spec inst).MTr N₁ w N₂)
    {e : LSATEvent spec} (he : e ∈ w) :
    ∃ n ∈ N₁.1, n ∉ N₂.1 ∧ e = nodeEvent spec inst ((spec.activity inst.act).label n) := by
  induction h with
  | refl => cases he
  | @stepL S₁ e₀ S₂ w' S₃ htr hmtr ih =>
    obtain ⟨k, hk, rfl, hdiff⟩ := htr
    rcases List.mem_cons.mp he with rfl | hmem
    · have hknot : k ∉ S₃.1 := fun hk3 ↦
        (hdiff ▸ activityAutomaton_mtr_subset spec inst hmtr hk3).2 rfl
      exact ⟨k, hk, hknot, rfl⟩
    · obtain ⟨n, hnS₂, hnS₃, heq⟩ := ih hmem
      exact ⟨n, (hdiff ▸ hnS₂).1, hnS₃, heq⟩

/-- In any trace of `B_{Act̃}`, every action event `(Act̃, a, p)` is strictly preceded by the
corresponding resource claim `(Act̃, cl, R(p))` (`main.tex:250`). -/
theorem activityAutomaton_claim_before_action (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (activityAutomaton spec inst).language)
    {a : spec.Action} {p : spec.Periph}
    (he : LSATEvent.action inst a p ∈ w) :
    ∃ w₁ w₂,
      w = w₁ ++ LSATEvent.resource inst .cl (spec.resourceOf p) :: w₂ ∧
      LSATEvent.action inst a p ∈ w₂ := by
  obtain ⟨N₀, hN₀, Nₜ, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  rw [mem_activityAutomaton_start_iff] at hN₀
  obtain ⟨n, _, hnₜ, heq⟩ := activityAutomaton_exists_removed_of_mem spec inst hmtr he
  have hlab : (spec.activity inst.act).label n = .action a p :=
    nodeEvent_injective spec inst (by simpa using heq.symm)
  obtain ⟨⟨c, hc, hcn⟩, _⟩ :=
    (spec.activity inst.act).action_between_claim_release n a p hlab
  have hc₀ : c ∈ N₀.1 := by rw [hN₀]; trivial
  obtain ⟨w₁, w₂, hsplit, hin⟩ :=
    activityAutomaton_mtr_strict_precedence spec inst hmtr hcn hc₀ hnₜ
  rw [hc, nodeEvent_resource] at hsplit
  rw [hlab, nodeEvent_action] at hin
  exact ⟨w₁, w₂, hsplit, hin⟩

/-- In any trace of `B_{Act̃}`, every release event `(Act̃, rl, r)` is strictly preceded by the
corresponding claim event `(Act̃, cl, r)` (`main.tex:252`). -/
theorem activityAutomaton_claim_before_release (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (activityAutomaton spec inst).language) {r : spec.Resource}
    (he : LSATEvent.resource inst .rl r ∈ w) :
    ∃ w₁ w₂,
      w = w₁ ++ LSATEvent.resource inst .cl r :: w₂ ∧
      LSATEvent.resource inst .rl r ∈ w₂ := by
  obtain ⟨N₀, hN₀, Nₜ, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  rw [mem_activityAutomaton_start_iff] at hN₀
  obtain ⟨l, _, hlₜ, heq⟩ := activityAutomaton_exists_removed_of_mem spec inst hmtr he
  have hlab : (spec.activity inst.act).label l = .resource r .rl :=
    nodeEvent_injective spec inst (by simpa using heq.symm)
  obtain ⟨c, hc, hcl⟩ := (spec.activity inst.act).release_preceded_by_claim l r hlab
  have hc₀ : c ∈ N₀.1 := by rw [hN₀]; trivial
  obtain ⟨w₁, w₂, hsplit, hin⟩ :=
    activityAutomaton_mtr_strict_precedence spec inst hmtr hcl hc₀ hlₜ
  rw [hc, nodeEvent_resource] at hsplit
  rw [hlab, nodeEvent_resource] at hin
  exact ⟨w₁, w₂, hsplit, hin⟩

/-- In any trace of `B_{Act̃}`, if an action `(Act̃, a, p)` occurs in a prefix `w₁` of `w`, then
the release `(Act̃, rl, R(p))` cannot occur strictly before it in `w₁` (`main.tex:250`). -/
theorem activityAutomaton_action_before_release (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {w₁ w₂ : List (LSATEvent spec)}
    {a : spec.Action} {p : spec.Periph}
    (hw : w₁ ++ LSATEvent.action inst a p :: w₂ ∈ (activityAutomaton spec inst).language) :
    LSATEvent.resource inst .rl (spec.resourceOf p) ∉ w₁ := by
  obtain ⟨N₀, hN₀, Nₜ, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  obtain ⟨N₁, hmtr₁, hmtr₂⟩ := LTS.MTr.split hmtr
  obtain ⟨N₂, htr, _⟩ := LTS.MTr.cons_iff.mp hmtr₂
  obtain ⟨n, hnN₁, heq, _⟩ := htr
  have hlab : (spec.activity inst.act).label n = .action a p :=
    nodeEvent_injective spec inst (by simpa using heq.symm)
  obtain ⟨_, ⟨l, hl, hnl⟩⟩ :=
    (spec.activity inst.act).action_between_claim_release n a p hlab
  have hlN₁ : l ∈ N₁.1 := (spec.activity inst.act).isPostset_transGen N₁.2 hnl hnN₁
  intro hrl
  obtain ⟨l', _, hl'not, heq'⟩ := activityAutomaton_exists_removed_of_mem spec inst hmtr₁ hrl
  have hl'lab : (spec.activity inst.act).label l' = .resource (spec.resourceOf p) .rl :=
    nodeEvent_injective spec inst (by simpa using heq'.symm)
  have hle : l' = l := (spec.activity inst.act).release_unique l' l _ hl'lab hl
  exact hl'not (hle ▸ hlN₁)

/-- Helper: a uniquely-labelled node's event occurs at most once in any run of `B_{Act̃}`. -/
private theorem activityAutomaton_countOcc_le_one_of_unique (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId)
    {N₁ N₂ : ActivityState spec inst.act} {w : List (LSATEvent spec)}
    (h : (activityAutomaton spec inst).MTr N₁ w N₂)
    {e : LSATEvent spec}
    (huniq : ∀ n₁ n₂,
      nodeEvent spec inst ((spec.activity inst.act).label n₁) = e →
      nodeEvent spec inst ((spec.activity inst.act).label n₂) = e → n₁ = n₂) :
    countOcc e w ≤ 1 ∧ (∀ n, nodeEvent spec inst ((spec.activity inst.act).label n) = e →
      n ∉ N₁.1 → countOcc e w = 0) := by
  induction h with
  | refl => exact ⟨by simp, fun _ _ _ ↦ by simp⟩
  | @stepL S₁ e₀ S₂ w' S₃ htr hmtr ih =>
    obtain ⟨k, hk, rfl, hdiff⟩ := htr
    obtain ⟨ih_le, ih_zero⟩ := ih
    by_cases he : nodeEvent spec inst ((spec.activity inst.act).label k) = e
    · have hknot : k ∉ S₂.1 := hdiff ▸ fun h' ↦ h'.2 rfl
      have hzero : countOcc e w' = 0 := ih_zero k he hknot
      refine ⟨?_, fun n hn hnnot ↦ ?_⟩
      · rw [he, countOcc_cons_self, hzero]
      · have : n = k := huniq n k hn he
        exact (hnnot (this ▸ hk)).elim
    · refine ⟨?_, fun n hn hnnot ↦ ?_⟩
      · rw [countOcc_cons_of_ne he]
        exact ih_le
      · rw [countOcc_cons_of_ne he]
        exact ih_zero n hn (fun hn₂ ↦ hnnot (hdiff ▸ hn₂).1)

/-- Each resource is claimed at most once in any trace of `B_{Act̃}` (`main.tex:251`). -/
theorem activityAutomaton_claim_at_most_once (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (activityAutomaton spec inst).language) (r : spec.Resource) :
    countOcc (LSATEvent.resource inst .cl r) w ≤ 1 := by
  obtain ⟨_, _, _, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  refine (activityAutomaton_countOcc_le_one_of_unique spec inst hmtr ?_).1
  intro n₁ n₂ h₁ h₂
  have hl₁ : (spec.activity inst.act).label n₁ = .resource r .cl :=
    nodeEvent_injective spec inst (by simpa using h₁)
  have hl₂ : (spec.activity inst.act).label n₂ = .resource r .cl :=
    nodeEvent_injective spec inst (by simpa using h₂)
  exact (spec.activity inst.act).claim_unique n₁ n₂ r hl₁ hl₂

/-- Each resource is released at most once in any trace of `B_{Act̃}` (`main.tex:251`). -/
theorem activityAutomaton_release_at_most_once (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (activityAutomaton spec inst).language) (r : spec.Resource) :
    countOcc (LSATEvent.resource inst .rl r) w ≤ 1 := by
  obtain ⟨_, _, _, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
  refine (activityAutomaton_countOcc_le_one_of_unique spec inst hmtr ?_).1
  intro n₁ n₂ h₁ h₂
  have hl₁ : (spec.activity inst.act).label n₁ = .resource r .rl :=
    nodeEvent_injective spec inst (by simpa using h₁)
  have hl₂ : (spec.activity inst.act).label n₂ = .resource r .rl :=
    nodeEvent_injective spec inst (by simpa using h₂)
  exact (spec.activity inst.act).release_unique n₁ n₂ r hl₁ hl₂

/-- Every event occurring in a trace of `B_{Act̃}` witnesses some claim event `(Act̃, cl, r)` in
that trace with `r ∈ R(Act)`. -/
theorem activityAutomaton_event_implies_claim (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {w : List (LSATEvent spec)}
    (hw : w ∈ (activityAutomaton spec inst).language)
    {e : LSATEvent spec} (he : e ∈ w) :
    ∃ r ∈ (spec.activity inst.act).usedResources, LSATEvent.resource inst .cl r ∈ w := by
  have hmem := (activityAutomaton spec inst).mem_alphabet_of_mem_language hw e he
  obtain ⟨n, rfl⟩ := hmem
  cases hlab : (spec.activity inst.act).label n with
  | action a p =>
    rw [hlab, nodeEvent_action] at he
    obtain ⟨w₁, w₂, hsplit, _⟩ := activityAutomaton_claim_before_action spec inst hw he
    refine ⟨spec.resourceOf p,
      (spec.activity inst.act).resourceOf_mem_usedResources_of_action hlab, ?_⟩
    rw [hsplit]
    simp
  | resource r op =>
    rw [hlab, nodeEvent_resource] at he
    cases op with
    | cl =>
      exact ⟨r, ((spec.activity inst.act).mem_usedResources_iff_exists_claim r).mpr ⟨n, hlab⟩, he⟩
    | rl =>
      obtain ⟨w₁, w₂, hsplit, _⟩ := activityAutomaton_claim_before_release spec inst hw he
      refine ⟨r, ((spec.activity inst.act).mem_usedResources_iff_exists_release r).mpr ⟨n, hlab⟩,
        ?_⟩
      rw [hsplit]
      simp

/-- Every operationally reachable postset is reachable in `activityAutomaton`. -/
theorem activityAutomaton_reaches_of_isIterPostset (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) {S : Set (spec.ActNode inst.act)}
    (h : (spec.activity inst.act).IsIterPostset S) :
    ∃ w, (activityAutomaton spec inst).MTr
      ⟨Set.univ, (spec.activity inst.act).isPostset_univ⟩ w
      ⟨S, (spec.activity inst.act).isIterPostset_implies_isPostset h⟩ := by
  induction h with
  | univ => exact ⟨[], .refl⟩
  | remove hS hn hno ih =>
    rename_i S₀ n
    obtain ⟨w, hmtr⟩ := ih
    refine ⟨w ++ [nodeEvent spec inst ((spec.activity inst.act).label n)],
      LTS.MTr.stepR _ hmtr ⟨n, hn, rfl, rfl⟩⟩

/-- Every finite activity DAG can be executed to completion (`∅`) in `B_{Act̃}`. -/
theorem activityAutomaton_reaches_empty (spec : LSATSpec.{u})
    (inst : ActivityInstance spec.ActivityId) [Finite (spec.ActNode inst.act)] :
    ∃ w, (activityAutomaton spec inst).MTr
      ⟨Set.univ, (spec.activity inst.act).isPostset_univ⟩ w
      ⟨∅, (spec.activity inst.act).isPostset_empty⟩ := by
  have hiter : (spec.activity inst.act).IsIterPostset ∅ :=
    ((spec.activity inst.act).isIterPostset_iff_isPostset ∅).mpr
      (spec.activity inst.act).isPostset_empty
  exact activityAutomaton_reaches_of_isIterPostset spec inst hiter

/-! ### Section 3.6: Peripheral automata `Q_p` -/

/-- State set `X` of the unmovable peripheral automaton `Q_p` (`main.tex:590`): all actions
executed on `p` by activities used in `seq`. -/
def unmovableStateSet (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.UnmovablePeriph) : Set spec.UnmovableAction :=
  { a | ∃ act ∈ usedActivities seq, ∃ n, (spec.activity act).label n = .action (.inl a) (.inl p) }

/-- Membership characterization for `unmovableStateSet`. -/
theorem mem_unmovableStateSet_iff (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.UnmovablePeriph) (a : spec.UnmovableAction) :
    a ∈ unmovableStateSet spec seq p ↔
      ∃ act ∈ usedActivities seq, ∃ n,
        (spec.activity act).label n = .action (.inl a) (.inl p) :=
  Iff.rfl

/-- State carrier of `unmovablePeripheralAutomaton`. -/
abbrev UnmovablePeriphState (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.UnmovablePeriph) : Type u :=
  { a : spec.UnmovableAction // a ∈ unmovableStateSet spec seq p }

/-- Unmovable peripheral automaton `Q_p = (X, Σ, T, X₀)` for `p ∈ 𝒫_u`
(Section 3.6, `main.tex:588-594`). -/
def unmovablePeripheralAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.UnmovablePeriph) : Automaton (UnmovablePeriphState spec seq p) (LSATEvent spec) where
  alphabet := { e | ∃ inst ∈ usedActivityInstances seq, ∃ n a,
    (spec.activity inst.act).label n = .action (.inl a) (.inl p) ∧
    e = .action inst (.inl a) (.inl p) }
  start := Set.univ
  Tr _ e t := ∃ inst ∈ usedActivityInstances seq, ∃ n,
    (spec.activity inst.act).label n = .action (.inl t.1) (.inl p) ∧
    e = .action inst (.inl t.1) (.inl p)
  tr_mem_alphabet := by
    rintro _ e t ⟨inst, hinst, n, hlab, rfl⟩
    exact ⟨inst, hinst, n, t.1, hlab, rfl⟩

/-- Alphabet membership characterization for `unmovablePeripheralAutomaton`. -/
theorem mem_unmovablePeripheralAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.UnmovablePeriph) (e : LSATEvent spec) :
    e ∈ (unmovablePeripheralAutomaton spec seq p).alphabet ↔
      ∃ inst ∈ usedActivityInstances seq, ∃ n a,
        (spec.activity inst.act).label n = .action (.inl a) (.inl p) ∧
        e = .action inst (.inl a) (.inl p) :=
  Iff.rfl

/-- Every state of `unmovablePeripheralAutomaton` is an initial state (`X₀ = X`). -/
@[simp]
theorem mem_unmovablePeripheralAutomaton_start (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.UnmovablePeriph)
    (s : UnmovablePeriphState spec seq p) :
    s ∈ (unmovablePeripheralAutomaton spec seq p).start :=
  trivial

/-- Transition characterization for `unmovablePeripheralAutomaton`. -/
theorem unmovablePeripheralAutomaton_tr_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.UnmovablePeriph)
    (s : UnmovablePeriphState spec seq p) (e : LSATEvent spec)
    (t : UnmovablePeriphState spec seq p) :
    (unmovablePeripheralAutomaton spec seq p).Tr s e t ↔
      ∃ inst ∈ usedActivityInstances seq, ∃ n,
        (spec.activity inst.act).label n = .action (.inl t.1) (.inl p) ∧
        e = .action inst (.inl t.1) (.inl p) :=
  Iff.rfl

/-- If `p ∈ 𝒫_∈`, then `Q_p` for unmovable `p` has a nonempty initial state set. -/
theorem unmovablePeripheralAutomaton_start_nonempty (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.UnmovablePeriph)
    (hp : Sum.inl p ∈ usedPeripherals spec seq) :
    (unmovablePeripheralAutomaton spec seq p).start.Nonempty := by
  obtain ⟨act, hact, n, a, hlab⟩ := (mem_usedPeripherals_iff spec seq _).mp hp
  obtain ⟨au, rfl, _⟩ := (spec.activity act).exists_unmovAction_of_label hlab
  exact ⟨⟨au, act, hact, n, hlab⟩, trivial⟩

/-- Exact language characterization for an unmovable peripheral automaton (`p ∈ 𝒫_∈`):
every word over `Q_p.alphabet` is executable (`L(Q_p) = Σ^*`). -/
theorem unmovablePeripheralAutomaton_language_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.UnmovablePeriph)
    (hp : Sum.inl p ∈ usedPeripherals spec seq) (w : List (LSATEvent spec)) :
    w ∈ (unmovablePeripheralAutomaton spec seq p).language ↔
      ∀ e ∈ w, e ∈ (unmovablePeripheralAutomaton spec seq p).alphabet := by
  refine ⟨(unmovablePeripheralAutomaton spec seq p).mem_alphabet_of_mem_language, fun hall ↦ ?_⟩
  obtain ⟨s₀, hs₀⟩ := unmovablePeripheralAutomaton_start_nonempty spec seq p hp
  suffices h : ∀ (s : UnmovablePeriphState spec seq p),
      ∃ t, (unmovablePeripheralAutomaton spec seq p).MTr s w t by
    obtain ⟨t, hmtr⟩ := h s₀
    exact (Automaton.mem_language_iff _ _).mpr ⟨s₀, hs₀, t, hmtr⟩
  induction w with
  | nil => intro s; exact ⟨s, .refl⟩
  | cons e w ih =>
    intro s
    obtain ⟨inst, hinst, n, a, hlab, rfl⟩ := hall e (List.mem_cons_self ..)
    have ha : a ∈ unmovableStateSet spec seq p :=
      ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst, n, hlab⟩
    have htr : (unmovablePeripheralAutomaton spec seq p).Tr s (.action inst (.inl a) (.inl p))
        ⟨a, ha⟩ := ⟨inst, hinst, n, hlab, rfl⟩
    obtain ⟨t, hmtr⟩ := ih (fun e' he' ↦ hall e' (List.mem_cons_of_mem _ he')) ⟨a, ha⟩
    exact ⟨t, .stepL htr hmtr⟩

/-- State set `X` of the movable peripheral automaton `Q_p` (`main.tex:598, 600`): all source
and target positions `L_s(a), L_t(a)` of movement actions executed on `p` by used activities. -/
def movableStateSet (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.MovablePeriph) : Set spec.Pos :=
  { pos | ∃ act ∈ usedActivities seq, ∃ n a,
    (spec.activity act).label n = .action (.inr a) (.inr p) ∧
    (pos = spec.srcPos a ∨ pos = spec.tgtPos a) }

/-- Membership characterization for `movableStateSet`. -/
theorem mem_movableStateSet_iff (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.MovablePeriph) (pos : spec.Pos) :
    pos ∈ movableStateSet spec seq p ↔
      ∃ act ∈ usedActivities seq, ∃ n a,
        (spec.activity act).label n = .action (.inr a) (.inr p) ∧
        (pos = spec.srcPos a ∨ pos = spec.tgtPos a) :=
  Iff.rfl

/-- State carrier of `movablePeripheralAutomaton`. -/
abbrev MovablePeriphState (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.MovablePeriph) : Type u :=
  { pos : spec.Pos // pos ∈ movableStateSet spec seq p }

/-- Movable peripheral automaton `Q_p = (X, Σ, T, X₀)` for `p ∈ 𝒫_m`
(Section 3.6, `main.tex:596-602`). -/
def movablePeripheralAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.MovablePeriph) : Automaton (MovablePeriphState spec seq p) (LSATEvent spec) where
  alphabet := { e | ∃ inst ∈ usedActivityInstances seq, ∃ n a,
    (spec.activity inst.act).label n = .action (.inr a) (.inr p) ∧
    e = .action inst (.inr a) (.inr p) }
  start := Set.univ
  Tr s e t := ∃ inst ∈ usedActivityInstances seq, ∃ n a,
    (spec.activity inst.act).label n = .action (.inr a) (.inr p) ∧
    e = .action inst (.inr a) (.inr p) ∧
    s.1 = spec.srcPos a ∧ t.1 = spec.tgtPos a
  tr_mem_alphabet := by
    rintro s e t ⟨inst, hinst, n, a, hlab, rfl, _, _⟩
    exact ⟨inst, hinst, n, a, hlab, rfl⟩

/-- Alphabet membership characterization for `movablePeripheralAutomaton`. -/
theorem mem_movablePeripheralAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.MovablePeriph) (e : LSATEvent spec) :
    e ∈ (movablePeripheralAutomaton spec seq p).alphabet ↔
      ∃ inst ∈ usedActivityInstances seq, ∃ n a,
        (spec.activity inst.act).label n = .action (.inr a) (.inr p) ∧
        e = .action inst (.inr a) (.inr p) :=
  Iff.rfl

/-- Every state of `movablePeripheralAutomaton` is an initial state (`X₀ = X`). -/
@[simp]
theorem mem_movablePeripheralAutomaton_start (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.MovablePeriph)
    (s : MovablePeriphState spec seq p) :
    s ∈ (movablePeripheralAutomaton spec seq p).start :=
  trivial

/-- Transition characterization for `movablePeripheralAutomaton`. -/
theorem movablePeripheralAutomaton_tr_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.MovablePeriph)
    (s : MovablePeriphState spec seq p) (e : LSATEvent spec)
    (t : MovablePeriphState spec seq p) :
    (movablePeripheralAutomaton spec seq p).Tr s e t ↔
      ∃ inst ∈ usedActivityInstances seq, ∃ n a,
        (spec.activity inst.act).label n = .action (.inr a) (.inr p) ∧
        e = .action inst (.inr a) (.inr p) ∧
        s.1 = spec.srcPos a ∧ t.1 = spec.tgtPos a :=
  Iff.rfl

/-- If `p ∈ 𝒫_∈`, then `Q_p` for movable `p` has a nonempty initial state set. -/
theorem movablePeripheralAutomaton_start_nonempty (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.MovablePeriph)
    (hp : Sum.inr p ∈ usedPeripherals spec seq) :
    (movablePeripheralAutomaton spec seq p).start.Nonempty := by
  obtain ⟨act, hact, n, a, hlab⟩ := (mem_usedPeripherals_iff spec seq _).mp hp
  obtain ⟨am, rfl, _⟩ := (spec.activity act).exists_movAction_of_label hlab
  exact ⟨⟨spec.srcPos am, act, hact, n, am, hlab, Or.inl rfl⟩, trivial⟩

/-- Language transfer for movable peripheral automata across dispatching sequences. -/
theorem movablePeripheralAutomaton_transfer (spec : LSATSpec.{u})
    {seq₁ seq₂ : DispatchingSeq spec.ActivityId} (p : spec.MovablePeriph)
    (hp₂ : Sum.inr p ∈ usedPeripherals spec seq₂)
    {w : List (LSATEvent spec)}
    (hw : w ∈ (movablePeripheralAutomaton spec seq₁ p).language)
    (hmem : ∀ e ∈ w, e ∈ (movablePeripheralAutomaton spec seq₂ p).alphabet) :
    w ∈ (movablePeripheralAutomaton spec seq₂ p).language := by
  cases w with
  | nil =>
    exact (Automaton.nil_mem_language_iff _).mpr
      (movablePeripheralAutomaton_start_nonempty spec seq₂ p hp₂)
  | cons e₁ w' =>
    obtain ⟨s₀, _, sₜ, hmtr⟩ := (Automaton.mem_language_iff _ _).mp hw
    obtain ⟨s₁, htr₁, hmtr₁⟩ := LTS.MTr.cons_iff.mp hmtr
    obtain ⟨inst₁, _, n₁, a₁, hlab₁, rfl, hs₀eq, hs₁eq⟩ := htr₁
    have he₁ := hmem (.action inst₁ (.inr a₁) (.inr p)) (List.mem_cons_self ..)
    obtain ⟨inst₁', hinst₁', n₁', a₁', hlab₁', heq₁⟩ := he₁
    cases heq₁
    have hact₁' : inst₁.act ∈ usedActivities seq₂ :=
      act_mem_usedActivities_of_mem_usedActivityInstances hinst₁'
    have hs₀_mem : s₀.1 ∈ movableStateSet spec seq₂ p :=
      ⟨inst₁.act, hact₁', n₁', a₁, hlab₁', Or.inl hs₀eq⟩
    have hs₁_mem : s₁.1 ∈ movableStateSet spec seq₂ p :=
      ⟨inst₁.act, hact₁', n₁', a₁, hlab₁', Or.inr hs₁eq⟩
    have htr₁' : (movablePeripheralAutomaton spec seq₂ p).Tr
        ⟨s₀.1, hs₀_mem⟩ (.action inst₁ (.inr a₁) (.inr p)) ⟨s₁.1, hs₁_mem⟩ :=
      ⟨inst₁, hinst₁', n₁', a₁, hlab₁', rfl, hs₀eq, hs₁eq⟩
    have htail : ∀ (u : List (LSATEvent spec)) (x y : MovablePeriphState spec seq₁ p)
        (hx : x.1 ∈ movableStateSet spec seq₂ p),
        (movablePeripheralAutomaton spec seq₁ p).MTr x u y →
        (∀ e ∈ u, e ∈ (movablePeripheralAutomaton spec seq₂ p).alphabet) →
        ∃ y₂ : MovablePeriphState spec seq₂ p,
          (movablePeripheralAutomaton spec seq₂ p).MTr ⟨x.1, hx⟩ u y₂ := by
      intro u
      induction u with
      | nil =>
        intro x y hx _ _
        exact ⟨⟨x.1, hx⟩, .refl⟩
      | cons e u ih =>
        intro x y hx hm hu
        obtain ⟨z, htr, hmz⟩ := LTS.MTr.cons_iff.mp hm
        obtain ⟨inst, _, _, a, _, rfl, hx_eq, hz_eq⟩ := htr
        obtain ⟨inst', hinst', n', a', hlab', heq⟩ := hu _ (List.mem_cons_self ..)
        cases heq
        have hz_mem : z.1 ∈ movableStateSet spec seq₂ p :=
          ⟨inst.act, act_mem_usedActivities_of_mem_usedActivityInstances hinst',
            n', a, hlab', Or.inr hz_eq⟩
        have htr' : (movablePeripheralAutomaton spec seq₂ p).Tr
            ⟨x.1, hx⟩ (.action inst (.inr a) (.inr p)) ⟨z.1, hz_mem⟩ :=
          ⟨inst, hinst', n', a, hlab', rfl, hx_eq, hz_eq⟩
        obtain ⟨y₂, hmy⟩ := ih z y hz_mem hmz (fun e' he' ↦ hu e' (List.mem_cons_of_mem _ he'))
        exact ⟨y₂, .stepL htr' hmy⟩
    obtain ⟨y₂, hmy⟩ := htail w' s₁ sₜ hs₁_mem hmtr₁
      (fun e' he' ↦ hmem e' (List.mem_cons_of_mem _ he'))
    exact (Automaton.mem_language_iff _ _).mpr ⟨⟨s₀.1, hs₀_mem⟩, trivial, y₂, .stepL htr₁' hmy⟩

/-- Unified state carrier for a peripheral automaton `Q_p` (`p ∈ 𝒫_u ⊔ 𝒫_m`). -/
abbrev PeriphState (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) :
    spec.Periph → Type u
  | .inl p => UnmovablePeriphState spec seq p
  | .inr p => MovablePeriphState spec seq p

/-- Unified peripheral automaton `Q_p` for any peripheral `p ∈ 𝒫` (Section 3.6). -/
def peripheralAutomaton (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (p : spec.Periph) : Automaton (PeriphState spec seq p) (LSATEvent spec) :=
  match p with
  | .inl pu => unmovablePeripheralAutomaton spec seq pu
  | .inr pm => movablePeripheralAutomaton spec seq pm

@[simp]
theorem peripheralAutomaton_inl (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (pu : spec.UnmovablePeriph) :
    peripheralAutomaton spec seq (.inl pu) = unmovablePeripheralAutomaton spec seq pu := by
  simp only [peripheralAutomaton]

@[simp]
theorem peripheralAutomaton_inr (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId)
    (pm : spec.MovablePeriph) :
    peripheralAutomaton spec seq (.inr pm) = movablePeripheralAutomaton spec seq pm := by
  simp only [peripheralAutomaton]

/-- Alphabet membership characterization for `peripheralAutomaton`. -/
theorem mem_peripheralAutomaton_alphabet_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.Periph) (e : LSATEvent spec) :
    e ∈ (peripheralAutomaton spec seq p).alphabet ↔
      ∃ inst ∈ usedActivityInstances seq, ∃ n a,
        (spec.activity inst.act).label n = .action a p ∧ e = .action inst a p := by
  cases p with
  | inl pu =>
    change e ∈ (unmovablePeripheralAutomaton spec seq pu).alphabet ↔ _
    constructor
    · rintro ⟨inst, hinst, n, au, hlab, rfl⟩
      exact ⟨inst, hinst, n, .inl au, hlab, rfl⟩
    · rintro ⟨inst, hinst, n, a, hlab, rfl⟩
      obtain ⟨au, rfl, _⟩ := (spec.activity inst.act).exists_unmovAction_of_label hlab
      exact ⟨inst, hinst, n, au, hlab, rfl⟩
  | inr pm =>
    change e ∈ (movablePeripheralAutomaton spec seq pm).alphabet ↔ _
    constructor
    · rintro ⟨inst, hinst, n, am, hlab, rfl⟩
      exact ⟨inst, hinst, n, .inr am, hlab, rfl⟩
    · rintro ⟨inst, hinst, n, a, hlab, rfl⟩
      obtain ⟨am, rfl, _⟩ := (spec.activity inst.act).exists_movAction_of_label hlab
      exact ⟨inst, hinst, n, am, hlab, rfl⟩

/-- If `p ∈ 𝒫_∈`, then `Q_p` has a nonempty initial state set. -/
theorem peripheralAutomaton_start_nonempty (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.Periph)
    (hp : p ∈ usedPeripherals spec seq) :
    (peripheralAutomaton spec seq p).start.Nonempty := by
  cases p with
  | inl pu => exact unmovablePeripheralAutomaton_start_nonempty spec seq pu hp
  | inr pm => exact movablePeripheralAutomaton_start_nonempty spec seq pm hp

/-- Unified language transfer for peripheral automata across dispatching sequences. -/
theorem peripheralAutomaton_transfer (spec : LSATSpec.{u})
    {seq₁ seq₂ : DispatchingSeq spec.ActivityId} (p : spec.Periph)
    (hp₂ : p ∈ usedPeripherals spec seq₂)
    {w : List (LSATEvent spec)}
    (hw : w ∈ (peripheralAutomaton spec seq₁ p).language)
    (hmem : ∀ e ∈ w, e ∈ (peripheralAutomaton spec seq₂ p).alphabet) :
    w ∈ (peripheralAutomaton spec seq₂ p).language := by
  cases p with
  | inl pu =>
    exact (unmovablePeripheralAutomaton_language_iff spec seq₂ pu hp₂ w).mpr hmem
  | inr pm =>
    exact movablePeripheralAutomaton_transfer spec pm hp₂ hw hmem

end Papers.arxiv_2011_03249
