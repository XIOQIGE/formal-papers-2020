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

public import Cslib.Foundations.Relation.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith

/-!
# LSAT Specification Elements, Dispatching Sequences, and Used Components

Formalizes Section 2.1 ("Specification elements") and Section 3.3 ("Used components") of
Thuijsman & Reniers, *"Conversion of LSAT behavioral specifications to automata"*
(`arXiv:2011.03249`).

## Main definitions

- `ClaimOp`, `NodeLabel`: resource claim/release operations and activity node labels
  `M : N → (𝔸 × 𝒫) ∪ (ℛ × {rl, cl})` (`main.tex:247`).
- `LSATHardware`: peripherals `𝒫 = 𝒫_u ⊔ 𝒫_m`, positions `L_p` for movable peripherals, resources
  `ℛ` with `R : 𝒫 → ℛ`, and unmovable/movable actions with source/target locations `L_s, L_t`
  (`main.tex:217-242`).
- `Activity`: a DAG `(N, →)` with node mapping `M` satisfying the LSAT well-formedness axioms
  (`main.tex:244-253`).
- `LSATSpec`: a complete untimed LSAT specification extending `LSATHardware` with indexed
  activities `𝒜`.
- `seqPow`, `finitePrefixes`, `DispatchingSeq`, `DispatchingSeq.prefixes`: finite and ultimately
  periodic dispatching sequences `ω₁ ; (ω₂)^∞` and their prefix sets (`main.tex:255-276`).
- `ActivityInstance`, `usedActivities`, `usedResources`, `usedPeripherals`,
  `usedActivityInstances`: activity instances `Act^j` and the components used in a dispatching
  sequence (`main.tex:383-393`).

## Main results

- `DispatchingSeq.prefixes_of_periodic_nil`: `prefix(ω₁ ; ε^∞) = prefix(ω₁)` (`main.tex:270`).
- `DispatchingSeq.prefixes_isPrefix_closed`, `DispatchingSeq.prefixes_total`,
  `DispatchingSeq.prefixes_finite_sup`: prefix closure, linearity under `<+:`, and finite suprema.
- `DispatchingSeq.prefixes_unroll_example`: `A₁ ; A₂ ; (A₁ ; A₂)^∞` and `A₁ ; (A₂ ; A₁)^∞` have
  identical prefix sets (`main.tex:718`).
- `mem_usedActivities_iff_exists_prefix`, `mem_usedActivityInstances_iff_exists_prefix`:
  characterizations of `𝒜_∈` and `𝒜̃_∈` solely in terms of `seq.prefixes`.
-/

public section

namespace Papers.arxiv_2011_03249

universe u

/-! ### Peripherals, resources, actions, and activities (Section 2.1.1–2.1.4) -/

/-- Resource operation attached to a claim or release node in an activity (`main.tex:247`). -/
inductive ClaimOp where
  /-- Claiming a resource (`cl`). -/
  | cl
  /-- Releasing a resource (`rl`). -/
  | rl
  deriving DecidableEq, Repr

/-- Activity node label `M(n) ∈ (𝔸 × 𝒫) ∪ (ℛ × {rl, cl})` (`main.tex:247`). -/
inductive NodeLabel (Action Periph Resource : Type u) where
  /-- An action node `(a, p)` executing action `a` on peripheral `p`. -/
  | action (a : Action) (p : Periph)
  /-- A resource node `(r, op)` claiming or releasing resource `r`. -/
  | resource (r : Resource) (op : ClaimOp)
  deriving DecidableEq

/-- Hardware layer of an LSAT specification: resources `ℛ`, disjoint unmovable/movable peripherals
`𝒫 = 𝒫_u ⊔ 𝒫_m`, positions `L_p` for movable peripherals, and unmovable/movement actions with
unique peripheral assignment and source/target positions `L_s, L_t` (`main.tex:217-242`). -/
structure LSATHardware where
  /-- The set of resources `ℛ`. -/
  Resource : Type u
  /-- The set of unmovable peripherals `𝒫_u`. -/
  UnmovablePeriph : Type u
  /-- The set of movable peripherals `𝒫_m`. -/
  MovablePeriph : Type u
  /-- Ambient type of positions for movable peripherals. -/
  Pos : Type u
  /-- Set of positions `L_p` belonging to each movable peripheral `p ∈ 𝒫_m`. -/
  positions : MovablePeriph → Set Pos
  /-- Function `R : 𝒫 → ℛ` assigning each peripheral to the unique resource containing it. -/
  resourceOf : UnmovablePeriph ⊕ MovablePeriph → Resource
  /-- Actions `𝔸_u` performed by unmovable peripherals. -/
  UnmovableAction : Type u
  /-- Movement actions `𝔸_m` performed by movable peripherals. -/
  MovableAction : Type u
  /-- The unique unmovable peripheral performing each unmovable action. -/
  unmovActionPeriph : UnmovableAction → UnmovablePeriph
  /-- The unique movable peripheral performing each movement action. -/
  movActionPeriph : MovableAction → MovablePeriph
  /-- Source position `L_s(a)` of a movement action `a ∈ 𝔸_m`. -/
  srcPos : MovableAction → Pos
  /-- Target position `L_t(a)` of a movement action `a ∈ 𝔸_m`. -/
  tgtPos : MovableAction → Pos
  /-- The source position of a movement action belongs to its peripheral's positions `L_p`. -/
  srcPos_mem : ∀ a, srcPos a ∈ positions (movActionPeriph a)
  /-- The target position of a movement action belongs to its peripheral's positions `L_p`. -/
  tgtPos_mem : ∀ a, tgtPos a ∈ positions (movActionPeriph a)

namespace LSATHardware

/-- The set of all peripherals `𝒫 = 𝒫_u ⊔ 𝒫_m` (`main.tex:219`). -/
abbrev Periph (hw : LSATHardware.{u}) : Type u :=
  hw.UnmovablePeriph ⊕ hw.MovablePeriph

/-- The set of all actions `𝔸 = 𝔸_u ⊔ 𝔸_m` (`main.tex:227-234`). -/
abbrev Action (hw : LSATHardware.{u}) : Type u :=
  hw.UnmovableAction ⊕ hw.MovableAction

/-- The unique peripheral on which an action is performed (`main.tex:241`). -/
def actionPeriph (hw : LSATHardware.{u}) : hw.Action → hw.Periph :=
  Sum.map hw.unmovActionPeriph hw.movActionPeriph

@[simp]
theorem actionPeriph_inl (hw : LSATHardware.{u}) (a : hw.UnmovableAction) :
    hw.actionPeriph (.inl a) = .inl (hw.unmovActionPeriph a) := by
  unfold actionPeriph
  exact Sum.map_inl hw.unmovActionPeriph hw.movActionPeriph a

@[simp]
theorem actionPeriph_inr (hw : LSATHardware.{u}) (a : hw.MovableAction) :
    hw.actionPeriph (.inr a) = .inr (hw.movActionPeriph a) := by
  unfold actionPeriph
  exact Sum.map_inr hw.unmovActionPeriph hw.movActionPeriph a

/-- Function `A : 𝒫 → 2^𝔸` returning the actions performed by peripheral `p` (`main.tex:242`). -/
def periphActions (hw : LSATHardware.{u}) (p : hw.Periph) : Set hw.Action :=
  { a | hw.actionPeriph a = p }

/-- Every action is performed on a unique peripheral (`main.tex:241`). -/
theorem action_unique_periph (hw : LSATHardware.{u}) {a : hw.Action} {p₁ p₂ : hw.Periph}
    (h₁ : a ∈ hw.periphActions p₁) (h₂ : a ∈ hw.periphActions p₂) : p₁ = p₂ :=
  h₁.symm.trans h₂

end LSATHardware

/-- An LSAT activity `Act = (N, →)` with node mapping `M : N → (𝔸 × 𝒫) ∪ (ℛ × {rl, cl})`
satisfying all well-formedness axioms of Section 2.1.4 (`main.tex:244-253`). -/
structure Activity (hw : LSATHardware.{u}) (Node : Type u) where
  /-- Dependency edge relation `→ ⊆ N × N`. -/
  edge : Node → Node → Prop
  /-- Acyclicity of `(N, →)` (DAG condition, `main.tex:245`). -/
  acyclic : Relation.Acyclic edge
  /-- Node label mapping `M : N → (𝔸 × 𝒫) ∪ (ℛ × {rl, cl})` (`main.tex:247`). -/
  label : Node → NodeLabel hw.Action hw.Periph hw.Resource
  /-- Every action node `(a, p)` executes an action belonging to peripheral `p` (`main.tex:241`). -/
  action_on_periph : ∀ n a p, label n = .action a p → hw.actionPeriph a = p
  /-- Distinct action nodes on the same peripheral are sequentially ordered (`main.tex:249`). -/
  periph_sequential : ∀ n₁ n₂ a₁ a₂ p,
    label n₁ = .action a₁ p → label n₂ = .action a₂ p → n₁ ≠ n₂ →
    Relation.TransGen edge n₁ n₂ ∨ Relation.TransGen edge n₂ n₁
  /-- Every action node is preceded by a claim node and succeeded by a release node of the
  corresponding resource `R(p)` (`main.tex:250`). -/
  action_between_claim_release : ∀ n a p, label n = .action a p →
    (∃ c, label c = .resource (hw.resourceOf p) .cl ∧ Relation.TransGen edge c n) ∧
    (∃ l, label l = .resource (hw.resourceOf p) .rl ∧ Relation.TransGen edge n l)
  /-- Each resource is claimed at most once within an activity (`main.tex:251`). -/
  claim_unique : ∀ n₁ n₂ r,
    label n₁ = .resource r .cl → label n₂ = .resource r .cl → n₁ = n₂
  /-- Each resource is released at most once within an activity (`main.tex:251`). -/
  release_unique : ∀ n₁ n₂ r,
    label n₁ = .resource r .rl → label n₂ = .resource r .rl → n₁ = n₂
  /-- Every claim node of resource `r` is succeeded by a release node of `r` (`main.tex:252`). -/
  claim_succeeded_by_release : ∀ c r, label c = .resource r .cl →
    ∃ l, label l = .resource r .rl ∧ Relation.TransGen edge c l
  /-- Every release node of resource `r` is preceded by a claim node of `r` (`main.tex:252`). -/
  release_preceded_by_claim : ∀ l r, label l = .resource r .rl →
    ∃ c, label c = .resource r .cl ∧ Relation.TransGen edge c l

namespace Activity

variable {hw : LSATHardware.{u}} {Node : Type u}

/-- The set `R(Act)` of resources used by an activity `Act` (`main.tex:253`). -/
def usedResources (act : Activity hw Node) : Set hw.Resource :=
  { r | ∃ n, act.label n = .resource r .cl }

/-- A resource is used by `act` iff `act` has a claim node for it. -/
theorem mem_usedResources_iff_exists_claim (act : Activity hw Node) (r : hw.Resource) :
    r ∈ act.usedResources ↔ ∃ n, act.label n = .resource r .cl :=
  Iff.rfl

/-- A resource is used by `act` iff `act` has a release node for it (`main.tex:252`). -/
theorem mem_usedResources_iff_exists_release (act : Activity hw Node) (r : hw.Resource) :
    r ∈ act.usedResources ↔ ∃ n, act.label n = .resource r .rl := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨l, hl, _⟩ := act.claim_succeeded_by_release c r hc
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    obtain ⟨c, hc, _⟩ := act.release_preceded_by_claim l r hl
    exact ⟨c, hc⟩

/-- Every action node's peripheral belongs to a resource used by the activity (`main.tex:250`). -/
theorem resourceOf_mem_usedResources_of_action (act : Activity hw Node)
    {n : Node} {a : hw.Action} {p : hw.Periph} (h : act.label n = .action a p) :
    hw.resourceOf p ∈ act.usedResources := by
  obtain ⟨⟨c, hc, _⟩, _⟩ := act.action_between_claim_release n a p h
  exact ⟨c, hc⟩

/-- An action node on an unmovable peripheral `p_u` carries an unmovable action of `p_u`. -/
theorem exists_unmovAction_of_label (act : Activity hw Node)
    {n : Node} {a : hw.Action} {p : hw.UnmovablePeriph}
    (h : act.label n = .action a (.inl p)) :
    ∃ au : hw.UnmovableAction, a = .inl au ∧ hw.unmovActionPeriph au = p := by
  have hp := act.action_on_periph n a (.inl p) h
  cases a with
  | inl au =>
    rw [LSATHardware.actionPeriph_inl] at hp
    exact ⟨au, rfl, Sum.inl.inj hp⟩
  | inr am =>
    rw [LSATHardware.actionPeriph_inr] at hp
    exact (Sum.inr_ne_inl hp).elim

/-- An action node on a movable peripheral `p_m` carries a movement action of `p_m`. -/
theorem exists_movAction_of_label (act : Activity hw Node)
    {n : Node} {a : hw.Action} {p : hw.MovablePeriph}
    (h : act.label n = .action a (.inr p)) :
    ∃ am : hw.MovableAction, a = .inr am ∧ hw.movActionPeriph am = p := by
  have hp := act.action_on_periph n a (.inr p) h
  cases a with
  | inl au =>
    rw [LSATHardware.actionPeriph_inl] at hp
    exact (Sum.inl_ne_inr hp).elim
  | inr am =>
    rw [LSATHardware.actionPeriph_inr] at hp
    exact ⟨am, rfl, Sum.inr.inj hp⟩

end Activity

/-- A full untimed LSAT behavioral specification (`main.tex:210-254`), comprising the hardware
layer together with the indexed collection of activities `𝒜`. -/
structure LSATSpec extends LSATHardware.{u} where
  /-- The set of activity identifiers `𝒜`. -/
  ActivityId : Type u
  /-- Node type `N` for each activity `Act ∈ 𝒜`. -/
  ActNode : ActivityId → Type u
  /-- Activity DAG and node mapping for each activity `Act ∈ 𝒜`. -/
  activity : (id : ActivityId) → Activity toLSATHardware (ActNode id)

/-! ### Finite activity sequences and dispatching sequences (Section 2.1.5) -/

/-- `n`-fold concatenation `ω^n` of a finite activity sequence (`main.tex:265`):
`ω^0 = ε` and `ω^(n+1) = ω^n ; ω`. -/
def seqPow {α : Type u} (ω : List α) : ℕ → List α
  | 0 => []
  | n + 1 => seqPow ω n ++ ω

@[simp]
theorem seqPow_zero {α : Type u} (ω : List α) : seqPow ω 0 = [] := by
  simp only [seqPow]

@[simp]
theorem seqPow_succ {α : Type u} (ω : List α) (n : ℕ) :
    seqPow ω (n + 1) = seqPow ω n ++ ω := by
  simp only [seqPow]

@[simp]
theorem seqPow_nil {α : Type u} (n : ℕ) : seqPow ([] : List α) n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Concatenation law `ω^(m + n) = ω^m ; ω^n`. -/
theorem seqPow_add {α : Type u} (ω : List α) (m n : ℕ) :
    seqPow ω (m + n) = seqPow ω m ++ seqPow ω n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, seqPow_succ, seqPow_succ, ih, List.append_assoc]

/-- Left-unrolling identity `ω^(n + 1) = ω ; ω^n`. -/
theorem seqPow_succ_left {α : Type u} (ω : List α) (n : ℕ) :
    seqPow ω (n + 1) = ω ++ seqPow ω n := by
  have h : n + 1 = 1 + n := Nat.add_comm n 1
  rw [h, seqPow_add]
  simp

/-- Length of `ω^n`. -/
@[simp]
theorem length_seqPow {α : Type u} (ω : List α) (n : ℕ) :
    (seqPow ω n).length = n * ω.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [ih, Nat.add_mul]

/-- If `m ≤ n`, then `ω^m` is a prefix of `ω^n`. -/
theorem seqPow_isPrefix_of_le {α : Type u} (ω : List α) {m n : ℕ} (h : m ≤ n) :
    seqPow ω m <+: seqPow ω n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [seqPow_add]
  exact List.prefix_append (seqPow ω m) (seqPow ω k)

/-- Membership in `ω^n` for positive `n` coincides with membership in `ω`. -/
theorem mem_seqPow_iff {α : Type u} {ω : List α} {n : ℕ} {x : α} :
    x ∈ seqPow ω n ↔ 0 < n ∧ x ∈ ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [seqPow_succ, List.mem_append, ih, Nat.succ_pos, true_and]
    constructor
    · rintro (⟨_, h⟩ | h) <;> exact h
    · intro h; exact Or.inr h

/-- The prefix set `prefix(ω)` of a finite activity sequence `ω` (`main.tex:263`). -/
def finitePrefixes {α : Type u} (ω : List α) : Set (List α) :=
  { p | p <+: ω }

/-- Membership characterization for `finitePrefixes`. -/
theorem mem_finitePrefixes_iff {α : Type u} {ω p : List α} :
    p ∈ finitePrefixes ω ↔ p <+: ω :=
  Iff.rfl

/-- Equivalence with the indexed slice formulation `{ε} ∪ {ω(1:i) | 1 ≤ i ≤ |ω|}`
(`main.tex:263`). -/
theorem mem_finitePrefixes_iff_take {α : Type u} {ω p : List α} :
    p ∈ finitePrefixes ω ↔ p = [] ∨ ∃ i, 1 ≤ i ∧ i ≤ ω.length ∧ p = ω.take i := by
  simp only [finitePrefixes, Set.mem_ofPred_eq]
  constructor
  · intro hp
    cases p with
    | nil => exact Or.inl rfl
    | cons a l =>
      refine Or.inr ⟨(a :: l).length, Nat.succ_le_succ (Nat.zero_le _), hp.length_le, ?_⟩
      obtain ⟨t, rfl⟩ := hp
      simp
  · rintro (rfl | ⟨i, _, _, rfl⟩)
    · exact List.nil_prefix
    · exact List.take_prefix i ω

/-- A dispatching sequence `seq = ω₁ ; (ω₂)^∞` consisting of a finite transient activity sequence
`transient` (`ω₁`) followed by an infinitely repeating finite sequence `periodic` (`ω₂`)
(`main.tex:267-275`). -/
@[ext]
structure DispatchingSeq (α : Type u) where
  /-- Finite transient sequence `ω₁`. -/
  transient : List α
  /-- Finite periodic repeating sequence `ω₂`. -/
  periodic : List α

namespace DispatchingSeq

variable {α : Type u}

/-- The prefix set `prefix(ω₁ ; (ω₂)^∞)` of a dispatching sequence (`main.tex:275`):
`prefix(ω₁) ∪ { ω₁ ; (ω₂)^n ; ω_p | n ∈ ℕ, ω_p ∈ prefix(ω₂) }`. -/
def prefixes (seq : DispatchingSeq α) : Set (List α) :=
  finitePrefixes seq.transient ∪
    { w | ∃ (n : ℕ) (ωp : List α), ωp ∈ finitePrefixes seq.periodic ∧
      w = seq.transient ++ seqPow seq.periodic n ++ ωp }

/-- Membership characterization for `DispatchingSeq.prefixes` (`main.tex:275`). -/
theorem mem_prefixes_iff (seq : DispatchingSeq α) (w : List α) :
    w ∈ seq.prefixes ↔
      w <+: seq.transient ∨
      ∃ (n : ℕ) (ωp : List α), ωp <+: seq.periodic ∧
        w = seq.transient ++ seqPow seq.periodic n ++ ωp :=
  Iff.rfl

/-- The empty sequence `ε` is a prefix of every dispatching sequence. -/
theorem nil_mem_prefixes (seq : DispatchingSeq α) : ([] : List α) ∈ seq.prefixes :=
  Or.inl List.nil_prefix

/-- The transient part `ω₁` is a prefix of `ω₁ ; (ω₂)^∞`. -/
theorem transient_mem_prefixes (seq : DispatchingSeq α) : seq.transient ∈ seq.prefixes :=
  Or.inl (List.prefix_refl _)

/-- Every finite unrolling `ω₁ ; (ω₂)^n` belongs to `seq.prefixes`. -/
theorem append_seqPow_mem_prefixes (seq : DispatchingSeq α) (n : ℕ) :
    seq.transient ++ seqPow seq.periodic n ∈ seq.prefixes := by
  refine Or.inr ⟨n, [], List.nil_prefix, ?_⟩
  simp

/-- When the periodic part is empty (`ε^∞ = ε`, `main.tex:270`), the prefix set reduces to
`prefix(ω₁)`. -/
theorem prefixes_of_periodic_nil (ω₁ : List α) :
    (DispatchingSeq.mk ω₁ []).prefixes = finitePrefixes ω₁ := by
  ext w
  simp only [prefixes, finitePrefixes, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨n, ωp, hωp, rfl⟩)
    · exact h
    · have hnil : ωp = [] := List.prefix_nil.mp hωp
      subst hnil
      simp
  · exact Or.inl

/-- Helper: every prefix of a concatenation `u ++ v` is either a prefix of `u` or `u ++ p`
for a prefix `p` of `v`. -/
private theorem isPrefix_append_cases {u v w : List α} (h : w <+: u ++ v) :
    w <+: u ∨ ∃ p, p <+: v ∧ w = u ++ p := by
  by_cases hlen : w.length ≤ u.length
  · exact Or.inl ((List.isPrefix_append_of_length hlen).mp h)
  · have hlt : u.length ≤ w.length := Nat.le_of_not_ge hlen
    obtain ⟨t, ht⟩ := h
    have hu : u <+: w := by
      have := congrArg (List.take u.length) ht
      simp only [List.take_left', List.take_append_of_le_length hlt] at this
      exact this ▸ List.take_prefix u.length w
    obtain ⟨p, rfl⟩ := hu
    rw [List.append_assoc] at ht
    have hv : p ++ t = v := List.append_cancel_left ht
    exact Or.inr ⟨p, ⟨t, hv⟩, rfl⟩

/-- Helper: any prefix of `ω^n` is `ω^k ++ ωp` for some `k ≤ n` and `ωp <+: ω`. -/
private theorem isPrefix_seqPow_cases {ω w : List α} {n : ℕ} (h : w <+: seqPow ω n) :
    ∃ k, k ≤ n ∧ ∃ ωp, ωp <+: ω ∧ w = seqPow ω k ++ ωp := by
  induction n generalizing w with
  | zero =>
    have hnil : w = [] := List.prefix_nil.mp h
    subst hnil
    exact ⟨0, le_rfl, [], List.nil_prefix, rfl⟩
  | succ n ih =>
    rw [seqPow_succ] at h
    rcases isPrefix_append_cases h with h1 | ⟨ωp, hωp, rfl⟩
    · obtain ⟨k, hk, ωp, hωp, rfl⟩ := ih h1
      exact ⟨k, Nat.le_succ_of_le hk, ωp, hωp, rfl⟩
    · exact ⟨n, Nat.le_succ n, ωp, hωp, rfl⟩

/-- `seq.prefixes` is closed under taking list prefixes. -/
theorem prefixes_isPrefix_closed (seq : DispatchingSeq α) {w₁ w₂ : List α}
    (hpre : w₁ <+: w₂) (hw₂ : w₂ ∈ seq.prefixes) : w₁ ∈ seq.prefixes := by
  rcases hw₂ with htr | ⟨n, ωp, hωp, rfl⟩
  · exact Or.inl (hpre.trans htr)
  · rcases isPrefix_append_cases hpre with h1 | ⟨q, hq, rfl⟩
    · rcases isPrefix_append_cases h1 with htr' | ⟨r, hr, rfl⟩
      · exact Or.inl htr'
      · obtain ⟨k, _, q', hq', rfl⟩ := isPrefix_seqPow_cases hr
        exact Or.inr ⟨k, q', hq', by rw [List.append_assoc]⟩
    · exact Or.inr ⟨n, q, hq.trans hωp, rfl⟩

/-- Helper: two prefixes of the same list are comparable under `<+:`. -/
private theorem isPrefix_total_of_isPrefix {w₁ w₂ u : List α}
    (h₁ : w₁ <+: u) (h₂ : w₂ <+: u) : w₁ <+: w₂ ∨ w₂ <+: w₁ := by
  obtain ⟨t₁, ht₁⟩ := h₁
  obtain ⟨t₂, ht₂⟩ := h₂
  have heq : w₁ ++ t₁ = w₂ ++ t₂ := ht₁.trans ht₂.symm
  rcases List.append_eq_append_iff.mp heq with ⟨m, hm, _⟩ | ⟨m, hm, _⟩
  · exact Or.inl (by rw [hm]; exact List.prefix_append w₁ m)
  · exact Or.inr (by rw [hm]; exact List.prefix_append w₂ m)

/-- `seq.prefixes` is linearly ordered by the list prefix relation `<+:`. -/
theorem prefixes_total (seq : DispatchingSeq α) {w₁ w₂ : List α}
    (h₁ : w₁ ∈ seq.prefixes) (h₂ : w₂ ∈ seq.prefixes) :
    w₁ <+: w₂ ∨ w₂ <+: w₁ := by
  rcases h₁ with ht₁ | ⟨n₁, p₁, hp₁, rfl⟩
  · rcases h₂ with ht₂ | ⟨n₂, p₂, hp₂, rfl⟩
    · exact isPrefix_total_of_isPrefix ht₁ ht₂
    · exact Or.inl (ht₁.trans (by
        rw [List.append_assoc]
        exact List.prefix_append seq.transient _))
  · rcases h₂ with ht₂ | ⟨n₂, p₂, hp₂, rfl⟩
    · exact Or.inr (ht₂.trans (by
        rw [List.append_assoc]
        exact List.prefix_append seq.transient _))
    · have hinc : ∀ m (p : List α), m ≤ max n₁ n₂ → p <+: seq.periodic →
          seq.transient ++ seqPow seq.periodic m ++ p <+:
            seq.transient ++ seqPow seq.periodic (max n₁ n₂ + 1) := by
        intro m p hm hp
        have hstep : seqPow seq.periodic m ++ p <+: seqPow seq.periodic (m + 1) := by
          rw [seqPow_succ]
          exact List.prefix_append_right_inj (seqPow seq.periodic m) |>.mpr hp
        have hle : seqPow seq.periodic (m + 1) <+: seqPow seq.periodic (max n₁ n₂ + 1) :=
          seqPow_isPrefix_of_le seq.periodic (Nat.succ_le_succ hm)
        rw [List.append_assoc]
        exact (List.prefix_append_right_inj seq.transient).mpr (hstep.trans hle)
      exact isPrefix_total_of_isPrefix
        (hinc n₁ p₁ (le_max_left n₁ n₂) hp₁)
        (hinc n₂ p₂ (le_max_right n₁ n₂) hp₂)

/-- Every finite set of prefixes of `seq` admits a common upper bound in `seq.prefixes`. -/
theorem prefixes_finite_sup (seq : DispatchingSeq α) (S : Finset (List α))
    (hS : ∀ w ∈ S, w ∈ seq.prefixes) :
    ∃ v ∈ seq.prefixes, ∀ w ∈ S, w <+: v := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact ⟨[], seq.nil_mem_prefixes, fun _ hw ↦ (Finset.notMem_empty _ hw).elim⟩
  | @insert a s ha ih =>
    have ha_mem : a ∈ seq.prefixes := hS a (Finset.mem_insert_self a s)
    obtain ⟨v, hv_mem, hv_ub⟩ := ih (fun w hw ↦ hS w (Finset.mem_insert_of_mem hw))
    rcases seq.prefixes_total ha_mem hv_mem with hav | hva
    · refine ⟨v, hv_mem, fun w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact hav
      · exact hv_ub w hws
    · refine ⟨a, ha_mem, fun w hw ↦ ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact List.prefix_refl w
      · exact (hv_ub w hws).trans hva

/-- Concrete unrolling example (`main.tex:718`): `A₁ ; A₂ ; (A₁ ; A₂)^∞` and `A₁ ; (A₂ ; A₁)^∞`
have identical prefix sets. -/
theorem prefixes_unroll_example (a₁ a₂ : α) :
    (DispatchingSeq.mk [a₁, a₂] [a₁, a₂]).prefixes =
      (DispatchingSeq.mk [a₁] [a₂, a₁]).prefixes := by
  have hshift : ∀ n : ℕ,
      [a₁, a₂] ++ seqPow [a₁, a₂] n = [a₁] ++ seqPow [a₂, a₁] n ++ [a₂] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [seqPow_succ, ← List.append_assoc, ih, seqPow_succ]
      simp [List.append_assoc]
  ext w
  constructor
  · rintro (h | ⟨n, p, hp, rfl⟩)
    · rw [mem_finitePrefixes_iff_take] at h
      rcases h with rfl | ⟨i, hi1, hi2, rfl⟩
      · exact nil_mem_prefixes _
      · have hcases : i = 1 ∨ i = 2 := by
          simp only [List.length_cons, List.length_nil] at hi2
          omega
        rcases hcases with rfl | rfl
        · exact Or.inl (List.prefix_refl [a₁])
        · exact Or.inr ⟨0, [a₂], ⟨[a₁], rfl⟩, rfl⟩
    · rw [mem_finitePrefixes_iff_take] at hp
      rcases hp with rfl | ⟨i, hi1, hi2, rfl⟩
      · refine Or.inr ⟨n, [a₂], ⟨[a₁], rfl⟩, ?_⟩
        simp [hshift n]
      · have hcases : i = 1 ∨ i = 2 := by
          simp only [List.length_cons, List.length_nil] at hi2
          omega
        rcases hcases with rfl | rfl
        · refine Or.inr ⟨n + 1, [], List.nil_prefix, ?_⟩
          rw [hshift n, seqPow_succ]
          simp [List.append_assoc]
        · refine Or.inr ⟨n + 1, [a₂], ⟨[a₁], rfl⟩, ?_⟩
          rw [hshift n, seqPow_succ]
          simp [List.append_assoc]
  · rintro (h | ⟨n, p, hp, rfl⟩)
    · exact Or.inl (h.trans ⟨[a₂], rfl⟩)
    · rw [mem_finitePrefixes_iff_take] at hp
      rcases hp with rfl | ⟨i, hi1, hi2, rfl⟩
      · cases n with
        | zero => exact Or.inl ⟨[a₂], rfl⟩
        | succ n =>
          refine Or.inr ⟨n, [a₁], ⟨[a₂], rfl⟩, ?_⟩
          rw [hshift n, seqPow_succ]
          simp [List.append_assoc]
      · have hcases : i = 1 ∨ i = 2 := by
          simp only [List.length_cons, List.length_nil] at hi2
          omega
        rcases hcases with rfl | rfl
        · refine Or.inr ⟨n, [], List.nil_prefix, ?_⟩
          rw [hshift n]
          simp
        · refine Or.inr ⟨n, [a₁], ⟨[a₂], rfl⟩, ?_⟩
          rw [hshift n]
          simp [List.append_assoc]

end DispatchingSeq

/-! ### Occurrence counts and used components (Section 3.3) -/

/-- Number of occurrences of element `x` in a finite list `l`. -/
noncomputable def countOcc {α : Type u} (x : α) (l : List α) : ℕ := by
  classical exact l.count x

@[simp]
theorem countOcc_nil {α : Type u} (x : α) : countOcc x ([] : List α) = 0 := by
  classical simp [countOcc]

@[simp]
theorem countOcc_cons_self {α : Type u} (x : α) (l : List α) :
    countOcc x (x :: l) = countOcc x l + 1 := by
  classical simp [countOcc]

@[simp]
theorem countOcc_cons_of_ne {α : Type u} {x y : α} (h : y ≠ x) (l : List α) :
    countOcc x (y :: l) = countOcc x l := by
  classical simp [countOcc, List.count_cons, beq_eq_false_iff_ne.mpr h]

@[simp]
theorem countOcc_append {α : Type u} (x : α) (l₁ l₂ : List α) :
    countOcc x (l₁ ++ l₂) = countOcc x l₁ + countOcc x l₂ := by
  classical simp [countOcc, List.count_append]

@[simp]
theorem countOcc_seqPow {α : Type u} (x : α) (ω : List α) (n : ℕ) :
    countOcc x (seqPow ω n) = n * countOcc x ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [ih, Nat.add_mul]

/-- An element occurs at least once in `l` iff it belongs to `l`. -/
theorem countOcc_pos_iff_mem {α : Type u} {x : α} {l : List α} :
    0 < countOcc x l ↔ x ∈ l := by
  classical simp [countOcc, List.count_pos_iff]

/-- Prefix monotonicity of occurrence counts. -/
theorem countOcc_le_of_isPrefix {α : Type u} (x : α) {l₁ l₂ : List α} (h : l₁ <+: l₂) :
    countOcc x l₁ ≤ countOcc x l₂ := by
  obtain ⟨t, rfl⟩ := h
  rw [countOcc_append]
  exact Nat.le_add_right _ _

/-- An activity instance `Act^j` (`main.tex:361, 390`) consisting of an activity identifier `act`
and a positive 1-based instance index `index ≥ 1`. -/
@[ext]
structure ActivityInstance (α : Type u) where
  /-- The activity identifier `Act`. -/
  act : α
  /-- The 1-based instance number `j ∈ ℕ_{>0}`. -/
  index : ℕ
  /-- Positivity `0 < j`. -/
  index_pos : 0 < index

/-- The set `𝒜_∈` of activities used in a dispatching sequence `seq = ω₁ ; (ω₂)^∞`
(`main.tex:386`). -/
def usedActivities {α : Type u} (seq : DispatchingSeq α) : Set α :=
  { act | act ∈ seq.transient ∨ act ∈ seq.periodic }

/-- Membership characterization for `usedActivities`. -/
theorem mem_usedActivities_iff {α : Type u} (seq : DispatchingSeq α) (act : α) :
    act ∈ usedActivities seq ↔ act ∈ seq.transient ∨ act ∈ seq.periodic :=
  Iff.rfl

/-- The set `ℛ_∈` of resources used in a dispatching sequence `seq` (`main.tex:386`). -/
def usedResources (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) :
    Set spec.Resource :=
  { r | ∃ act ∈ usedActivities seq, r ∈ (spec.activity act).usedResources }

/-- Membership characterization for `usedResources`. -/
theorem mem_usedResources_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (r : spec.Resource) :
    r ∈ usedResources spec seq ↔
      ∃ act ∈ usedActivities seq, r ∈ (spec.activity act).usedResources :=
  Iff.rfl

/-- The set `𝒫_∈` of peripherals used in a dispatching sequence `seq` (`main.tex:386`). -/
def usedPeripherals (spec : LSATSpec.{u}) (seq : DispatchingSeq spec.ActivityId) :
    Set spec.Periph :=
  { p | ∃ act ∈ usedActivities seq, ∃ n a, (spec.activity act).label n = .action a p }

/-- Membership characterization for `usedPeripherals`. -/
theorem mem_usedPeripherals_iff (spec : LSATSpec.{u})
    (seq : DispatchingSeq spec.ActivityId) (p : spec.Periph) :
    p ∈ usedPeripherals spec seq ↔
      ∃ act ∈ usedActivities seq, ∃ n a, (spec.activity act).label n = .action a p :=
  Iff.rfl

/-- The set `𝒜̃_∈` of activity instances used in a dispatching sequence `seq = ω₁ ; (ω₂)^∞`
(`main.tex:390`): instances `Act^j` with `1 ≤ j ≤ count(Act, ω₁)`, together with all `Act^j`
(`j ≥ 1`) for activities appearing in `ω₂`. -/
def usedActivityInstances {α : Type u} (seq : DispatchingSeq α) : Set (ActivityInstance α) :=
  { inst | inst.index ≤ countOcc inst.act seq.transient ∨ inst.act ∈ seq.periodic }

/-- Membership characterization for `usedActivityInstances`. -/
theorem mem_usedActivityInstances_iff {α : Type u} (seq : DispatchingSeq α)
    (inst : ActivityInstance α) :
    inst ∈ usedActivityInstances seq ↔
      inst.index ≤ countOcc inst.act seq.transient ∨ inst.act ∈ seq.periodic :=
  Iff.rfl

/-- Every used activity instance has its underlying activity in `usedActivities seq`. -/
theorem act_mem_usedActivities_of_mem_usedActivityInstances {α : Type u}
    {seq : DispatchingSeq α} {inst : ActivityInstance α}
    (h : inst ∈ usedActivityInstances seq) : inst.act ∈ usedActivities seq := by
  rcases h with hle | hper
  · exact Or.inl (countOcc_pos_iff_mem.mp (lt_of_lt_of_le inst.index_pos hle))
  · exact Or.inr hper

/-- An activity belongs to `usedActivities seq` iff it appears in some prefix of `seq`. -/
theorem mem_usedActivities_iff_exists_prefix {α : Type u}
    (seq : DispatchingSeq α) (act : α) :
    act ∈ usedActivities seq ↔ ∃ w ∈ seq.prefixes, act ∈ w := by
  constructor
  · rintro (htr | hper)
    · exact ⟨seq.transient, seq.transient_mem_prefixes, htr⟩
    · refine ⟨seq.transient ++ seqPow seq.periodic 1, seq.append_seqPow_mem_prefixes 1, ?_⟩
      simp [hper]
  · rintro ⟨w, hw, hmem⟩
    rcases hw with htr | ⟨n, ωp, hωp, rfl⟩
    · exact Or.inl (htr.subset hmem)
    · simp only [List.mem_append] at hmem
      rcases hmem with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (mem_seqPow_iff.mp h2).2
      · exact Or.inr (hωp.subset h3)

/-- An activity instance `Act^j` belongs to `usedActivityInstances seq` iff `Act` occurs at least
`j` times in some prefix of `seq`. -/
theorem mem_usedActivityInstances_iff_exists_prefix {α : Type u}
    (seq : DispatchingSeq α) (inst : ActivityInstance α) :
    inst ∈ usedActivityInstances seq ↔ ∃ w ∈ seq.prefixes, inst.index ≤ countOcc inst.act w := by
  constructor
  · rintro (hle | hper)
    · exact ⟨seq.transient, seq.transient_mem_prefixes, hle⟩
    · refine ⟨seq.transient ++ seqPow seq.periodic inst.index,
        seq.append_seqPow_mem_prefixes inst.index, ?_⟩
      have hpos : 1 ≤ countOcc inst.act seq.periodic := countOcc_pos_iff_mem.mpr hper
      rw [countOcc_append, countOcc_seqPow]
      have hmul : inst.index ≤ inst.index * countOcc inst.act seq.periodic :=
        Nat.le_mul_of_pos_right inst.index hpos
      omega
  · rintro ⟨w, hw, hle⟩
    rcases hw with htr | ⟨n, ωp, hωp, rfl⟩
    · exact Or.inl (hle.trans (countOcc_le_of_isPrefix inst.act htr))
    · by_cases hper : inst.act ∈ seq.periodic
      · exact Or.inr hper
      · left
        have hc0 : countOcc inst.act seq.periodic = 0 := by
          by_contra hne
          exact hper (countOcc_pos_iff_mem.mp (Nat.pos_of_ne_zero hne))
        have hcp : countOcc inst.act ωp = 0 := by
          have := countOcc_le_of_isPrefix inst.act hωp
          omega
        simp only [countOcc_append, countOcc_seqPow, hc0, hcp, mul_zero, add_zero] at hle
        exact hle

/-- Two dispatching sequences with identical prefix sets have identical `usedActivities`. -/
theorem usedActivities_eq_of_prefixes_eq {α : Type u} {seq₁ seq₂ : DispatchingSeq α}
    (h : seq₁.prefixes = seq₂.prefixes) :
    usedActivities seq₁ = usedActivities seq₂ := by
  ext act
  simp only [mem_usedActivities_iff_exists_prefix, h]

/-- Two dispatching sequences with identical prefix sets have identical `usedResources`. -/
theorem usedResources_eq_of_prefixes_eq (spec : LSATSpec.{u})
    {seq₁ seq₂ : DispatchingSeq spec.ActivityId} (h : seq₁.prefixes = seq₂.prefixes) :
    usedResources spec seq₁ = usedResources spec seq₂ := by
  simp only [usedResources, usedActivities_eq_of_prefixes_eq h]

/-- Two dispatching sequences with identical prefix sets have identical `usedPeripherals`. -/
theorem usedPeripherals_eq_of_prefixes_eq (spec : LSATSpec.{u})
    {seq₁ seq₂ : DispatchingSeq spec.ActivityId} (h : seq₁.prefixes = seq₂.prefixes) :
    usedPeripherals spec seq₁ = usedPeripherals spec seq₂ := by
  simp only [usedPeripherals, usedActivities_eq_of_prefixes_eq h]

/-- Two dispatching sequences with identical prefix sets have identical `usedActivityInstances`. -/
theorem usedActivityInstances_eq_of_prefixes_eq {α : Type u} {seq₁ seq₂ : DispatchingSeq α}
    (h : seq₁.prefixes = seq₂.prefixes) :
    usedActivityInstances seq₁ = usedActivityInstances seq₂ := by
  ext inst
  simp only [mem_usedActivityInstances_iff_exists_prefix, h]

end Papers.arxiv_2011_03249
