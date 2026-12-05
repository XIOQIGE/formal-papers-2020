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

public import Papers.arxiv_2011_03249.Combined

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Worked Examples, Unbounded Concurrency, and Non-Vacuity Witnesses

Formalizes the paper's concrete examples and behavioral claims in Thuijsman & Reniers,
*"Conversion of LSAT behavioral specifications to automata"* (`arXiv:2011.03249`):

- **Section 3.2 & Figure 2 / Figure 5 (`main.tex:357-381, 531-577`)**: the 6-node example activity
  DAG `Act` on resources `R1, R2` and peripherals `p1, p2`, the exact 12-state postset count of
  `B_{Act^1}`, and the **Unbounded Concurrency Theorem** (`ex1_unbounded_concurrency`) showing that
  for every `n ≥ 1`, `M^{Act ; Act^∞}` admits a trace in which `Act^n` executes action `a` on `p1`
  before any `Act^m` (`1 ≤ m ≤ n`) executes action `b` on `p2`, leaving `n` distinct activity
  instances simultaneously active.
- **Section 3.4.2 & Figure 4 (`main.tex:458-503`)**: claiming automata `C_{R1}` and `C_{R2}` for
  `seq = Act_A ; (Act_B ; Act_C)^∞`.
- **Section 3.6 & Figure 6 (`main.tex:610-647`)**: unmovable peripheral automaton `Q_{p_u}`
  (actions `a, b`) and movable peripheral automaton `Q_{p_m}` (positions `left, middle, right` with
  adjacent movements only).
- **Section 3.7 (`main.tex:716-718`)**: joint non-vacuity witness for
  `language_combinedSystemAutomaton_eq_of_isCompleteFor` on a nontrivial specification with both
  unmovable and movable peripherals and three distinct complete dispatching-sequence sets
  (including the paper's unrolling pair `A_1 ; A_2 ; (A_1 ; A_2)^∞` vs `A_1 ; (A_2 ; A_1)^∞` and an
  infinite family of finite dispatching sequences).
-/

public section

namespace Papers.arxiv_2011_03249

open Cslib Cslib.Automata

/-! ### Example 1: Activity DAG (Figures 2 & 5) and Unbounded Concurrency (Section 3.2) -/

/-- Resources `{R1, R2}` for the Section 3.2 / Figure 2–5 example. -/
inductive Ex1Resource where
  /-- Resource `R1` containing peripheral `p1`. -/
  | R1
  /-- Resource `R2` containing peripheral `p2`. -/
  | R2
  deriving DecidableEq, Repr

/-- Unmovable peripherals `{p1, p2}` for the Section 3.2 / Figure 2–5 example. -/
inductive Ex1Periph where
  /-- Peripheral `p1` on `R1`. -/
  | p1
  /-- Peripheral `p2` on `R2`. -/
  | p2
  deriving DecidableEq, Repr

/-- Actions `{a, b}` for the Section 3.2 / Figure 2–5 example. -/
inductive Ex1Action where
  /-- Action `a` executed on `p1`. -/
  | a
  /-- Action `b` executed on `p2`. -/
  | b
  deriving DecidableEq, Repr

/-- Six nodes `{n1, ..., n6}` of the activity DAG in Figure 2 / Figure 5 (`main.tex:536-570`). -/
inductive Ex1Node where
  /-- Claim `R1`. -/
  | n1
  /-- Claim `R2`. -/
  | n2
  /-- Action `(a, p1)`. -/
  | n3
  /-- Action `(b, p2)`. -/
  | n4
  /-- Release `R1`. -/
  | n5
  /-- Release `R2`. -/
  | n6
  deriving DecidableEq, Repr

/-- Hardware layer for the Section 3.2 / Figure 2–5 example. -/
abbrev ex1Hardware : LSATHardware.{0} where
  Resource := Ex1Resource
  UnmovablePeriph := Ex1Periph
  MovablePeriph := PEmpty
  Pos := PEmpty
  positions p := p.elim
  resourceOf
    | .inl .p1 => .R1
    | .inl .p2 => .R2
    | .inr p => p.elim
  UnmovableAction := Ex1Action
  MovableAction := PEmpty
  unmovActionPeriph
    | .a => .p1
    | .b => .p2
  movActionPeriph a := a.elim
  srcPos a := a.elim
  tgtPos a := a.elim
  srcPos_mem a := a.elim
  tgtPos_mem a := a.elim

/-- Dependency edges of the Figure 2 / Figure 5 activity DAG (`main.tex:536-570`):
`n1 → n3`, `n3 → n5`, `n2 → n4`, `n3 → n4`, `n4 → n6`. -/
def ex1Edge : Ex1Node → Ex1Node → Prop
  | .n1, .n3 => True
  | .n3, .n5 => True
  | .n2, .n4 => True
  | .n3, .n4 => True
  | .n4, .n6 => True
  | _, _ => False

private def ex1Rank : Ex1Node → ℕ
  | .n1 => 0
  | .n2 => 0
  | .n3 => 1
  | .n4 => 2
  | .n5 => 2
  | .n6 => 3

private theorem ex1Edge_rank_lt {u v : Ex1Node} (h : ex1Edge u v) : ex1Rank u < ex1Rank v := by
  cases u <;> cases v <;> simp [ex1Edge, ex1Rank] at h ⊢

private theorem ex1Edge_transGen_rank_lt {u v : Ex1Node} (h : Relation.TransGen ex1Edge u v) :
    ex1Rank u < ex1Rank v := by
  induction h with
  | single he => exact ex1Edge_rank_lt he
  | tail _ he ih => exact Nat.lt_trans ih (ex1Edge_rank_lt he)

/-- Node label mapping `M` for Figure 2 / Figure 5 (`main.tex:554-570`). -/
def ex1Label : Ex1Node → NodeLabel ex1Hardware.Action ex1Hardware.Periph ex1Hardware.Resource
  | .n1 => .resource .R1 .cl
  | .n2 => .resource .R2 .cl
  | .n3 => .action (.inl .a) (.inl .p1)
  | .n4 => .action (.inl .b) (.inl .p2)
  | .n5 => .resource .R1 .rl
  | .n6 => .resource .R2 .rl

/-- Well-formed LSAT activity `Act` of Figure 2 / Figure 5 (`main.tex:360-372, 531-577`). -/
def ex1Activity : Activity ex1Hardware Ex1Node where
  edge := ex1Edge
  acyclic := ⟨fun n h ↦ Nat.lt_irrefl (ex1Rank n) (ex1Edge_transGen_rank_lt h)⟩
  label := ex1Label
  action_on_periph n a p h := by
    cases n <;> simp only [ex1Label] at h <;> cases h <;>
      rw [LSATHardware.actionPeriph_inl]
  periph_sequential n₁ n₂ a₁ a₂ p h₁ h₂ hne := by
    cases n₁ <;> cases n₂ <;> simp only [ex1Label] at h₁ h₂ <;>
      cases h₁ <;> cases h₂ <;> exact (hne rfl).elim
  action_between_claim_release n a p h := by
    cases n <;> simp only [ex1Label] at h <;> cases h
    · exact ⟨⟨.n1, rfl, .single trivial⟩, ⟨.n5, rfl, .single trivial⟩⟩
    · exact ⟨⟨.n2, rfl, .single trivial⟩, ⟨.n6, rfl, .single trivial⟩⟩
  claim_unique n₁ n₂ r h₁ h₂ := by
    cases n₁ <;> cases n₂ <;> simp only [ex1Label] at h₁ h₂ <;>
      cases h₁ <;> cases h₂ <;> rfl
  release_unique n₁ n₂ r h₁ h₂ := by
    cases n₁ <;> cases n₂ <;> simp only [ex1Label] at h₁ h₂ <;>
      cases h₁ <;> cases h₂ <;> rfl
  claim_succeeded_by_release c r hc := by
    cases c <;> simp only [ex1Label] at hc <;> cases hc
    · exact ⟨.n5, rfl, .tail (.single (b := Ex1Node.n3) trivial) trivial⟩
    · exact ⟨.n6, rfl, .tail (.single (b := Ex1Node.n4) trivial) trivial⟩
  release_preceded_by_claim l r hl := by
    cases l <;> simp only [ex1Label] at hl <;> cases hl
    · exact ⟨.n1, rfl, .tail (.single (b := Ex1Node.n3) trivial) trivial⟩
    · exact ⟨.n2, rfl, .tail (.single (b := Ex1Node.n4) trivial) trivial⟩

/-- LSAT specification for the Section 3.2 / Figure 2–5 unbounded-concurrency example. -/
abbrev ex1Spec : LSATSpec.{0} where
  toLSATHardware := ex1Hardware
  ActivityId := Unit
  ActNode _ := Ex1Node
  activity _ := ex1Activity

/-- Dispatching sequence `seq = Act ; (Act)^∞` of Section 3.2 (`main.tex:360`). -/
def ex1Seq : DispatchingSeq ex1Spec.ActivityId :=
  ⟨[()], [()]⟩

/-- Helper: finite-set decision predicate for postsets of `ex1Activity`. -/
private def ex1IsPostsetBool (s : Finset Ex1Node) : Bool :=
  (decide (Ex1Node.n1 ∈ s) → decide (Ex1Node.n3 ∈ s)) &&
  (decide (Ex1Node.n3 ∈ s) → decide (Ex1Node.n5 ∈ s)) &&
  (decide (Ex1Node.n2 ∈ s) → decide (Ex1Node.n4 ∈ s)) &&
  (decide (Ex1Node.n3 ∈ s) → decide (Ex1Node.n4 ∈ s)) &&
  (decide (Ex1Node.n4 ∈ s) → decide (Ex1Node.n6 ∈ s))

private local instance instFintypeEx1Node : Fintype Ex1Node where
  elems := {.n1, .n2, .n3, .n4, .n5, .n6}
  complete x := by cases x <;> decide

private theorem ex1_isPostset_iff_bool (s : Finset Ex1Node) :
    ex1Activity.IsPostset (s : Set Ex1Node) ↔ ex1IsPostsetBool s = true := by
  rw [Activity.isPostset_iff]
  simp only [ex1Activity, ex1IsPostsetBool, Bool.and_eq_true, decide_eq_true_eq, Finset.mem_coe]
  constructor
  · intro h
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro h1; by_contra h3; exact h (m := .n1) (n := .n3) trivial h3 h1
    · intro h3; by_contra h5; exact h (m := .n3) (n := .n5) trivial h5 h3
    · intro h2; by_contra h4; exact h (m := .n2) (n := .n4) trivial h4 h2
    · intro h3; by_contra h4; exact h (m := .n3) (n := .n4) trivial h4 h3
    · intro h4; by_contra h6; exact h (m := .n4) (n := .n6) trivial h6 h4
  · rintro ⟨⟨⟨⟨h13, h35⟩, h24⟩, h34⟩, h46⟩ m n hedge hn hm
    cases m <;> cases n <;> simp only [ex1Edge] at hedge
    · exact hn (h13 hm)
    · exact hn (h24 hm)
    · exact hn (h34 hm)
    · exact hn (h35 hm)
    · exact hn (h46 hm)

/-- Figure 5 state-space verification (`main.tex:533-577`): the activity automaton `B_{Act^1}` for
the Figure 2 DAG has exactly 12 postset states (`L0L0` through `L3L3`). -/
theorem ex1_activityAutomaton_card_postsets :
    ∃ S : Finset (Finset Ex1Node), S.card = 12 ∧
      ∀ s : Finset Ex1Node, s ∈ S ↔ ex1Activity.IsPostset (s : Set Ex1Node) := by
  refine ⟨Finset.univ.filter (fun s ↦ ex1IsPostsetBool s = true), by decide, fun s ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ex1_isPostset_iff_bool]

/-- Three-event burst in which activity instance `Act^k` claims `R1`, executes action `a` on `p1`,
and releases `R1` (`main.tex:363, 375`). -/
def ex1Burst (k : ℕ) (hk : 0 < k) : List (LSATEvent ex1Spec) :=
  [ .resource ⟨(), k, hk⟩ .cl .R1,
    .action ⟨(), k, hk⟩ (.inl .a) (.inl .p1),
    .resource ⟨(), k, hk⟩ .rl .R1 ]

/-- Unbounded-concurrency trace executing `ex1Burst 1`, ..., `ex1Burst n` sequentially on `R1`
without ever executing action `b` on `p2` (`main.tex:374-377`). -/
def ex1ConcurrencyTrace : ℕ → List (LSATEvent ex1Spec)
  | 0 => []
  | n + 1 => ex1ConcurrencyTrace n ++ ex1Burst (n + 1) (Nat.succ_pos n)

private theorem ex1_usedResources_act (r : Ex1Resource) :
    r ∈ (ex1Spec.activity ()).usedResources := by
  cases r with
  | R1 => exact ((ex1Spec.activity ()).mem_usedResources_iff_exists_claim .R1).mpr ⟨.n1, rfl⟩
  | R2 => exact ((ex1Spec.activity ()).mem_usedResources_iff_exists_claim .R2).mpr ⟨.n2, rfl⟩

/-- Every activity instance `Act^k` (`k ≥ 1`) is used by `ex1Seq = Act ; Act^∞`. -/
theorem ex1_usedActivityInstances_all (inst : ActivityInstance ex1Spec.ActivityId) :
    inst ∈ usedActivityInstances ex1Seq := by
  rw [mem_usedActivityInstances_iff]
  rcases inst with ⟨⟨⟩, k, hk⟩
  exact Or.inr (List.mem_singleton_self ())

private theorem ex1_burst_mem_alphabet (k : ℕ) (hk : 0 < k) :
    ∀ e ∈ ex1Burst k hk, e ∈ (systemAutomaton ex1Spec ex1Seq).alphabet := by
  intro e he
  simp only [ex1Burst, List.mem_cons, List.not_mem_nil, or_false] at he
  rw [mem_systemAutomaton_alphabet_iff]
  rcases he with rfl | rfl | rfl
  · exact Or.inl ⟨⟨(), k, hk⟩, ex1_usedActivityInstances_all _, .R1,
      ex1_usedResources_act .R1, Or.inl rfl⟩
  · exact Or.inr ⟨⟨(), k, hk⟩, ex1_usedActivityInstances_all _, .n3, .inl .a, .inl .p1, rfl, rfl⟩
  · exact Or.inl ⟨⟨(), k, hk⟩, ex1_usedActivityInstances_all _, .R1,
      ex1_usedResources_act .R1, Or.inr rfl⟩

private theorem ex1_trace_mem_alphabet (n : ℕ) :
    ∀ e ∈ ex1ConcurrencyTrace n, e ∈ (systemAutomaton ex1Spec ex1Seq).alphabet := by
  induction n with
  | zero => intro e he; cases he
  | succ n ih =>
    intro e he
    simp only [ex1ConcurrencyTrace, List.mem_append] at he
    rcases he with h1 | h2
    · exact ih e h1
    · exact ex1_burst_mem_alphabet (n + 1) (Nat.succ_pos n) e h2

private theorem ex1_proj_avail_R1 (n : ℕ) :
    (availabilityAutomaton ex1Spec ex1Seq .R1).MTr .released
      (projectWord (availabilityAutomaton ex1Spec ex1Seq .R1).alphabet (ex1ConcurrencyTrace n))
      .released := by
  induction n with
  | zero =>
    simp only [ex1ConcurrencyTrace, projectWord_nil]
    exact .refl
  | succ n ih =>
    simp only [ex1ConcurrencyTrace, projectWord_append]
    refine LTS.MTr.comp _ ih ?_
    have hcl : (LSATEvent.resource ⟨(), n + 1, Nat.succ_pos n⟩ .cl .R1 : LSATEvent ex1Spec) ∈
        (availabilityAutomaton ex1Spec ex1Seq .R1).alphabet :=
      (mem_availabilityAutomaton_alphabet_iff _ _ _ _).mpr
        ⟨⟨(), n + 1, Nat.succ_pos n⟩, ex1_usedActivityInstances_all _,
          ex1_usedResources_act .R1, Or.inl rfl⟩
    have ha : (LSATEvent.action ⟨(), n + 1, Nat.succ_pos n⟩ (.inl .a) (.inl .p1) :
          LSATEvent ex1Spec) ∉
        (availabilityAutomaton ex1Spec ex1Seq .R1).alphabet := by
      intro h
      rcases (mem_availabilityAutomaton_alphabet_iff _ _ _ _).mp h with
        ⟨_, _, _, h1 | h2⟩
      · cases h1
      · cases h2
    have hrl : (LSATEvent.resource ⟨(), n + 1, Nat.succ_pos n⟩ .rl .R1 : LSATEvent ex1Spec) ∈
        (availabilityAutomaton ex1Spec ex1Seq .R1).alphabet :=
      (mem_availabilityAutomaton_alphabet_iff _ _ _ _).mpr
        ⟨⟨(), n + 1, Nat.succ_pos n⟩, ex1_usedActivityInstances_all _,
          ex1_usedResources_act .R1, Or.inr rfl⟩
    simp only [ex1Burst, projectWord_cons_of_mem hcl, projectWord_cons_of_not_mem ha,
      projectWord_cons_of_mem hrl, projectWord_nil]
    refine .stepL (s2 := .claimed) ?_ (.stepL ?_ .refl)
    · exact (availabilityAutomaton_tr_iff ..).mpr
        ⟨⟨(), n + 1, Nat.succ_pos n⟩, ex1_usedActivityInstances_all _,
          ex1_usedResources_act .R1, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact (availabilityAutomaton_tr_iff ..).mpr
        ⟨⟨(), n + 1, Nat.succ_pos n⟩, ex1_usedActivityInstances_all _,
          ex1_usedResources_act .R1, Or.inr ⟨rfl, rfl, rfl⟩⟩

private theorem ex1_proj_avail_R2 (n : ℕ) :
    projectWord (availabilityAutomaton ex1Spec ex1Seq .R2).alphabet
      (ex1ConcurrencyTrace n) = [] := by
  refine projectWord_eq_nil fun e he hmem ↦ ?_
  obtain ⟨_, _, _, h1 | h2⟩ := (mem_availabilityAutomaton_alphabet_iff _ _ _ _).mp hmem
  · induction n with
    | zero => cases he
    | succ n ih =>
      simp only [ex1ConcurrencyTrace, ex1Burst, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with hprev | hcl | ha | hrl
      · exact ih hprev
      · rw [hcl] at h1; cases h1
      · rw [ha] at h1; cases h1
      · rw [hrl] at h1; cases h1
  · induction n with
    | zero => cases he
    | succ n ih =>
      simp only [ex1ConcurrencyTrace, ex1Burst, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with hprev | hcl | ha | hrl
      · exact ih hprev
      · rw [hcl] at h2; cases h2
      · rw [ha] at h2; cases h2
      · rw [hrl] at h2; cases h2

private theorem ex1_proj_claim_R1 (n : ℕ) :
    projectWord (claimingAutomaton ex1Spec ex1Seq .R1).alphabet (ex1ConcurrencyTrace n) =
      instantiateClaims ex1Spec .R1 (List.replicate n ()) := by
  induction n with
  | zero =>
    simp only [ex1ConcurrencyTrace, projectWord_nil]
    exact (instantiateClaims_nil ex1Spec .R1).symm
  | succ n ih =>
    have hcl : (LSATEvent.resource ⟨(), n + 1, Nat.succ_pos n⟩ .cl .R1 : LSATEvent ex1Spec) ∈
        (claimingAutomaton ex1Spec ex1Seq .R1).alphabet :=
      (mem_claimingAutomaton_alphabet_iff _ _ _ _).mpr
        ⟨⟨(), n + 1, Nat.succ_pos n⟩, ex1_usedActivityInstances_all _,
          ex1_usedResources_act .R1, rfl⟩
    have ha : (LSATEvent.action ⟨(), n + 1, Nat.succ_pos n⟩ (.inl .a) (.inl .p1) :
          LSATEvent ex1Spec) ∉
        (claimingAutomaton ex1Spec ex1Seq .R1).alphabet := by
      intro h
      obtain ⟨_, _, _, hbad⟩ := (mem_claimingAutomaton_alphabet_iff _ _ _ _).mp h
      cases hbad
    have hrl : (LSATEvent.resource ⟨(), n + 1, Nat.succ_pos n⟩ .rl .R1 : LSATEvent ex1Spec) ∉
        (claimingAutomaton ex1Spec ex1Seq .R1).alphabet := by
      intro h
      obtain ⟨_, _, _, hbad⟩ := (mem_claimingAutomaton_alphabet_iff _ _ _ _).mp h
      cases hbad
    have hcnt : 1 + countOcc (() : ex1Spec.ActivityId) (List.replicate n ()) = n + 1 := by
      have hcount_rep : ∀ m, countOcc (() : ex1Spec.ActivityId) (List.replicate m ()) = m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => simp [List.replicate_succ, ihm]
      rw [hcount_rep n]
      omega
    simp only [ex1ConcurrencyTrace, projectWord_append, ih, ex1Burst,
      projectWord_cons_of_mem hcl, projectWord_cons_of_not_mem ha,
      projectWord_cons_of_not_mem hrl, projectWord_nil]
    rw [List.replicate_succ', instantiateClaims_append_singleton]
    have hinst : (⟨(), n + 1, Nat.succ_pos n⟩ : ActivityInstance ex1Spec.ActivityId) =
        ⟨(), 1 + countOcc (() : ex1Spec.ActivityId) (List.replicate n ()),
          Nat.add_pos_left Nat.one_pos _⟩ :=
      ActivityInstance.ext rfl hcnt.symm
    rw [hinst]

private theorem ex1_replicate_mem_reduce_R1 (n : ℕ) :
    (List.replicate n () : List ex1Spec.ActivityId) ∈
      (reduceDispatchingSeq ex1Spec ex1Seq .R1).prefixes := by
  rw [prefixes_reduceDispatchingSeq]
  refine ⟨(List.replicate n () : List ex1Spec.ActivityId), ?_, ?_⟩
  · rw [DispatchingSeq.mem_prefixes_iff]
    cases n with
    | zero => exact Or.inl List.nil_prefix
    | succ m =>
      refine Or.inr ⟨m, [], List.nil_prefix, ?_⟩
      have hpow : ∀ k, seqPow ([()] : List ex1Spec.ActivityId) k = List.replicate k () := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk => simp [seqPow_succ, ihk, List.replicate_succ']
      simp [ex1Seq, hpow, List.replicate_succ]
  · induction n with
    | zero => exact reduceSeq_nil ex1Spec .R1
    | succ m ihm =>
      simp [List.replicate_succ, reduceSeq_cons_of_mem ex1Spec (ex1_usedResources_act .R1), ihm]

private theorem ex1_proj_claim_R2 (n : ℕ) :
    projectWord (claimingAutomaton ex1Spec ex1Seq .R2).alphabet (ex1ConcurrencyTrace n) = [] := by
  refine projectWord_eq_nil fun e he hmem ↦ ?_
  obtain ⟨_, _, _, h1⟩ := (mem_claimingAutomaton_alphabet_iff _ _ _ _).mp hmem
  induction n with
  | zero => cases he
  | succ n ih =>
    simp only [ex1ConcurrencyTrace, ex1Burst, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with hprev | hcl | ha | hrl
    · exact ih hprev
    · rw [hcl] at h1; cases h1
    · rw [ha] at h1; cases h1
    · rw [hrl] at h1; cases h1

/-- Postset `L3L0 = {n2, n4, n6}` reached after executing `cl R1`, `(a, p1)`, `rl R1`
(`main.tex:547`). -/
private def ex1L3L0 : Set Ex1Node := { .n2, .n4, .n6 }

private theorem ex1L3L0_isPostset : ex1Activity.IsPostset ex1L3L0 := by
  rw [Activity.isPostset_iff]
  intro m n hedge hn hm
  cases m <;> cases n <;> cases hedge
  · simp only [ex1L3L0, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self] at hm
  · exact hn (Or.inr (Or.inl rfl))
  · exact hn (Or.inr (Or.inl rfl))
  · simp only [ex1L3L0, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self] at hm
  · exact hn (Or.inr (Or.inr rfl))

private theorem ex1_nodeEvent_n1 (inst : ActivityInstance ex1Spec.ActivityId) :
    nodeEvent ex1Spec inst ((ex1Spec.activity inst.act).label .n1) =
      .resource inst .cl .R1 := by
  rw [show (ex1Spec.activity inst.act).label .n1 = .resource .R1 .cl from rfl, nodeEvent_resource]

private theorem ex1_nodeEvent_n3 (inst : ActivityInstance ex1Spec.ActivityId) :
    nodeEvent ex1Spec inst ((ex1Spec.activity inst.act).label .n3) =
      .action inst (.inl .a) (.inl .p1) := by
  rw [show (ex1Spec.activity inst.act).label .n3 = .action (.inl .a) (.inl .p1) from rfl,
    nodeEvent_action]

private theorem ex1_nodeEvent_n5 (inst : ActivityInstance ex1Spec.ActivityId) :
    nodeEvent ex1Spec inst ((ex1Spec.activity inst.act).label .n5) =
      .resource inst .rl .R1 := by
  rw [show (ex1Spec.activity inst.act).label .n5 = .resource .R1 .rl from rfl, nodeEvent_resource]

private theorem ex1_burst_mtr (inst : ActivityInstance ex1Spec.ActivityId) :
    (activityAutomaton ex1Spec inst).MTr
      ⟨Set.univ, (ex1Spec.activity inst.act).isPostset_univ⟩
      (ex1Burst inst.index inst.index_pos)
      ⟨ex1L3L0, ex1L3L0_isPostset⟩ := by
  have hp1 : ex1Activity.IsPostset (Set.univ \ {.n1}) := by
    rw [ex1Activity.isPostset_diff_singleton_iff ex1Activity.isPostset_univ (Set.mem_univ _)]
    intro m _ h; cases m <;> exact False.elim h
  have hp2 : ex1Activity.IsPostset ((Set.univ \ {.n1}) \ {.n3}) := by
    rw [ex1Activity.isPostset_diff_singleton_iff hp1 (by simp)]
    intro m hm h
    cases m <;> first | exact False.elim h | exact hm.2 rfl
  have hp3 : ((Set.univ \ {.n1}) \ {.n3}) \ {.n5} = ex1L3L0 := by
    ext x
    cases x <;>
      simp only [ex1L3L0, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
        reduceCtorEq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        or_self, or_true, true_or]
  rcases inst with ⟨⟨⟩, k, hk⟩
  refine .stepL (s2 := ⟨Set.univ \ {.n1}, hp1⟩)
    ((activityAutomaton_tr_iff ..).mpr ⟨.n1, trivial, (ex1_nodeEvent_n1 _).symm, rfl⟩)
    ?_
  refine .stepL (s2 := ⟨(Set.univ \ {.n1}) \ {.n3}, hp2⟩)
    ((activityAutomaton_tr_iff ..).mpr ⟨.n3, by simp, (ex1_nodeEvent_n3 _).symm, rfl⟩)
    ?_
  refine .stepL (s2 := ⟨ex1L3L0, ex1L3L0_isPostset⟩)
    ((activityAutomaton_tr_iff ..).mpr ⟨.n5, by simp, (ex1_nodeEvent_n5 _).symm, hp3.symm⟩)
    .refl

private theorem ex1_proj_activity_le (n : ℕ) (inst : ActivityInstance ex1Spec.ActivityId) :
    (inst.index ≤ n →
      projectWord (activityAutomaton ex1Spec inst).alphabet (ex1ConcurrencyTrace n) =
        ex1Burst inst.index inst.index_pos) ∧
    (n < inst.index →
      projectWord (activityAutomaton ex1Spec inst).alphabet (ex1ConcurrencyTrace n) = []) := by
  have hburst_eq : ∀ k (hk : 0 < k),
      (inst.index = k →
        projectWord (activityAutomaton ex1Spec inst).alphabet (ex1Burst k hk) =
          ex1Burst inst.index inst.index_pos) ∧
      (inst.index ≠ k →
        projectWord (activityAutomaton ex1Spec inst).alphabet (ex1Burst k hk) = []) := by
    intro k hk
    rcases inst with ⟨⟨⟩, j, hj⟩
    constructor
    · rintro rfl
      refine projectWord_eq_self fun e he ↦ ?_
      simp only [ex1Burst, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [mem_activityAutomaton_alphabet_iff]
      rcases he with rfl | rfl | rfl
      · exact ⟨.n1, (ex1_nodeEvent_n1 _).symm⟩
      · exact ⟨.n3, (ex1_nodeEvent_n3 _).symm⟩
      · exact ⟨.n5, (ex1_nodeEvent_n5 _).symm⟩
    · intro hne
      refine projectWord_eq_nil fun e he hmem ↦ ?_
      obtain ⟨nd, hnd⟩ := (mem_activityAutomaton_alphabet_iff _ _ _).mp hmem
      simp only [ex1Burst, List.mem_cons, List.not_mem_nil, or_false] at he
      cases hlab : (ex1Spec.activity ()).label nd with
      | action a p =>
        rw [hlab, nodeEvent_action] at hnd
        rcases he with rfl | rfl | rfl
        · cases hnd
        · cases hnd; exact hne rfl
        · cases hnd
      | resource r op =>
        rw [hlab, nodeEvent_resource] at hnd
        rcases he with rfl | rfl | rfl
        · cases hnd; exact hne rfl
        · cases hnd
        · cases hnd; exact hne rfl
  induction n with
  | zero =>
    exact ⟨fun h ↦ by have := inst.index_pos; omega, fun _ ↦ by simp [ex1ConcurrencyTrace]⟩
  | succ n ih =>
    constructor
    · intro hle
      simp only [ex1ConcurrencyTrace, projectWord_append]
      by_cases heq : inst.index = n + 1
      · rw [ih.2 (by omega), List.nil_append, (hburst_eq (n + 1) (Nat.succ_pos n)).1 heq]
      · rw [ih.1 (by omega), (hburst_eq (n + 1) (Nat.succ_pos n)).2 heq, List.append_nil]
    · intro hlt
      simp only [ex1ConcurrencyTrace, projectWord_append]
      rw [ih.2 (by omega), (hburst_eq (n + 1) (Nat.succ_pos n)).2 (by omega), List.append_nil]

/-- **Unbounded Concurrency Theorem** (Section 3.2, `main.tex:374-377`): for every `n ≥ 1`, the
combined system automaton `M^{Act ; Act^∞}` for the Figure 2 activity admits a trace `w` and a
reached global state `sₜ` from an initial state `s₀` in which:
1. `Act^n` has performed action `a` on peripheral `p1`,
2. no activity instance `Act^m` (`1 ≤ m ≤ n`) has performed action `b` on peripheral `p2`, and
3. all `n` distinct activity instances `Act^1, ..., Act^n` are simultaneously active (strictly
   between initial postset `N` and completed postset `∅`). -/
theorem ex1_unbounded_concurrency (n : ℕ) (hn : 0 < n) :
    ∃ (w : List (LSATEvent ex1Spec))
      (s₀ : SystemState ex1Spec ex1Seq) (sₜ : SystemState ex1Spec ex1Seq),
      s₀ ∈ (systemAutomaton ex1Spec ex1Seq).start ∧
      (systemAutomaton ex1Spec ex1Seq).MTr s₀ w sₜ ∧
      (LSATEvent.action ⟨(), n, hn⟩ (.inl Ex1Action.a) (.inl Ex1Periph.p1) :
        LSATEvent ex1Spec) ∈ w ∧
      (∀ m (hm : 0 < m), m ≤ n →
        (LSATEvent.action ⟨(), m, hm⟩ (.inl Ex1Action.b) (.inl Ex1Periph.p2) :
          LSATEvent ex1Spec) ∉ w) ∧
      (∀ m (hm : 0 < m), m ≤ n →
        let idx : ComponentIdx ex1Spec ex1Seq :=
          .activity ⟨(), m, hm⟩ (ex1_usedActivityInstances_all _)
        (sₜ idx).1 ≠ Set.univ ∧ (sₜ idx).1 ≠ ∅) := by
  -- Build initial and target global states directly for `w = ex1ConcurrencyTrace n`
  have hperiph_run : ∀ p (hp : p ∈ usedPeripherals ex1Spec ex1Seq),
      ∃ s t, s ∈ (peripheralAutomaton ex1Spec ex1Seq p).start ∧
        (peripheralAutomaton ex1Spec ex1Seq p).MTr s
          (projectWord (peripheralAutomaton ex1Spec ex1Seq p).alphabet
            (ex1ConcurrencyTrace n)) t := by
    intro p hp
    cases p with
    | inl pu =>
      have hlang : projectWord (unmovablePeripheralAutomaton ex1Spec ex1Seq pu).alphabet
            (ex1ConcurrencyTrace n) ∈ (unmovablePeripheralAutomaton ex1Spec ex1Seq pu).language :=
        (unmovablePeripheralAutomaton_language_iff ex1Spec ex1Seq pu hp _).mpr
          (fun e he ↦ (mem_projectWord_iff.mp he).2)
      obtain ⟨s, hs, t, hm⟩ := (Automaton.mem_language_iff _ _).mp hlang
      rw [peripheralAutomaton_inl]
      exact ⟨s, t, hs, hm⟩
    | inr pm => exact pm.elim
  choose ps pt hps hpmtr using hperiph_run
  let s₀ : SystemState ex1Spec ex1Seq := fun idx ↦
    match idx with
    | .availability _ _ => ULift.up .released
    | .claiming r _ => ⟨[], (reduceDispatchingSeq ex1Spec ex1Seq r).nil_mem_prefixes⟩
    | .activity inst _ => ⟨Set.univ, (ex1Spec.activity inst.act).isPostset_univ⟩
    | .peripheral p hp => ps p hp
  let sₜ : SystemState ex1Spec ex1Seq := fun idx ↦
    match idx with
    | .availability _ _ => ULift.up .released
    | .claiming .R1 _ => ⟨List.replicate n (), ex1_replicate_mem_reduce_R1 n⟩
    | .claiming .R2 _ => ⟨[], (reduceDispatchingSeq ex1Spec ex1Seq .R2).nil_mem_prefixes⟩
    | .activity inst _ =>
      if inst.index ≤ n then ⟨ex1L3L0, ex1L3L0_isPostset⟩
      else ⟨Set.univ, (ex1Spec.activity inst.act).isPostset_univ⟩
    | .peripheral p hp => pt p hp
  refine ⟨ex1ConcurrencyTrace n, s₀, sₜ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_systemAutomaton_start_iff]
    exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun p hp ↦ hps p hp⟩
  · rw [systemAutomaton_mtr_iff]
    refine ⟨ex1_trace_mem_alphabet n, ?_, ?_, ?_, ?_⟩
    · intro r _
      cases r with
      | R1 => exact ex1_proj_avail_R1 n
      | R2 =>
        dsimp only [s₀, sₜ]
        rw [ex1_proj_avail_R2 n]
        exact .refl
    · intro r _
      cases r with
      | R1 =>
        exact (claimingAutomaton_mtr_iff ex1Spec ex1Seq .R1 _ _).mpr (ex1_proj_claim_R1 n)
      | R2 =>
        dsimp only [s₀, sₜ]
        rw [ex1_proj_claim_R2 n]
        exact .refl
    · intro inst _
      dsimp only [s₀, sₜ]
      split_ifs with hle
      · rw [(ex1_proj_activity_le n inst).1 hle]
        exact ex1_burst_mtr inst
      · rw [(ex1_proj_activity_le n inst).2 (Nat.lt_of_not_ge hle)]
        exact .refl
    · intro p hp
      exact hpmtr p hp
  · -- `Act^n` executes `(a, p1)` in `ex1ConcurrencyTrace n`
    cases n with
    | zero => omega
    | succ k =>
      simp only [ex1ConcurrencyTrace, ex1Burst, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false]
      exact Or.inr (Or.inr (Or.inl trivial))
  · -- No `Act^m` executes `(b, p2)` in `ex1ConcurrencyTrace n`
    intro m hm _ hmem
    suffices hno : ∀ k,
        (LSATEvent.action ⟨(), m, hm⟩ (.inl Ex1Action.b) (.inl Ex1Periph.p2) :
          LSATEvent ex1Spec) ∉ ex1ConcurrencyTrace k from hno n hmem
    intro k
    induction k with
    | zero => intro h; cases h
    | succ k ih =>
      intro h
      simp only [ex1ConcurrencyTrace, ex1Burst, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at h
      rcases h with hprev | h1 | h2 | h3
      · exact ih hprev
      · cases h1
      · cases h2
      · cases h3
  · -- All `n` instances `Act^1, ..., Act^n` are in `ex1L3L0`, which is neither `Set.univ` nor `∅`
    intro m hm hle
    dsimp only [sₜ]
    simp only [hle, ↓reduceIte]
    constructor
    · intro hEq
      have h1 : Ex1Node.n1 ∈ ex1L3L0 := hEq ▸ Set.mem_univ Ex1Node.n1
      simp only [ex1L3L0, Set.mem_insert_iff, Set.mem_singleton_iff, reduceCtorEq, or_self] at h1
    · intro hEq
      have h2 : Ex1Node.n2 ∈ (∅ : Set Ex1Node) :=
        hEq ▸ (by simp only [ex1L3L0, Set.mem_insert_iff, Set.mem_singleton_iff, true_or])
      exact h2

/-! ### Example 2: Claiming Automata (Figure 4), Peripheral Automata (Figure 6), and
Joint Non-Vacuity Witness for Complete-Set Invariance (Section 3.7) -/

/-- Unmovable peripheral `{p_u}` for Example 2 (`fig:peripheralunmovable`). -/
inductive Ex2UnmovPeriph where
  /-- Unmovable peripheral `p_u` on resource `R1`. -/
  | pu
  deriving DecidableEq, Repr

/-- Movable peripheral `{p_m}` for Example 2 (`fig:peripheralmovable`). -/
inductive Ex2MovPeriph where
  /-- Movable peripheral `p_m` on resource `R2`. -/
  | pm
  deriving DecidableEq, Repr

/-- Positions `{left, middle, right}` of movable peripheral `p_m` (`fig:peripheralmovable`,
`main.tex:611`). -/
inductive Ex2Pos where
  /-- Left position. -/
  | left
  /-- Middle position. -/
  | middle
  /-- Right position. -/
  | right
  deriving DecidableEq, Repr

/-- Unmovable actions `{a, b}` on `p_u` (`fig:peripheralunmovable`, `main.tex:610`). -/
inductive Ex2UnmovAction where
  /-- Action `a` on `p_u`. -/
  | a
  /-- Action `b` on `p_u`. -/
  | b
  deriving DecidableEq, Repr

/-- Movement actions on `p_m` (`fig:peripheralmovable`, `main.tex:637-640`):
moves between `left` and `middle` and between `middle` and `right` (no direct `left ↔ right`). -/
inductive Ex2MovAction where
  /-- Move from `left` to `middle`. -/
  | l_to_m
  /-- Move from `middle` to `left`. -/
  | m_to_l
  /-- Move from `middle` to `right`. -/
  | m_to_r
  /-- Move from `right` to `middle`. -/
  | r_to_m
  deriving DecidableEq, Repr

/-- Hardware layer for Example 2 combining both unmovable (`p_u` on `R1`) and movable
(`p_m` on `R2`) peripherals. -/
abbrev ex2Hardware : LSATHardware.{0} where
  Resource := Ex1Resource
  UnmovablePeriph := Ex2UnmovPeriph
  MovablePeriph := Ex2MovPeriph
  Pos := Ex2Pos
  positions _ := Set.univ
  resourceOf
    | .inl .pu => .R1
    | .inr .pm => .R2
  UnmovableAction := Ex2UnmovAction
  MovableAction := Ex2MovAction
  unmovActionPeriph _ := .pu
  movActionPeriph _ := .pm
  srcPos
    | .l_to_m => .left
    | .m_to_l => .middle
    | .m_to_r => .middle
    | .r_to_m => .right
  tgtPos
    | .l_to_m => .middle
    | .m_to_l => .left
    | .m_to_r => .right
    | .r_to_m => .middle
  srcPos_mem _ := trivial
  tgtPos_mem _ := trivial

/-- Three activities `{ActA, ActB, ActC}` matching Figure 4 (`main.tex:458`):
`R(ActA) = {R1}`, `R(ActB) = {R1, R2}`, `R(ActC) = {R2}`. -/
inductive Ex2ActId where
  /-- Activity `Act_A` using `R1` (executes `a`, `b` on `p_u`). -/
  | ActA
  /-- Activity `Act_B` using `R1` and `R2` (`a` on `p_u`; `l_to_m`, `m_to_r` on `p_m`). -/
  | ActB
  /-- Activity `Act_C` using `R2` (`r_to_m`, `m_to_l` on `p_m`). -/
  | ActC
  deriving DecidableEq, Repr

/-- Node types for `ActA` (`Fin 4`), `ActB` (`Fin 7`), and `ActC` (`Fin 4`). -/
abbrev Ex2Node : Ex2ActId → Type 0
  | .ActA => Fin 4
  | .ActB => Fin 7
  | .ActC => Fin 4

/-- Well-formed activity `Act_A` using resource `R1` and actions `a, b` on `p_u` (Figure 4). -/
def ex2ActA : Activity ex2Hardware (Fin 4) where
  edge i j := i.val + 1 = j.val
  acyclic := ⟨fun x h ↦ by
    have hlt : ∀ {u v : Fin 4}, Relation.TransGen (fun i j : Fin 4 ↦ i.val + 1 = j.val) u v →
        u.val < v.val := by
      intro u v hp
      induction hp with
      | single he => omega
      | tail _ he ih => omega
    exact Nat.lt_irrefl x.val (hlt h)⟩
  label
    | ⟨0, _⟩ => .resource .R1 .cl
    | ⟨1, _⟩ => .action (.inl .a) (.inl .pu)
    | ⟨2, _⟩ => .action (.inl .b) (.inl .pu)
    | ⟨3, _⟩ => .resource .R1 .rl
  action_on_periph n a p h := by
    fin_cases n <;> cases h <;> rw [LSATHardware.actionPeriph_inl]
  periph_sequential n₁ n₂ a₁ a₂ p h₁ h₂ hne := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂
    · exact (hne rfl).elim
    · exact Or.inl (.single rfl)
    · exact Or.inr (.single rfl)
    · exact (hne rfl).elim
  action_between_claim_release n a p h := by
    fin_cases n <;> cases h
    · exact ⟨⟨⟨0, by omega⟩, rfl, .single rfl⟩,
        ⟨⟨3, by omega⟩, rfl, .tail (.single (b := (⟨2, by omega⟩ : Fin 4)) rfl) rfl⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, rfl, .tail (.single (b := (⟨1, by omega⟩ : Fin 4)) rfl) rfl⟩,
        ⟨⟨3, by omega⟩, rfl, .single rfl⟩⟩
  claim_unique n₁ n₂ r h₁ h₂ := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂; rfl
  release_unique n₁ n₂ r h₁ h₂ := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂; rfl
  claim_succeeded_by_release c r hc := by
    fin_cases c <;> cases hc
    exact ⟨⟨3, by omega⟩, rfl,
      .tail (.tail (.single (b := (⟨1, by omega⟩ : Fin 4)) rfl)
        (c := (⟨2, by omega⟩ : Fin 4)) rfl) rfl⟩
  release_preceded_by_claim l r hl := by
    fin_cases l <;> cases hl
    exact ⟨⟨0, by omega⟩, rfl,
      .tail (.tail (.single (b := (⟨1, by omega⟩ : Fin 4)) rfl)
        (c := (⟨2, by omega⟩ : Fin 4)) rfl) rfl⟩

/-- Well-formed activity `Act_B` using `R1` (`a` on `p_u`) and `R2` (`l_to_m, m_to_r` on `p_m`)
(Figures 4 and 6). -/
def ex2ActB : Activity ex2Hardware (Fin 7) where
  edge i j := (i.val + 1 = j.val ∧ j.val ≠ 3)
  acyclic := ⟨fun x h ↦ by
    have hlt : ∀ {u v : Fin 7},
        Relation.TransGen (fun i j : Fin 7 ↦ i.val + 1 = j.val ∧ j.val ≠ 3) u v →
        u.val < v.val := by
      intro u v hp
      induction hp with
      | single he => omega
      | tail _ he ih => omega
    exact Nat.lt_irrefl x.val (hlt h)⟩
  label
    | ⟨0, _⟩ => .resource .R1 .cl
    | ⟨1, _⟩ => .action (.inl .a) (.inl .pu)
    | ⟨2, _⟩ => .resource .R1 .rl
    | ⟨3, _⟩ => .resource .R2 .cl
    | ⟨4, _⟩ => .action (.inr .l_to_m) (.inr .pm)
    | ⟨5, _⟩ => .action (.inr .m_to_r) (.inr .pm)
    | ⟨6, _⟩ => .resource .R2 .rl
  action_on_periph n a p h := by
    fin_cases n <;> cases h
    · rw [LSATHardware.actionPeriph_inl]
    · rw [LSATHardware.actionPeriph_inr]
    · rw [LSATHardware.actionPeriph_inr]
  periph_sequential n₁ n₂ a₁ a₂ p h₁ h₂ hne := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · exact Or.inl (.single ⟨rfl, by decide⟩)
    · exact Or.inr (.single ⟨rfl, by decide⟩)
    · exact (hne rfl).elim
  action_between_claim_release n a p h := by
    fin_cases n <;> cases h
    · exact ⟨⟨⟨0, by omega⟩, rfl, .single ⟨rfl, by decide⟩⟩,
        ⟨⟨2, by omega⟩, rfl, .single ⟨rfl, by decide⟩⟩⟩
    · exact ⟨⟨⟨3, by omega⟩, rfl, .single ⟨rfl, by decide⟩⟩,
        ⟨⟨6, by omega⟩, rfl, .tail (.single (b := (⟨5, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩)
          ⟨rfl, by decide⟩⟩⟩
    · exact ⟨⟨⟨3, by omega⟩, rfl, .tail (.single (b := (⟨4, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩)
          ⟨rfl, by decide⟩⟩,
        ⟨⟨6, by omega⟩, rfl, .single ⟨rfl, by decide⟩⟩⟩
  claim_unique n₁ n₂ r h₁ h₂ := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂ <;> rfl
  release_unique n₁ n₂ r h₁ h₂ := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂ <;> rfl
  claim_succeeded_by_release c r hc := by
    fin_cases c <;> cases hc
    · exact ⟨⟨2, by omega⟩, rfl, .tail (.single (b := (⟨1, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩)
        ⟨rfl, by decide⟩⟩
    · exact ⟨⟨6, by omega⟩, rfl,
        .tail (.tail (.single (b := (⟨4, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩)
          (c := (⟨5, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩) ⟨rfl, by decide⟩⟩
  release_preceded_by_claim l r hl := by
    fin_cases l <;> cases hl
    · exact ⟨⟨0, by omega⟩, rfl, .tail (.single (b := (⟨1, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩)
        ⟨rfl, by decide⟩⟩
    · exact ⟨⟨3, by omega⟩, rfl,
        .tail (.tail (.single (b := (⟨4, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩)
          (c := (⟨5, by omega⟩ : Fin 7)) ⟨rfl, by decide⟩) ⟨rfl, by decide⟩⟩

/-- Well-formed activity `Act_C` using resource `R2` (`r_to_m, m_to_l` on `p_m`) (Figures 4, 6). -/
def ex2ActC : Activity ex2Hardware (Fin 4) where
  edge i j := i.val + 1 = j.val
  acyclic := ⟨fun x h ↦ by
    have hlt : ∀ {u v : Fin 4}, Relation.TransGen (fun i j : Fin 4 ↦ i.val + 1 = j.val) u v →
        u.val < v.val := by
      intro u v hp
      induction hp with
      | single he => omega
      | tail _ he ih => omega
    exact Nat.lt_irrefl x.val (hlt h)⟩
  label
    | ⟨0, _⟩ => .resource .R2 .cl
    | ⟨1, _⟩ => .action (.inr .r_to_m) (.inr .pm)
    | ⟨2, _⟩ => .action (.inr .m_to_l) (.inr .pm)
    | ⟨3, _⟩ => .resource .R2 .rl
  action_on_periph n a p h := by
    fin_cases n <;> cases h <;> rw [LSATHardware.actionPeriph_inr]
  periph_sequential n₁ n₂ a₁ a₂ p h₁ h₂ hne := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂
    · exact (hne rfl).elim
    · exact Or.inl (.single rfl)
    · exact Or.inr (.single rfl)
    · exact (hne rfl).elim
  action_between_claim_release n a p h := by
    fin_cases n <;> cases h
    · exact ⟨⟨⟨0, by omega⟩, rfl, .single rfl⟩,
        ⟨⟨3, by omega⟩, rfl, .tail (.single (b := (⟨2, by omega⟩ : Fin 4)) rfl) rfl⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, rfl, .tail (.single (b := (⟨1, by omega⟩ : Fin 4)) rfl) rfl⟩,
        ⟨⟨3, by omega⟩, rfl, .single rfl⟩⟩
  claim_unique n₁ n₂ r h₁ h₂ := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂; rfl
  release_unique n₁ n₂ r h₁ h₂ := by
    fin_cases n₁ <;> fin_cases n₂ <;> cases h₁ <;> cases h₂; rfl
  claim_succeeded_by_release c r hc := by
    fin_cases c <;> cases hc
    exact ⟨⟨3, by omega⟩, rfl,
      .tail (.tail (.single (b := (⟨1, by omega⟩ : Fin 4)) rfl)
        (c := (⟨2, by omega⟩ : Fin 4)) rfl) rfl⟩
  release_preceded_by_claim l r hl := by
    fin_cases l <;> cases hl
    exact ⟨⟨0, by omega⟩, rfl,
      .tail (.tail (.single (b := (⟨1, by omega⟩ : Fin 4)) rfl)
        (c := (⟨2, by omega⟩ : Fin 4)) rfl) rfl⟩

/-- Complete LSAT specification for Example 2 (`fig:claimingautomata`, `fig:peripheral`, and
Section 3.7 non-vacuity). -/
abbrev ex2Spec : LSATSpec.{0} where
  toLSATHardware := ex2Hardware
  ActivityId := Ex2ActId
  ActNode := Ex2Node
  activity
    | .ActA => ex2ActA
    | .ActB => ex2ActB
    | .ActC => ex2ActC

/-- Dispatching sequence `seq = Act_A ; (Act_B ; Act_C)^∞` of Figure 4 (`main.tex:458`). -/
def ex2Seq : DispatchingSeq ex2Spec.ActivityId :=
  ⟨[.ActA], [.ActB, .ActC]⟩

private theorem ex2_R1_mem_ActA : Ex1Resource.R1 ∈ (ex2Spec.activity .ActA).usedResources :=
  ((ex2Spec.activity .ActA).mem_usedResources_iff_exists_claim .R1).mpr ⟨⟨0, by omega⟩, rfl⟩

private theorem ex2_R2_not_mem_ActA : Ex1Resource.R2 ∉ (ex2Spec.activity .ActA).usedResources := by
  intro h
  obtain ⟨n, hn⟩ := ((ex2Spec.activity .ActA).mem_usedResources_iff_exists_claim .R2).mp h
  fin_cases n <;> simp [ex2Spec, ex2ActA] at hn

private theorem ex2_R1_mem_ActB : Ex1Resource.R1 ∈ (ex2Spec.activity .ActB).usedResources :=
  ((ex2Spec.activity .ActB).mem_usedResources_iff_exists_claim .R1).mpr ⟨⟨0, by omega⟩, rfl⟩

private theorem ex2_R2_mem_ActB : Ex1Resource.R2 ∈ (ex2Spec.activity .ActB).usedResources :=
  ((ex2Spec.activity .ActB).mem_usedResources_iff_exists_claim .R2).mpr ⟨⟨3, by omega⟩, rfl⟩

private theorem ex2_R1_not_mem_ActC : Ex1Resource.R1 ∉ (ex2Spec.activity .ActC).usedResources := by
  intro h
  obtain ⟨n, hn⟩ := ((ex2Spec.activity .ActC).mem_usedResources_iff_exists_claim .R1).mp h
  fin_cases n <;> simp [ex2Spec, ex2ActC] at hn

private theorem ex2_R2_mem_ActC : Ex1Resource.R2 ∈ (ex2Spec.activity .ActC).usedResources :=
  ((ex2Spec.activity .ActC).mem_usedResources_iff_exists_claim .R2).mpr ⟨⟨0, by omega⟩, rfl⟩

/-- Figure 4(a) verification (`main.tex:464-480`): claiming automaton `C_{R1}` on
`Act_A ; (Act_B ; Act_C)^∞` executes `(Act_A^1, cl, R1)`, `(Act_B^1, cl, R1)`,
`(Act_B^2, cl, R1)`. -/
theorem ex2_claiming_R1_trace :
    ([ LSATEvent.resource ⟨Ex2ActId.ActA, 1, by omega⟩ .cl Ex1Resource.R1,
       LSATEvent.resource ⟨Ex2ActId.ActB, 1, by omega⟩ .cl Ex1Resource.R1,
       LSATEvent.resource ⟨Ex2ActId.ActB, 2, by omega⟩ .cl Ex1Resource.R1 ] :
        List (LSATEvent ex2Spec)) ∈
      (claimingAutomaton ex2Spec ex2Seq .R1).language := by
  rw [mem_language_claimingAutomaton_iff]
  refine ⟨[.ActA, .ActB, .ActB], ?_, ?_⟩
  · rw [prefixes_reduceDispatchingSeq]
    refine ⟨[.ActA, .ActB, .ActC, .ActB, .ActC], ?_, ?_⟩
    · rw [DispatchingSeq.mem_prefixes_iff]
      exact Or.inr ⟨2, [], List.nil_prefix, by simp [ex2Seq]⟩
    · rw [reduceSeq_cons_of_mem ex2Spec ex2_R1_mem_ActA,
        reduceSeq_cons_of_mem ex2Spec ex2_R1_mem_ActB,
        reduceSeq_cons_of_not_mem ex2Spec ex2_R1_not_mem_ActC,
        reduceSeq_cons_of_mem ex2Spec ex2_R1_mem_ActB,
        reduceSeq_cons_of_not_mem ex2Spec ex2_R1_not_mem_ActC,
        reduceSeq_nil]
  · have h1 : ([Ex2ActId.ActA, .ActB, .ActB] : List ex2Spec.ActivityId) =
        [.ActA, .ActB] ++ [.ActB] := rfl
    have h2 : ([Ex2ActId.ActA, .ActB] : List ex2Spec.ActivityId) = [.ActA] ++ [.ActB] := rfl
    have h3 : ([Ex2ActId.ActA] : List ex2Spec.ActivityId) = [] ++ [.ActA] := rfl
    rw [h1, instantiateClaims_append_singleton, h2, instantiateClaims_append_singleton,
      h3, instantiateClaims_append_singleton, instantiateClaims_nil]
    simp [countOcc_cons_of_ne]

/-- Figure 4(b) verification (`main.tex:483-499`): claiming automaton `C_{R2}` on
`Act_A ; (Act_B ; Act_C)^∞` executes `(Act_B^1, cl, R2)`, `(Act_C^1, cl, R2)`,
`(Act_B^2, cl, R2)`. -/
theorem ex2_claiming_R2_trace :
    ([ LSATEvent.resource ⟨Ex2ActId.ActB, 1, by omega⟩ .cl Ex1Resource.R2,
       LSATEvent.resource ⟨Ex2ActId.ActC, 1, by omega⟩ .cl Ex1Resource.R2,
       LSATEvent.resource ⟨Ex2ActId.ActB, 2, by omega⟩ .cl Ex1Resource.R2 ] :
        List (LSATEvent ex2Spec)) ∈
      (claimingAutomaton ex2Spec ex2Seq .R2).language := by
  rw [mem_language_claimingAutomaton_iff]
  refine ⟨[.ActB, .ActC, .ActB], ?_, ?_⟩
  · rw [prefixes_reduceDispatchingSeq]
    refine ⟨[.ActA, .ActB, .ActC, .ActB], ?_, ?_⟩
    · rw [DispatchingSeq.mem_prefixes_iff]
      exact Or.inr ⟨1, [.ActB], ⟨[.ActC], rfl⟩, by simp [ex2Seq]⟩
    · rw [reduceSeq_cons_of_not_mem ex2Spec ex2_R2_not_mem_ActA,
        reduceSeq_cons_of_mem ex2Spec ex2_R2_mem_ActB,
        reduceSeq_cons_of_mem ex2Spec ex2_R2_mem_ActC,
        reduceSeq_cons_of_mem ex2Spec ex2_R2_mem_ActB,
        reduceSeq_nil]
  · have h1 : ([Ex2ActId.ActB, .ActC, .ActB] : List ex2Spec.ActivityId) =
        [.ActB, .ActC] ++ [.ActB] := rfl
    have h2 : ([Ex2ActId.ActB, .ActC] : List ex2Spec.ActivityId) = [.ActB] ++ [.ActC] := rfl
    have h3 : ([Ex2ActId.ActB] : List ex2Spec.ActivityId) = [] ++ [.ActB] := rfl
    rw [h1, instantiateClaims_append_singleton, h2, instantiateClaims_append_singleton,
      h3, instantiateClaims_append_singleton, instantiateClaims_nil]
    simp [countOcc_cons_of_ne]

/-- Figure 6(a) verification (`main.tex:612-625`): on the unmovable peripheral automaton `Q_{p_u}`,
both `a` and `b` are executable in any order, e.g., `[a, b, a]` across `Act_A^1` and `Act_B^1`. -/
theorem ex2_unmovable_peripheral_behavior :
    ([ LSATEvent.action ⟨Ex2ActId.ActA, 1, by omega⟩ (.inl Ex2UnmovAction.a)
         (.inl Ex2UnmovPeriph.pu),
       LSATEvent.action ⟨Ex2ActId.ActA, 1, by omega⟩ (.inl Ex2UnmovAction.b)
         (.inl Ex2UnmovPeriph.pu),
       LSATEvent.action ⟨Ex2ActId.ActB, 1, by omega⟩ (.inl Ex2UnmovAction.a)
         (.inl Ex2UnmovPeriph.pu) ] : List (LSATEvent ex2Spec)) ∈
      (unmovablePeripheralAutomaton ex2Spec ex2Seq .pu).language := by
  have hActA_used : Ex2ActId.ActA ∈ usedActivities ex2Seq :=
    (mem_usedActivities_iff _ _).mpr (Or.inl (by simp [ex2Seq]))
  have hpu_used : Sum.inl Ex2UnmovPeriph.pu ∈ usedPeripherals ex2Spec ex2Seq :=
    (mem_usedPeripherals_iff ..).mpr ⟨.ActA, hActA_used, ⟨1, by omega⟩, .inl .a, rfl⟩
  have hActA1 : ⟨Ex2ActId.ActA, 1, by omega⟩ ∈ usedActivityInstances ex2Seq :=
    (mem_usedActivityInstances_iff _ _).mpr (Or.inl (by simp [ex2Seq]))
  have hActB1 : ⟨Ex2ActId.ActB, 1, by omega⟩ ∈ usedActivityInstances ex2Seq :=
    (mem_usedActivityInstances_iff _ _).mpr (Or.inr (by simp [ex2Seq]))
  refine (unmovablePeripheralAutomaton_language_iff ex2Spec ex2Seq .pu hpu_used _).mpr ?_
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rw [mem_unmovablePeripheralAutomaton_alphabet_iff]
  rcases he with rfl | rfl | rfl
  · exact ⟨⟨.ActA, 1, by omega⟩, hActA1, ⟨1, by omega⟩, .a, rfl, rfl⟩
  · exact ⟨⟨.ActA, 1, by omega⟩, hActA1, ⟨2, by omega⟩, .b, rfl, rfl⟩
  · exact ⟨⟨.ActB, 1, by omega⟩, hActB1, ⟨1, by omega⟩, .a, rfl, rfl⟩

/-- Figure 6(b) verification (`main.tex:631-643`): on the movable peripheral automaton `Q_{p_m}`,
the two-step movement `left → middle → right` is executable in `L(Q_{p_m})`, whereas no single
transition connects `left` directly to `right` (`main.tex:605`). -/
theorem ex2_movable_peripheral_behavior :
    ([ LSATEvent.action ⟨Ex2ActId.ActB, 1, by omega⟩ (.inr Ex2MovAction.l_to_m)
         (.inr Ex2MovPeriph.pm),
       LSATEvent.action ⟨Ex2ActId.ActB, 1, by omega⟩ (.inr Ex2MovAction.m_to_r)
         (.inr Ex2MovPeriph.pm) ] : List (LSATEvent ex2Spec)) ∈
      (movablePeripheralAutomaton ex2Spec ex2Seq .pm).language ∧
    ∀ (s t : MovablePeriphState ex2Spec ex2Seq .pm) (e : LSATEvent ex2Spec),
      s.1 = .left → t.1 = .right →
      ¬ (movablePeripheralAutomaton ex2Spec ex2Seq .pm).Tr s e t := by
  have hActB_used : Ex2ActId.ActB ∈ usedActivities ex2Seq :=
    (mem_usedActivities_iff _ _).mpr (Or.inr (by simp [ex2Seq]))
  have hActB1 : ⟨Ex2ActId.ActB, 1, by omega⟩ ∈ usedActivityInstances ex2Seq :=
    (mem_usedActivityInstances_iff _ _).mpr (Or.inr (by simp [ex2Seq]))
  have hleft : Ex2Pos.left ∈ movableStateSet ex2Spec ex2Seq .pm :=
    (mem_movableStateSet_iff ..).mpr ⟨.ActB, hActB_used, ⟨4, by omega⟩, .l_to_m, rfl, Or.inl rfl⟩
  have hmid : Ex2Pos.middle ∈ movableStateSet ex2Spec ex2Seq .pm :=
    (mem_movableStateSet_iff ..).mpr ⟨.ActB, hActB_used, ⟨4, by omega⟩, .l_to_m, rfl, Or.inr rfl⟩
  have hright : Ex2Pos.right ∈ movableStateSet ex2Spec ex2Seq .pm :=
    (mem_movableStateSet_iff ..).mpr ⟨.ActB, hActB_used, ⟨5, by omega⟩, .m_to_r, rfl, Or.inr rfl⟩
  constructor
  · rw [Automaton.mem_language_iff]
    refine ⟨⟨.left, hleft⟩, mem_movablePeripheralAutomaton_start .., ⟨.right, hright⟩, ?_⟩
    refine .stepL (s2 := ⟨.middle, hmid⟩)
      ((movablePeripheralAutomaton_tr_iff ..).mpr
        ⟨⟨.ActB, 1, by omega⟩, hActB1, ⟨4, by omega⟩, .l_to_m, rfl, rfl, rfl, rfl⟩) ?_
    exact .stepL
      ((movablePeripheralAutomaton_tr_iff ..).mpr
        ⟨⟨.ActB, 1, by omega⟩, hActB1, ⟨5, by omega⟩, .m_to_r, rfl, rfl, rfl, rfl⟩) .refl
  · intro s t e hs ht htr
    obtain ⟨_, _, _, a, _, _, hsrc, htgt⟩ := (movablePeripheralAutomaton_tr_iff ..).mp htr
    rw [hs] at hsrc
    rw [ht] at htgt
    cases a <;> simp [ex2Spec, ex2Hardware] at hsrc htgt

/-- Two-state alternating dispatching automaton `D` accepting all prefixes of
`(Act_A ; Act_B)^∞` (`main.tex:657-664, 718`). -/
def ex2DispatchAutomaton : Automaton (Fin 2) ex2Spec.ActivityId where
  alphabet := { .ActA, .ActB }
  start := { ⟨0, by omega⟩ }
  Tr s a t :=
    (s = ⟨0, by omega⟩ ∧ a = .ActA ∧ t = ⟨1, by omega⟩) ∨
    (s = ⟨1, by omega⟩ ∧ a = .ActB ∧ t = ⟨0, by omega⟩)
  tr_mem_alphabet := by
    rintro _ _ _ (⟨_, rfl, _⟩ | ⟨_, rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem ex2DispatchAutomaton_language_eq :
    (ex2DispatchAutomaton.language : Set (List ex2Spec.ActivityId)) =
      (DispatchingSeq.mk [Ex2ActId.ActA, .ActB] [.ActA, .ActB]).prefixes := by
  have hmtr_from_zero : ∀ w,
      (∃ t, ex2DispatchAutomaton.MTr ⟨0, by omega⟩ w t) ↔
      w ∈ (DispatchingSeq.mk [Ex2ActId.ActA, .ActB] [.ActA, .ActB]).prefixes := by
    -- Prove by strong induction on `w.length`
    intro w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind k ih =>
      cases w with
      | nil =>
        exact ⟨fun _ ↦ DispatchingSeq.nil_mem_prefixes _, fun _ ↦ ⟨⟨0, by omega⟩, .refl⟩⟩
      | cons a₁ rest =>
        cases rest with
        | nil =>
          constructor
          · rintro ⟨t, hm⟩
            obtain ⟨s₁, htr, _⟩ := LTS.MTr.cons_iff.mp hm
            rcases htr with ⟨_, rfl, _⟩ | ⟨hbad, _, _⟩
            · exact (DispatchingSeq.mem_prefixes_iff _ _).mpr (Or.inl ⟨[.ActB], rfl⟩)
            · cases hbad
          · intro hp
            rw [DispatchingSeq.mem_prefixes_iff] at hp
            have ha₁ : a₁ = .ActA := by
              rcases hp with ⟨t, ht⟩ | ⟨n, ωp, _, h⟩
              · cases ht; rfl
              · cases h
            subst ha₁
            exact ⟨⟨1, by omega⟩, .stepL (Or.inl ⟨rfl, rfl, rfl⟩) .refl⟩
        | cons a₂ w' =>
          constructor
          · rintro ⟨t, hm⟩
            obtain ⟨s₁, htr₁, hm₁⟩ := LTS.MTr.cons_iff.mp hm
            rcases htr₁ with ⟨_, rfl, rfl⟩ | ⟨hbad, _, _⟩
            · obtain ⟨s₂, htr₂, hm₂⟩ := LTS.MTr.cons_iff.mp hm₁
              rcases htr₂ with ⟨hbad, _, _⟩ | ⟨_, rfl, rfl⟩
              · cases hbad
              · have hlen' : w'.length < k := by simp at hn; omega
                have hw' := (ih w'.length hlen' w' rfl).mp ⟨t, hm₂⟩
                rw [DispatchingSeq.mem_prefixes_iff] at hw' ⊢
                rcases hw' with htr | ⟨n, ωp, hωp, rfl⟩
                · exact Or.inr ⟨0, w', htr, by simp [seqPow_zero]⟩
                · refine Or.inr ⟨n + 1, ωp, hωp, ?_⟩
                  rw [seqPow_succ_left]
                  simp
            · cases hbad
          · intro hp
            rw [DispatchingSeq.mem_prefixes_iff] at hp
            have hdecomp : a₁ = .ActA ∧ a₂ = .ActB ∧
                w' ∈ (DispatchingSeq.mk [Ex2ActId.ActA, .ActB] [.ActA, .ActB]).prefixes := by
              rcases hp with ⟨t, ht⟩ | ⟨n, ωp, hωp, h⟩
              · have hlen_le : (a₁ :: a₂ :: w').length ≤ ([Ex2ActId.ActA, .ActB]).length :=
                  List.IsPrefix.length_le ⟨t, ht⟩
                have hw'_nil : w' = [] := by
                  simp only [List.length_cons, List.length_nil] at hlen_le
                  exact List.eq_nil_of_length_eq_zero (by omega)
                subst hw'_nil
                cases ht
                exact ⟨rfl, rfl, DispatchingSeq.nil_mem_prefixes _⟩
              · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
                obtain ⟨rfl, rfl, rfl⟩ := h
                refine ⟨rfl, rfl, ?_⟩
                cases n with
                | zero =>
                  exact (DispatchingSeq.mem_prefixes_iff _ _).mpr (Or.inl (by simpa using hωp))
                | succ m =>
                  rw [seqPow_succ_left]
                  exact (DispatchingSeq.mem_prefixes_iff _ _).mpr
                    (Or.inr ⟨m, ωp, hωp, by simp⟩)
            obtain ⟨rfl, rfl, hw'⟩ := hdecomp
            have hlen' : w'.length < k := by simp at hn; omega
            obtain ⟨t, hm'⟩ := (ih w'.length hlen' w' rfl).mpr hw'
            exact ⟨t, .stepL (Or.inl ⟨rfl, rfl, rfl⟩) (.stepL (Or.inr ⟨rfl, rfl, rfl⟩) hm')⟩
  ext w
  rw [Automaton.mem_language_iff]
  constructor
  · rintro ⟨s₀, hs₀, t, hm⟩
    have h0 : s₀ = ⟨0, by omega⟩ := hs₀
    subst h0
    exact (hmtr_from_zero w).mp ⟨t, hm⟩
  · intro hw
    obtain ⟨t, hm⟩ := (hmtr_from_zero w).mpr hw
    exact ⟨⟨0, by omega⟩, rfl, t, hm⟩

/-- **Joint Non-Vacuity Witness** for `language_combinedSystemAutomaton_eq_of_isCompleteFor`
(Section 3.7, `main.tex:716-718`): on the concrete specification `ex2Spec` (with both unmovable
and movable peripherals) and dispatching automaton `ex2DispatchAutomaton`, the three distinct
dispatching-sequence sets
- `Seq₁ = { Act_A ; Act_B ; (Act_A ; Act_B)^∞ }`,
- `Seq₂ = { Act_A ; (Act_B ; Act_A)^∞ }`, and
- `Seq₃ = { ω ; ε^∞ | ω ∈ L(D) }` (an infinite set of purely finite dispatching sequences)
are all complete for `D`, yield identical combined languages `L(M^{Seq₁}) = L(M^{Seq₂}) =
L(M^{Seq₃})`, and contain a concrete non-empty trace `w` (`Act_A^1` claiming `R1` and executing
action `a` on `p_u`). -/
theorem ex2_complete_sets_nonvacuity :
    let Seq₁ : Set (DispatchingSeq ex2Spec.ActivityId) := { ⟨[.ActA, .ActB], [.ActA, .ActB]⟩ }
    let Seq₂ : Set (DispatchingSeq ex2Spec.ActivityId) := { ⟨[.ActA], [.ActB, .ActA]⟩ }
    let Seq₃ : Set (DispatchingSeq ex2Spec.ActivityId) :=
      { seq | ∃ w ∈ ex2DispatchAutomaton.language, seq = ⟨w, []⟩ }
    Seq₁ ≠ Seq₂ ∧ Seq₁ ≠ Seq₃ ∧
    IsCompleteFor Seq₁ ex2DispatchAutomaton ∧
    IsCompleteFor Seq₂ ex2DispatchAutomaton ∧
    IsCompleteFor Seq₃ ex2DispatchAutomaton ∧
    (combinedSystemAutomaton ex2Spec Seq₁).language =
      (combinedSystemAutomaton ex2Spec Seq₂).language ∧
    (combinedSystemAutomaton ex2Spec Seq₁).language =
      (combinedSystemAutomaton ex2Spec Seq₃).language ∧
    ∃ w : List (LSATEvent ex2Spec), w ≠ [] ∧
      w ∈ (combinedSystemAutomaton ex2Spec Seq₁).language := by
  intro Seq₁ Seq₂ Seq₃
  have hne12 : Seq₁ ≠ Seq₂ := by
    intro h
    have hmem : DispatchingSeq.mk [Ex2ActId.ActA, .ActB] [.ActA, .ActB] ∈ Seq₂ :=
      h ▸ Set.mem_singleton _
    simp only [Seq₂, Set.mem_singleton_iff, DispatchingSeq.ext_iff] at hmem
    cases hmem.1
  have hne13 : Seq₁ ≠ Seq₃ := by
    intro h
    have hmem : DispatchingSeq.mk [Ex2ActId.ActA, .ActB] [.ActA, .ActB] ∈ Seq₃ :=
      h ▸ Set.mem_singleton _
    obtain ⟨_, _, heq⟩ := hmem
    have hper := congrArg DispatchingSeq.periodic heq
    cases hper
  have hc₁ : IsCompleteFor Seq₁ ex2DispatchAutomaton := by
    rw [isCompleteFor_iff_biUnion_eq, ex2DispatchAutomaton_language_eq]
    simp [Seq₁]
  have hc₂ : IsCompleteFor Seq₂ ex2DispatchAutomaton := by
    rw [isCompleteFor_iff_biUnion_eq, ex2DispatchAutomaton_language_eq,
      DispatchingSeq.prefixes_unroll_example]
    simp [Seq₂]
  have hc₃ : IsCompleteFor Seq₃ ex2DispatchAutomaton := by
    rw [isCompleteFor_iff_biUnion_eq]
    ext w
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨seq, ⟨v, hv, rfl⟩, hp⟩
      rw [DispatchingSeq.prefixes_of_periodic_nil, mem_finitePrefixes_iff] at hp
      exact ex2DispatchAutomaton.language_prefix_closed hp hv
    · intro hw
      exact ⟨⟨w, []⟩, ⟨w, hw, rfl⟩, DispatchingSeq.transient_mem_prefixes _⟩
  have heq12 := language_combinedSystemAutomaton_eq_of_isCompleteFor ex2Spec
    ex2DispatchAutomaton hc₁ hc₂
  have heq13 := language_combinedSystemAutomaton_eq_of_isCompleteFor ex2Spec
    ex2DispatchAutomaton hc₁ hc₃
  -- Non-empty witness trace: `ActA^1` claims `R1` and executes action `a` on `p_u`
  let seq₀ : DispatchingSeq ex2Spec.ActivityId := ⟨[.ActA, .ActB], [.ActA, .ActB]⟩
  let w₀ : List (LSATEvent ex2Spec) :=
    [ .resource ⟨.ActA, 1, by omega⟩ .cl .R1,
      .action ⟨.ActA, 1, by omega⟩ (.inl .a) (.inl .pu) ]
  have hw₀ : w₀ ∈ (combinedSystemAutomaton ex2Spec Seq₁).language := by
    rw [mem_language_combinedSystemAutomaton_iff]
    refine ⟨seq₀, Set.mem_singleton _, ?_⟩
    rw [mem_language_systemAutomaton_iff]
    have hActA1 : ⟨Ex2ActId.ActA, 1, by omega⟩ ∈ usedActivityInstances seq₀ :=
      (mem_usedActivityInstances_iff _ _).mpr (Or.inr (by simp [seq₀]))
    have hcl_A : (LSATEvent.resource ⟨.ActA, 1, by omega⟩ .cl .R1 : LSATEvent ex2Spec) ∈
        (availabilityAutomaton ex2Spec seq₀ .R1).alphabet :=
      (mem_availabilityAutomaton_alphabet_iff ..).mpr
        ⟨⟨.ActA, 1, by omega⟩, hActA1, ex2_R1_mem_ActA, Or.inl rfl⟩
    have ha_not_A : ∀ r,
        (LSATEvent.action ⟨.ActA, 1, by omega⟩ (.inl .a) (.inl .pu) : LSATEvent ex2Spec) ∉
        (availabilityAutomaton ex2Spec seq₀ r).alphabet := by
      intro r h
      rcases (mem_availabilityAutomaton_alphabet_iff ..).mp h with ⟨_, _, _, h1 | h2⟩
      · cases h1
      · cases h2
    have hcl_C : (LSATEvent.resource ⟨.ActA, 1, by omega⟩ .cl .R1 : LSATEvent ex2Spec) ∈
        (claimingAutomaton ex2Spec seq₀ .R1).alphabet :=
      (mem_claimingAutomaton_alphabet_iff ..).mpr
        ⟨⟨.ActA, 1, by omega⟩, hActA1, ex2_R1_mem_ActA, rfl⟩
    have ha_not_C : ∀ r,
        (LSATEvent.action ⟨.ActA, 1, by omega⟩ (.inl .a) (.inl .pu) : LSATEvent ex2Spec) ∉
        (claimingAutomaton ex2Spec seq₀ r).alphabet := by
      intro r h
      obtain ⟨_, _, _, hbad⟩ := (mem_claimingAutomaton_alphabet_iff ..).mp h
      cases hbad
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [w₀, List.mem_cons, List.not_mem_nil, or_false] at he
      rw [mem_systemAutomaton_alphabet_iff]
      rcases he with rfl | rfl
      · exact Or.inl ⟨⟨.ActA, 1, by omega⟩, hActA1, .R1, ex2_R1_mem_ActA, Or.inl rfl⟩
      · exact Or.inr ⟨⟨.ActA, 1, by omega⟩, hActA1, ⟨1, by omega⟩, .inl .a, .inl .pu, rfl, rfl⟩
    · intro r _
      cases r with
      | R1 =>
        simp only [w₀, projectWord_cons_of_mem hcl_A, projectWord_cons_of_not_mem (ha_not_A .R1),
          projectWord_nil]
        exact (Automaton.mem_language_iff _ _).mpr
          ⟨.released, (mem_availabilityAutomaton_start_iff ..).mpr rfl, .claimed,
            .stepL ((availabilityAutomaton_tr_iff ..).mpr
              ⟨⟨.ActA, 1, by omega⟩, hActA1, ex2_R1_mem_ActA, Or.inl ⟨rfl, rfl, rfl⟩⟩) .refl⟩
      | R2 =>
        have hcl_not_R2 : (LSATEvent.resource ⟨.ActA, 1, by omega⟩ .cl .R1 : LSATEvent ex2Spec) ∉
            (availabilityAutomaton ex2Spec seq₀ .R2).alphabet := by
          intro h
          rcases (mem_availabilityAutomaton_alphabet_iff ..).mp h with ⟨_, _, _, h1 | h2⟩
          · cases h1
          · cases h2
        simp only [w₀, projectWord_cons_of_not_mem hcl_not_R2,
          projectWord_cons_of_not_mem (ha_not_A .R2), projectWord_nil]
        exact (Automaton.nil_mem_language_iff _).mpr (availabilityAutomaton_start_nonempty ..)
    · intro r _
      cases r with
      | R1 =>
        simp only [w₀, projectWord_cons_of_mem hcl_C, projectWord_cons_of_not_mem (ha_not_C .R1),
          projectWord_nil]
        rw [mem_language_claimingAutomaton_iff]
        refine ⟨[.ActA], ?_, ?_⟩
        · rw [prefixes_reduceDispatchingSeq]
          refine ⟨[.ActA], (DispatchingSeq.mem_prefixes_iff _ _).mpr (Or.inl ⟨[.ActB], rfl⟩), ?_⟩
          rw [reduceSeq_cons_of_mem ex2Spec ex2_R1_mem_ActA, reduceSeq_nil]
        · have hnil : ([Ex2ActId.ActA] : List Ex2ActId) = [] ++ [.ActA] := rfl
          rw [hnil, instantiateClaims_append_singleton, instantiateClaims_nil]
          simp
      | R2 =>
        have hcl_not_R2 : (LSATEvent.resource ⟨.ActA, 1, by omega⟩ .cl .R1 : LSATEvent ex2Spec) ∉
            (claimingAutomaton ex2Spec seq₀ .R2).alphabet := by
          intro h
          obtain ⟨_, _, _, hbad⟩ := (mem_claimingAutomaton_alphabet_iff ..).mp h
          cases hbad
        simp only [w₀, projectWord_cons_of_not_mem hcl_not_R2,
          projectWord_cons_of_not_mem (ha_not_C .R2), projectWord_nil]
        exact (Automaton.nil_mem_language_iff _).mpr (claimingAutomaton_start_nonempty ..)
    · intro inst _
      by_cases heq : inst = ⟨.ActA, 1, by omega⟩
      · subst heq
        have hcl_B : (LSATEvent.resource ⟨.ActA, 1, by omega⟩ .cl .R1 : LSATEvent ex2Spec) ∈
            (activityAutomaton ex2Spec ⟨.ActA, 1, by omega⟩).alphabet :=
          (mem_activityAutomaton_alphabet_iff ..).mpr
            ⟨⟨0, by omega⟩, by
              rw [show (ex2Spec.activity .ActA).label ⟨0, by omega⟩ = .resource .R1 .cl from rfl,
                nodeEvent_resource]⟩
        have ha_B :
            (LSATEvent.action ⟨.ActA, 1, by omega⟩ (.inl .a) (.inl .pu) : LSATEvent ex2Spec) ∈
            (activityAutomaton ex2Spec ⟨.ActA, 1, by omega⟩).alphabet :=
          (mem_activityAutomaton_alphabet_iff ..).mpr
            ⟨⟨1, by omega⟩, by
              rw [show (ex2Spec.activity .ActA).label ⟨1, by omega⟩ =
                .action (.inl .a) (.inl .pu) from rfl, nodeEvent_action]⟩
        simp only [w₀, projectWord_cons_of_mem hcl_B, projectWord_cons_of_mem ha_B, projectWord_nil]
        have hp1 : ex2ActA.IsPostset (Set.univ \ {⟨0, by omega⟩}) := by
          rw [ex2ActA.isPostset_diff_singleton_iff ex2ActA.isPostset_univ (Set.mem_univ _)]
          intro m _ h
          change m.val + 1 = 0 at h
          omega
        have hp2 : ex2ActA.IsPostset ((Set.univ \ {⟨0, by omega⟩}) \ {⟨1, by omega⟩}) := by
          rw [ex2ActA.isPostset_diff_singleton_iff hp1 (by simp)]
          intro m hm h
          change m.val + 1 = 1 at h
          have hm0 : m = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
          exact hm.2 hm0
        refine (Automaton.mem_language_iff _ _).mpr
          ⟨⟨Set.univ, ex2ActA.isPostset_univ⟩, (mem_activityAutomaton_start_iff ..).mpr rfl,
            ⟨(Set.univ \ {⟨0, by omega⟩}) \ {⟨1, by omega⟩}, hp2⟩, ?_⟩
        refine .stepL (s2 := ⟨Set.univ \ {⟨0, by omega⟩}, hp1⟩)
          ((activityAutomaton_tr_iff ..).mpr ⟨⟨0, by omega⟩, trivial, by
            rw [show (ex2Spec.activity .ActA).label ⟨0, by omega⟩ = .resource .R1 .cl from rfl,
              nodeEvent_resource], rfl⟩) ?_
        exact .stepL
          ((activityAutomaton_tr_iff ..).mpr ⟨⟨1, by omega⟩, by simp, by
            rw [show (ex2Spec.activity .ActA).label ⟨1, by omega⟩ =
              .action (.inl .a) (.inl .pu) from rfl, nodeEvent_action], rfl⟩) .refl
      · have hnone : ∀ e ∈ w₀, e ∉ (activityAutomaton ex2Spec inst).alphabet := by
          intro e he hmem
          obtain ⟨nd, hnd⟩ := (mem_activityAutomaton_alphabet_iff ..).mp hmem
          change e = nodeEvent ex2Spec inst ((ex2Spec.activity inst.act).label nd) at hnd
          simp only [w₀, List.mem_cons, List.not_mem_nil, or_false] at he
          cases hlab : (ex2Spec.activity inst.act).label nd with
          | action a p =>
            rw [hlab, nodeEvent_action] at hnd
            rcases he with rfl | rfl
            · cases hnd
            · cases hnd; exact heq rfl
          | resource r op =>
            rw [hlab, nodeEvent_resource] at hnd
            rcases he with rfl | rfl
            · cases hnd; exact heq rfl
            · cases hnd
        rw [projectWord_eq_nil hnone]
        exact (Automaton.nil_mem_language_iff _).mpr (activityAutomaton_start_nonempty ..)
    · intro p hp
      cases p with
      | inl u =>
        rw [peripheralAutomaton_inl]
        exact (unmovablePeripheralAutomaton_language_iff ex2Spec seq₀ u hp _).mpr
          (fun e he ↦ (mem_projectWord_iff.mp he).2)
      | inr m =>
        have hnone : ∀ e ∈ w₀, e ∉ (peripheralAutomaton ex2Spec seq₀ (.inr m)).alphabet := by
          intro e he hmem
          obtain ⟨_, _, _, _, _, hbad⟩ := (mem_peripheralAutomaton_alphabet_iff ..).mp hmem
          simp only [w₀, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> cases hbad
        rw [projectWord_eq_nil hnone]
        exact (Automaton.nil_mem_language_iff _).mpr
          (peripheralAutomaton_start_nonempty ex2Spec seq₀ (.inr m) hp)
  exact ⟨hne12, hne13, hc₁, hc₂, hc₃, heq12, heq13, w₀, List.cons_ne_nil _ _, hw₀⟩

end Papers.arxiv_2011_03249
