module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Tchoupé Tchendji, Milliam Maxime
   Zekeng Ndadji, "Tree Automata for Extracting Consensus from Partial Replicas of a Structured
   Document", arXiv:2009.00867, https://arxiv.org/abs/2009.00867, DOI:
   https://doi.org/10.4236/jsea.2017.105025. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_00867.KAryConsensus

/-!
# Section 3.3 and Appendix A Worked Example (Formula (8) and Tables 1–3)

Formalizes the running illustration from Section 3.3 and Appendix A of *Tree Automata for
Extracting Consensus from Partial Replicas of a Structured Document* (`arXiv:2009.00867`,
`paper.md:400-659`):

- **Grammar productions** (Formula (8), `paper.md:403-405`): `ExSort`, `exP1`–`exP7`.
- **Replica expansion automata**: Table 1 (`exTable1Auto`, `paper.md:518-533`) and Table 2
  (`exTable2Auto`, `paper.md:551-604`).
- **Consensus automaton** (Table 3, `paper.md:610-659`): `exTable3Auto` via `execAutoConsens`,
  verified transition checks (`exTable3_transitions`), and `exTable3_not_prefix_free` proving that
  Table 3 itself accepts two strictly comparable consensus trees (`exTreeBranch2 < exTreeBranch3`)
  because Table 2's state `q₇²` has five transitions on `P₄` (not top-down deterministic).
-/

public section

namespace Papers.arxiv_2009_00867

/-- Sorts `{A, B, C}` of the Section 3.3 illustration grammar (`paper.md:403-405`, Formula (8)). -/
public inductive ExSort where
  /-- Axiom sort `A`. -/
  | A
  /-- Sort `B`. -/
  | B
  /-- Sort `C`. -/
  | C
  deriving DecidableEq, Repr

/-- Production `P₁ : A → C B` (`paper.md:403`). -/
@[expose] public def exP1 : Production ExSort := ⟨.A, [.C, .B]⟩
/-- Production `P₂ : A → ε` (`paper.md:404`). -/
@[expose] public def exP2 : Production ExSort := ⟨.A, []⟩
/-- Production `P₃ : B → C A` (`paper.md:403`). -/
@[expose] public def exP3 : Production ExSort := ⟨.B, [.C, .A]⟩
/-- Production `P₄ : B → B B` (`paper.md:404`). -/
@[expose] public def exP4 : Production ExSort := ⟨.B, [.B, .B]⟩
/-- Production `P₅ : C → A C` (`paper.md:403`). -/
@[expose] public def exP5 : Production ExSort := ⟨.C, [.A, .C]⟩
/-- Production `P₆ : C → C C` (`paper.md:404`). -/
@[expose] public def exP6 : Production ExSort := ⟨.C, [.C, .C]⟩
/-- Production `P₇ : C → ε` (`paper.md:405`). -/
@[expose] public def exP7 : Production ExSort := ⟨.C, []⟩

/-- States of Table 1 (`𝒜^{(1)}`, `paper.md:518-533`): `q0..q8` plus canonical sleep states
`sA, sB` (with `q4` serving as canonical sleep state for `C`). -/
public inductive T1State where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | sA | sB
  deriving DecidableEq, Repr

/-- States of Table 2 (`𝒜^{(2)}`, `paper.md:551-604`): `q0..q14` plus canonical sleep states
`sA, sC` (with `q8` serving as canonical sleep state for `B`). -/
public inductive T2State where
  | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | sA | sC
  deriving DecidableEq, Repr

/-- Executable automaton `𝒜^{(1)}` from Table 1 (`paper.md:518-533`). -/
@[expose]
public def exTable1Auto : ExecExitAutomaton ExSort T1State where
  init := .q0
  typeState
    | .q0 | .q3 | .q5 | .sA => .A
    | .q2 | .q6 | .q7 | .sB => .B
    | .q1 | .q4 | .q8 => .C
  exit
    | .q4 | .sA | .sB => true
    | _ => false
  sleepState
    | .A => .sA
    | .B => .sB
    | .C => .q4
  next
    | .q0 => [(.prod exP1, [.q1, .q2])]
    | .q1 => [(.prod exP5, [.q3, .q4]), (.prod exP6, [.q4, .q1]), (.prod exP6, [.q1, .q4])]
    | .q2 => [(.prod exP3, [.q4, .q5])]
    | .q3 => [(.prod exP1, [.q4, .q6])]
    | .q4 => [(.bud .C, [])]
    | .q5 => [(.prod exP2, [])]
    | .q6 => [(.prod exP4, [.q7, .q2])]
    | .q7 => [(.prod exP3, [.q8, .q5])]
    | .q8 => [(.prod exP5, [.q5, .q4]), (.prod exP6, [.q8, .q4]), (.prod exP6, [.q4, .q8])]
    | .sA => [(.bud .A, [])]
    | .sB => [(.bud .B, [])]

/-- Executable automaton `𝒜^{(2)}` from Table 2 (`paper.md:551-604`). -/
@[expose]
public def exTable2Auto : ExecExitAutomaton ExSort T2State where
  init := .q0
  typeState
    | .q0 | .q3 | .q6 | .sA => .A
    | .q2 | .q7 | .q8 | .q9 | .q10 | .q11 | .q12 | .q13 | .q14 => .B
    | .q1 | .q4 | .q5 | .sC => .C
  exit
    | .q8 | .sA | .sC => true
    | _ => false
  sleepState
    | .A => .sA
    | .B => .q8
    | .C => .sC
  next
    | .q0 => [(.prod exP1, [.q1, .q2])]
    | .q1 => [(.prod exP5, [.q3, .q4])]
    | .q2 => [(.prod exP3, [.q5, .q6])]
    | .q3 => [(.prod exP1, [.q4, .q7])]
    | .q4 => [(.prod exP7, [])]
    | .q5 => [(.prod exP6, [.q4, .q4])]
    | .q6 => [(.prod exP2, [])]
    | .q7 =>
        [(.prod exP4, [.q8, .q7]), (.prod exP4, [.q9, .q10]), (.prod exP4, [.q11, .q11]),
          (.prod exP4, [.q12, .q13]), (.prod exP4, [.q7, .q8])]
    | .q8 => [(.bud .B, [])]
    | .q9 => [(.prod exP4, [.q8, .q9]), (.prod exP4, [.q9, .q8])]
    | .q10 =>
        [(.prod exP4, [.q8, .q10]), (.prod exP4, [.q13, .q11]), (.prod exP4, [.q14, .q13]),
          (.prod exP4, [.q10, .q8])]
    | .q11 => [(.prod exP3, [.q4, .q6])]
    | .q12 =>
        [(.prod exP4, [.q8, .q12]), (.prod exP4, [.q9, .q14]), (.prod exP4, [.q11, .q9]),
          (.prod exP4, [.q12, .q8])]
    | .q13 => [(.prod exP4, [.q8, .q13]), (.prod exP4, [.q13, .q8])]
    | .q14 => [(.prod exP4, [.q8, .q14]), (.prod exP4, [.q13, .q9]), (.prod exP4, [.q14, .q8])]
    | .sA => [(.bud .A, [])]
    | .sC => [(.bud .C, [])]

/-- Executable consensus automaton `𝒜_{(sc)} = autoconsens 𝒜^{(1)} 𝒜^{(2)}` (Table 3,
`paper.md:610-659`). -/
@[expose]
public def exTable3Auto : ExecExitAutomaton ExSort (T1State × T2State) :=
  execAutoConsens exTable1Auto exTable2Auto

private theorem ex_not_conflict {q₁ : T1State} {q₂ : T2State} (e : ExtProd ExSort)
    (qs₁ : List T1State) (qs₂ : List T2State)
    (h1 : (e, qs₁) ∈ exTable1Auto.next q₁) (h2 : (e, qs₂) ∈ exTable2Auto.next q₂)
    (hlen : qs₁.length = qs₂.length) :
    ¬ StateConflict exTable1Auto.toExitAutomaton exTable2Auto.toExitAutomaton q₁ q₂ := by
  rw [stateConflict_iff]
  exact fun hc ↦ hc ⟨e, qs₁, qs₂,
    (ExecExitAutomaton.toExitAutomaton_trans_iff _ _ _ _).mpr h1,
    (ExecExitAutomaton.toExitAutomaton_trans_iff _ _ _ _).mpr h2, hlen⟩

/-- Verification of key transitions in Table 3 (`paper.md:610-659`):
synchronization at `q₀..q₆`, sleep-expansion at `q₄, q₅`, and conflict buds at
`q₁₀ = (q₂¹, q₇²)`, `q₁₁ = (q₇¹, q₉²)`, `q₁₂ = (q₂¹, q₁₀²)`, and `q₂₁ = (q₈¹, q₄²)`. -/
public theorem exTable3_transitions :
    exTable3Auto.next (.q0, .q0) = [(.prod exP1, [(.q1, .q1), (.q2, .q2)])] ∧
    exTable3Auto.next (.q1, .q1) = [(.prod exP5, [(.q3, .q3), (.q4, .q4)])] ∧
    exTable3Auto.next (.q2, .q2) = [(.prod exP3, [(.q4, .q5), (.q5, .q6)])] ∧
    exTable3Auto.next (.q3, .q3) = [(.prod exP1, [(.q4, .q4), (.q6, .q7)])] ∧
    exTable3Auto.next (.q4, .q4) = [(.prod exP7, [])] ∧
    exTable3Auto.next (.q4, .q5) = [(.prod exP6, [(.q4, .q4), (.q4, .q4)])] ∧
    exTable3Auto.next (.q5, .q6) = [(.prod exP2, [])] ∧
    exTable3Auto.next (.q2, .q7) = [(.bud .B, [])] ∧
    exTable3Auto.next (.q7, .q9) = [(.bud .B, [])] ∧
    exTable3Auto.next (.q2, .q10) = [(.bud .B, [])] ∧
    exTable3Auto.next (.q8, .q4) = [(.bud .C, [])] := by
  have hsync := fun {q₁ q₂} (e : ExtProd ExSort) (qs₁ : List T1State) (qs₂ : List T2State)
      (ht : exTable1Auto.typeState q₁ = exTable2Auto.typeState q₂)
      (he1 : exTable1Auto.exit q₁ = false) (he2 : exTable2Auto.exit q₂ = false)
      (h1 : (e, qs₁) ∈ exTable1Auto.next q₁) (h2 : (e, qs₂) ∈ exTable2Auto.next q₂)
      (hl : qs₁.length = qs₂.length) ↦
    execAutoConsens_next_active_active_sync exTable1Auto exTable2Auto ht he1 he2
      (ex_not_conflict e qs₁ qs₂ h1 h2 hl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exTable3Auto, hsync (.prod exP1) [.q1, .q2] [.q1, .q2] rfl rfl rfl
      (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl]
    simp [exTable1Auto, exTable2Auto, exP1]
  · rw [exTable3Auto, hsync (.prod exP5) [.q3, .q4] [.q3, .q4] rfl rfl rfl
      (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl]
    simp [exTable1Auto, exTable2Auto, exP5, exP6]
  · rw [exTable3Auto, hsync (.prod exP3) [.q4, .q5] [.q5, .q6] rfl rfl rfl
      (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl]
    simp [exTable1Auto, exTable2Auto, exP3]
  · rw [exTable3Auto, hsync (.prod exP1) [.q4, .q6] [.q4, .q7] rfl rfl rfl
      (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl]
    simp [exTable1Auto, exTable2Auto, exP1]
  · rw [exTable3Auto, execAutoConsens_next_exit_active exTable1Auto exTable2Auto rfl rfl rfl]
    simp [exTable1Auto, exTable2Auto]
  · rw [exTable3Auto, execAutoConsens_next_exit_active exTable1Auto exTable2Auto rfl rfl rfl]
    simp [exTable1Auto, exTable2Auto]
  · rw [exTable3Auto, hsync (.prod exP2) [] [] rfl rfl rfl
      (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl]
    simp [exTable1Auto, exTable2Auto, exP2]
  · rw [exTable3Auto, execAutoConsens_next_active_active_conflict exTable1Auto exTable2Auto
      rfl rfl rfl]
    · rfl
    · rw [stateConflict_iff]; rintro ⟨e, qs₁, qs₂, h1, h2, _⟩
      rw [ExecExitAutomaton.toExitAutomaton_trans_iff] at h1 h2
      simp only [exTable1Auto, exTable2Auto, exP3, exP4, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, _⟩; simp at h2
  · rw [exTable3Auto, execAutoConsens_next_active_active_conflict exTable1Auto exTable2Auto
      rfl rfl rfl]
    · rfl
    · rw [stateConflict_iff]; rintro ⟨e, qs₁, qs₂, h1, h2, _⟩
      rw [ExecExitAutomaton.toExitAutomaton_trans_iff] at h1 h2
      simp only [exTable1Auto, exTable2Auto, exP3, exP4, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, _⟩; simp at h2
  · rw [exTable3Auto, execAutoConsens_next_active_active_conflict exTable1Auto exTable2Auto
      rfl rfl rfl]
    · rfl
    · rw [stateConflict_iff]; rintro ⟨e, qs₁, qs₂, h1, h2, _⟩
      rw [ExecExitAutomaton.toExitAutomaton_trans_iff] at h1 h2
      simp only [exTable1Auto, exTable2Auto, exP3, exP4, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, _⟩; simp at h2
  · rw [exTable3Auto, execAutoConsens_next_active_active_conflict exTable1Auto exTable2Auto
      rfl rfl rfl]
    · rfl
    · rw [stateConflict_iff]; rintro ⟨e, qs₁, qs₂, h1, h2, _⟩
      rw [ExecExitAutomaton.toExitAutomaton_trans_iff] at h1 h2
      simp only [exTable1Auto, exTable2Auto, exP5, exP6, exP7, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨rfl, _⟩; simp at h1

/-- Concrete consensus tree from Branch 2 (`q₇ → (P₄, [(q₇¹, q₉²), (q₂¹, q₁₀²)])`) of Table 3,
producing `P₄[B_ω, B_ω]` at the conflict site. -/
@[expose]
public def exTreeBranch2 : LTree (ExtProd ExSort) :=
  .node (.prod exP1)
    [.node (.prod exP5)
        [.node (.prod exP1)
            [.node (.prod exP7) [],
             .node (.prod exP4) [budTree .B, budTree .B]],
         .node (.prod exP7) []],
     .node (.prod exP3)
        [.node (.prod exP6) [.node (.prod exP7) [], .node (.prod exP7) []],
         .node (.prod exP2) []]]

/-- Concrete consensus tree from Branch 3 (`q₇ → (P₄, [(q₇¹, q₁₁²), (q₂¹, q₁₁²)])`) of Table 3,
producing `P₄[P₃[C_ω, P₂], P₃[P₇, P₂]]`, strictly expanding `exTreeBranch2`. -/
@[expose]
public def exTreeBranch3 : LTree (ExtProd ExSort) :=
  .node (.prod exP1)
    [.node (.prod exP5)
        [.node (.prod exP1)
            [.node (.prod exP7) [],
             .node (.prod exP4)
                [.node (.prod exP3) [budTree .C, .node (.prod exP2) []],
                 .node (.prod exP3) [.node (.prod exP7) [], .node (.prod exP2) []]]],
         .node (.prod exP7) []],
     .node (.prod exP3)
        [.node (.prod exP6) [.node (.prod exP7) [], .node (.prod exP7) []],
         .node (.prod exP2) []]]

private theorem exTable3_trans_of_mem {q : T1State × T2State} {e : ExtProd ExSort}
    {qs : List (T1State × T2State)} (h : (e, qs) ∈ exTable3Auto.next q) :
    exTable3Auto.toExitAutomaton.trans q e qs :=
  (ExecExitAutomaton.toExitAutomaton_trans_iff exTable3Auto q e qs).mpr h

/-- **Appendix A Table 3 is itself NOT prefix-free** (`paper.md:372, 396, 574-577, 610-659`):
the paper's own consensus automaton `𝒜_{(sc)} = 𝒜^{(1)} ⊗ 𝒜^{(2)}` accepts both `exTreeBranch2`
and `exTreeBranch3` from `q₀ = (q₀¹, q₀²)` with `StrictTreePrefix exTreeBranch2 exTreeBranch3`,
since `q₇²` in Table 2 has five distinct transitions labelled `P₄` (not top-down det.). -/
public theorem exTable3_not_prefix_free :
    (binaryConsensusAuto exTable1Auto.toExitAutomaton exTable2Auto.toExitAutomaton).Accepts
        (.q0, .q0) exTreeBranch2 ∧
      (binaryConsensusAuto exTable1Auto.toExitAutomaton exTable2Auto.toExitAutomaton).Accepts
        (.q0, .q0) exTreeBranch3 ∧
      StrictTreePrefix exTreeBranch2 exTreeBranch3 := by
  have htr := exTable3_transitions
  have hq0t : exTable3Auto.toExitAutomaton.trans (.q0, .q0) (.prod exP1)
      [(.q1, .q1), (.q2, .q2)] := exTable3_trans_of_mem (by rw [htr.1]; simp)
  have hq1t : exTable3Auto.toExitAutomaton.trans (.q1, .q1) (.prod exP5)
      [(.q3, .q3), (.q4, .q4)] := exTable3_trans_of_mem (by rw [htr.2.1]; simp)
  have hq2t : exTable3Auto.toExitAutomaton.trans (.q2, .q2) (.prod exP3)
      [(.q4, .q5), (.q5, .q6)] := exTable3_trans_of_mem (by rw [htr.2.2.1]; simp)
  have hq3t : exTable3Auto.toExitAutomaton.trans (.q3, .q3) (.prod exP1)
      [(.q4, .q4), (.q6, .q7)] := exTable3_trans_of_mem (by rw [htr.2.2.2.1]; simp)
  have hq4 : exTable3Auto.toExitAutomaton.Accepts (.q4, .q4) (.node (.prod exP7) []) :=
    .node (exTable3_trans_of_mem (by rw [htr.2.2.2.2.1]; simp)) .nil
  have hq6 : exTable3Auto.toExitAutomaton.Accepts (.q5, .q6) (.node (.prod exP2) []) :=
    .node (exTable3_trans_of_mem (by rw [htr.2.2.2.2.2.2.1]; simp)) .nil
  have hq5 : exTable3Auto.toExitAutomaton.Accepts (.q4, .q5)
      (.node (.prod exP6) [.node (.prod exP7) [], .node (.prod exP7) []]) :=
    .node (exTable3_trans_of_mem (by rw [htr.2.2.2.2.2.1]; simp)) (.cons hq4 (.cons hq4 .nil))
  have hq2 : exTable3Auto.toExitAutomaton.Accepts (.q2, .q2)
      (.node (.prod exP3)
        [.node (.prod exP6) [.node (.prod exP7) [], .node (.prod exP7) []],
         .node (.prod exP2) []]) :=
    .node hq2t (.cons hq5 (.cons hq6 .nil))
  have hq7_next :=
    execAutoConsens_next_active_active_sync exTable1Auto exTable2Auto (q₁ := .q6) (q₂ := .q7)
      rfl rfl rfl (ex_not_conflict (.prod exP4) [.q7, .q2] [.q8, .q7]
        (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl)
  have hq7_br2 : exTable3Auto.toExitAutomaton.trans (.q6, .q7) (.prod exP4)
      [(.q7, .q9), (.q2, .q10)] :=
    exTable3_trans_of_mem (by rw [exTable3Auto, hq7_next]; simp [exTable1Auto, exTable2Auto, exP4])
  have hq7_br3 : exTable3Auto.toExitAutomaton.trans (.q6, .q7) (.prod exP4)
      [(.q7, .q11), (.q2, .q11)] :=
    exTable3_trans_of_mem (by rw [exTable3Auto, hq7_next]; simp [exTable1Auto, exTable2Auto, exP4])
  have hbr2_q7 : exTable3Auto.toExitAutomaton.Accepts (.q6, .q7)
      (.node (.prod exP4) [budTree .B, budTree .B]) :=
    .node hq7_br2
      (.cons (.node (exTable3_trans_of_mem (by rw [htr.2.2.2.2.2.2.2.2.1]; simp)) .nil)
        (.cons (.node (exTable3_trans_of_mem (by rw [htr.2.2.2.2.2.2.2.2.2.1]; simp)) .nil) .nil))
  have hbr2 : exTable3Auto.toExitAutomaton.Accepts (.q0, .q0) exTreeBranch2 :=
    .node hq0t (.cons (.node hq1t (.cons (.node hq3t (.cons hq4 (.cons hbr2_q7 .nil)))
      (.cons hq4 .nil))) (.cons hq2 .nil))
  have hbr3_lt : exTable3Auto.toExitAutomaton.trans (.q7, .q11) (.prod exP3)
      [(.q8, .q4), (.q5, .q6)] :=
    exTable3_trans_of_mem (by
      rw [exTable3Auto, execAutoConsens_next_active_active_sync exTable1Auto exTable2Auto
        rfl rfl rfl (ex_not_conflict (.prod exP3) [.q8, .q5] [.q4, .q6]
          (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl)]
      simp [exTable1Auto, exTable2Auto, exP3])
  have hbr3_rt : exTable3Auto.toExitAutomaton.trans (.q2, .q11) (.prod exP3)
      [(.q4, .q4), (.q5, .q6)] :=
    exTable3_trans_of_mem (by
      rw [exTable3Auto, execAutoConsens_next_active_active_sync exTable1Auto exTable2Auto
        rfl rfl rfl (ex_not_conflict (.prod exP3) [.q4, .q5] [.q4, .q6]
          (by simp [exTable1Auto]) (by simp [exTable2Auto]) rfl)]
      simp [exTable1Auto, exTable2Auto, exP3])
  have hbr3_left : exTable3Auto.toExitAutomaton.Accepts (.q7, .q11)
      (.node (.prod exP3) [budTree .C, .node (.prod exP2) []]) :=
    .node hbr3_lt
      (.cons (.node (exTable3_trans_of_mem (by rw [htr.2.2.2.2.2.2.2.2.2.2]; simp)) .nil)
        (.cons hq6 .nil))
  have hbr3_right : exTable3Auto.toExitAutomaton.Accepts (.q2, .q11)
      (.node (.prod exP3) [.node (.prod exP7) [], .node (.prod exP2) []]) :=
    .node hbr3_rt (.cons hq4 (.cons hq6 .nil))
  have hbr3_q7 : exTable3Auto.toExitAutomaton.Accepts (.q6, .q7)
      (.node (.prod exP4)
        [.node (.prod exP3) [budTree .C, .node (.prod exP2) []],
         .node (.prod exP3) [.node (.prod exP7) [], .node (.prod exP2) []]]) :=
    .node hq7_br3 (.cons hbr3_left (.cons hbr3_right .nil))
  have hbr3 : exTable3Auto.toExitAutomaton.Accepts (.q0, .q0) exTreeBranch3 :=
    .node hq0t (.cons (.node hq1t (.cons (.node hq3t (.cons hq4 (.cons hbr3_q7 .nil)))
      (.cons hq4 .nil))) (.cons hq2 .nil))
  have hpref : TreePrefix exTreeBranch2 exTreeBranch3 :=
    .prod (.cons
      (.prod (.cons
        (.prod (.cons (.prod .nil)
          (.cons (.prod (.cons (.bud rfl) (.cons (.bud rfl) .nil))) .nil)))
        (.cons (.prod .nil) .nil)))
      (.cons (.prod (.cons (.prod (.cons (.prod .nil) (.cons (.prod .nil) .nil)))
        (.cons (.prod .nil) .nil))) .nil))
  exact ⟨(toExitAutomaton_execAutoConsens_accepts exTable1Auto exTable2Auto _ _).mp hbr2,
    (toExitAutomaton_execAutoConsens_accepts exTable1Auto exTable2Auto _ _).mp hbr3,
    (strictTreePrefix_iff exTreeBranch2 exTreeBranch3).mpr ⟨hpref, fun h ↦ by
      simp only [exTreeBranch2, exTreeBranch3, LTree.node.injEq, List.cons.injEq] at h
      exact budTree_ne_prod _ _ _ h.2.1.2.1.2.2.1.2.1⟩⟩

end Papers.arxiv_2009_00867
