module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linda Anticoli, Leonardo Taglialegne,
   "Quantum Markov Chain Semantics for Quip-E Programs", arXiv:2006.02847,
   https://arxiv.org/abs/2006.02847. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02847.Semantics

/-!
# Section 3.1 Examples and Non-Degenerate Intended-Domain Witnesses

This module formalizes all five self-contained Quip-E translation examples from Section 3.1 of
Anticoli and Taglialegne, *Quantum Markov Chain Semantics for Quip-E Programs*
(`arXiv:2006.02847`, `main.tex:516-766`), together with concrete non-degenerate intended-domain
witnesses for Definitions 2.1–2.2, Definitions 3.1–3.4, Lemma 3.1, and Theorem 3.1.

## Main definitions

* `Papers.arxiv_2006_02847.hadamardGate`, `hadamardSuperOp`: placed single-qubit Hadamard gate
  and superoperator built on `Cslib.Quantum.Gate.hadamard`.
* `Papers.arxiv_2006_02847.exampleResetBody`: Example 5 (`main.tex:523-550`), single-qubit
  `reset_at q`.
* `Papers.arxiv_2006_02847.exampleHadamardMeasBody`: Example 6 (`main.tex:552-581`), two-qubit
  `hadamard_at q2; m <- measure q1`.
* `Papers.arxiv_2006_02847.exampleTwoMeasBody`: Example 7 (`main.tex:583-625`), two-qubit
  `m1 <- measure q1; m2 <- measure q2`.
* `Papers.arxiv_2006_02847.exampleCondBody`: Example 8 (`\label{ex8}`, `main.tex:627-671`),
  single-qubit `m <- measure q; b <- dynamic_lift m; if b then hadamard_at q else X_at q`.
* `Papers.arxiv_2006_02847.exampleLoopProg`: Example 9 (`main.tex:722-766`), two-qubit
  tail-recursive program with `exitOn b1`.

## Main results

* `Papers.arxiv_2006_02847.exampleReset_transitions` and `exampleReset_state_mem`: exact QMC
  transition graph and 3-state reachability classification for Example 5.
* `Papers.arxiv_2006_02847.exampleHadamardMeas_transitions`: exact QMC transitions for Example 6.
* `Papers.arxiv_2006_02847.exampleTwoMeas_transitions`: exact QMC transitions for Example 7.
* `Papers.arxiv_2006_02847.exampleCond_transitions`: exact branching QMC transitions and state
  labels for Example 8.
* `Papers.arxiv_2006_02847.exampleLoopProg_witness`: joint non-degenerate intended-domain
  witness for Example 9, verifying Theorem 3.1 (`IsQMC`), Definition 3.3 (`IsAcyclic` and
  `¬IsQMC`), the `b1 = 0` loop-back edge `(___, O) --I--> (body, O)`, the `b1 = 1` exit self-loop
  `(___, O'') --I--> (___, O'')`, and non-acyclicity of the resulting cyclic QMC.
-/

public section

namespace Papers.arxiv_2006_02847

/-! ### Placed Hadamard Gate Helper -/

/-- The placed single-qubit Hadamard gate `hadamard_at q_k` on qubit `k` of an `n`-qubit register,
using `Cslib.Quantum.Gate.hadamard`. -/
noncomputable def hadamardGate {n : ℕ} (k : Fin n) : Cslib.Quantum.PlacedGate n where
  arity := 1
  gate := Cslib.Quantum.Gate.hadamard
  wires := ⟨fun _ => k, fun i j _ => Subsingleton.elim i j⟩

/-- The single-qubit Hadamard superoperator $\mathcal{H}_k$ on qubit `k`. -/
@[expose]
noncomputable def hadamardSuperOp {n : ℕ} (k : Fin n) :
    TraceNonincreasingSuperOp (Fin n → Bool) :=
  placedGateSuperOp (hadamardGate k)

/-! ### Example 5 (`main.tex:523-550`): Single-Qubit `reset_at q` -/

/-- Single-qubit `reset_at q` body with $\mathcal{B} = \emptyset$ (`main.tex:523-550`). -/
@[expose]
def exampleResetBody : Body 1 Empty :=
  .reset 0

/-- Initial state `(reset_at q, O)` of Example 5. -/
@[expose]
def exampleResetInit : ReachableState (some exampleResetBody, zeroValuation) :=
  ReachableState.init (some exampleResetBody, zeroValuation)

/-- Intermediate state `(X_at q, O)` of Example 5, reached via $\mathcal{M}_1$. -/
@[expose]
noncomputable def exampleResetX : ReachableState (some exampleResetBody, zeroValuation) :=
  exampleResetInit.step (Step.resetOne 0 zeroValuation)

/-- Terminal state `(___, O)` of Example 5, reached via $\mathcal{M}_0$. -/
@[expose]
noncomputable def exampleResetDone : ReachableState (some exampleResetBody, zeroValuation) :=
  exampleResetInit.step (Step.resetZero 0 zeroValuation)

/-- Exact transitions of the QMC $QC(\texttt{reset\_at q})$ (`main.tex:543-546`). -/
theorem exampleReset_transitions :
    (bodyChain exampleResetBody).IsQMC ∧
    (bodyChain exampleResetBody).transition exampleResetInit exampleResetDone =
      measSuperOp 0 false ∧
    (bodyChain exampleResetBody).transition exampleResetInit exampleResetX =
      measSuperOp 0 true ∧
    (bodyChain exampleResetBody).transition exampleResetX exampleResetDone =
      pauliXSuperOp 0 ∧
    (bodyChain exampleResetBody).transition exampleResetDone exampleResetDone =
      TraceNonincreasingSuperOp.id := by
  refine ⟨bodyChain_isQMC exampleResetBody, ?_, ?_, ?_, ?_⟩
  · exact bodyChain_transition_eq_of_step (Step.resetZero 0 zeroValuation)
  · exact bodyChain_transition_eq_of_step (Step.resetOne 0 zeroValuation)
  · rw [pauliXSuperOp_eq_placedGateSuperOp]
    exact bodyChain_transition_eq_of_step (Step.gate (pauliXGate 0) zeroValuation)
  · exact bodyChain_transition_eq_of_step (Step.empty zeroValuation)

/-- Every state reachable in Example 5 is one of the three pairwise distinct states
`(reset_at q, O)`, `(X_at q, O)`, or `(___, O)` (`main.tex:535-539`). -/
theorem exampleReset_state_mem (u : ReachableState (some exampleResetBody, zeroValuation)) :
    u = exampleResetInit ∨ u = exampleResetX ∨ u = exampleResetDone := by
  have hmem := mem_reachableBodySet_of_canReach u.reachable
  have hval : u.val.2 = zeroValuation := by funext e; exact e.elim
  change u.val.1 ∈ reachableBodySet (some (.reset 0)) at hmem
  rw [reachableBodySet_reset] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h0 | h1 | h2
  · left; exact ReachableState.ext (Prod.ext h0 hval)
  · right; left; exact ReachableState.ext (Prod.ext h1 hval)
  · right; right; exact ReachableState.ext (Prod.ext h2 hval)

/-- The three states of Example 5 are pairwise distinct. -/
theorem exampleReset_states_distinct :
    exampleResetInit ≠ exampleResetX ∧
    exampleResetInit ≠ exampleResetDone ∧
    exampleResetX ≠ exampleResetDone := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun u => u.val.1) h
    simp [exampleResetInit, exampleResetX, exampleResetBody] at h1
  · intro h
    have h1 := congrArg (fun u => u.val.1) h
    simp [exampleResetInit, exampleResetDone, exampleResetBody] at h1
  · intro h
    have h1 : (some (.gate (pauliXGate 0)) : Option (Body 1 Empty)) = none :=
      congrArg (fun u => u.val.1) h
    cases h1

/-! ### Example 6 (`main.tex:552-581`): Two-Qubit `hadamard_at q2; m <- measure q1` -/

/-- Two-qubit body `hadamard_at q2; m <- measure q1` with $\mathcal{B} = \{m\}$
(`main.tex:552-581`). -/
@[expose]
noncomputable def exampleHadamardMeasBody : Body 2 Unit :=
  .seq (.gate (hadamardGate 1)) (.measure () 0)

/-- Exact transitions of the QMC for Example 6 (`main.tex:573-577`). -/
theorem exampleHadamardMeas_transitions :
    let init := ReachableState.init (some exampleHadamardMeasBody, zeroValuation)
    let hstep1 : Step init.val (hadamardSuperOp 1) (some (.measure () 0), zeroValuation) :=
      Step.seqDone (Step.gate (hadamardGate 1) zeroValuation)
    let sMeas := init.step hstep1
    let sDone0 := sMeas.step (Step.measure () 0 zeroValuation false)
    let sDone1 := sMeas.step (Step.measure () 0 zeroValuation true)
    (bodyChain exampleHadamardMeasBody).IsQMC ∧
    sDone0 ≠ sDone1 ∧
    (bodyChain exampleHadamardMeasBody).transition init sMeas = hadamardSuperOp 1 ∧
    (bodyChain exampleHadamardMeasBody).transition sMeas sDone0 = measSuperOp 0 false ∧
    (bodyChain exampleHadamardMeasBody).transition sMeas sDone1 = measSuperOp 0 true ∧
    (bodyChain exampleHadamardMeasBody).transition sDone0 sDone0 = TraceNonincreasingSuperOp.id ∧
    (bodyChain exampleHadamardMeasBody).transition sDone1 sDone1 = TraceNonincreasingSuperOp.id ∧
    () ∉ (bodyChain exampleHadamardMeasBody).label sDone0 ∧
    () ∈ (bodyChain exampleHadamardMeasBody).label sDone1 := by
  dsimp only
  refine ⟨bodyChain_isQMC exampleHadamardMeasBody, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : Function.update (zeroValuation (Var := Unit)) () false () =
        Function.update zeroValuation () true () :=
      congrFun (congrArg (fun u => u.val.2) h) ()
    simp at hm
  · exact bodyChain_transition_eq_of_step
      (Step.seqDone (Step.gate (hadamardGate 1) zeroValuation))
  · exact bodyChain_transition_eq_of_step (Step.measure () 0 zeroValuation false)
  · exact bodyChain_transition_eq_of_step (Step.measure () 0 zeroValuation true)
  · exact bodyChain_transition_eq_of_step (Step.empty _)
  · exact bodyChain_transition_eq_of_step (Step.empty _)
  · rw [bodyChain_label_iff]
    change ¬ (Function.update (zeroValuation (Var := Unit)) () false () = true)
    simp
  · rw [bodyChain_label_iff]
    change Function.update (zeroValuation (Var := Unit)) () true () = true
    simp

/-! ### Example 7 (`main.tex:583-625`): Two-Qubit `m1 <- measure q1; m2 <- measure q2` -/

/-- Two-qubit body `m1 <- measure q1; m2 <- measure q2` with $\mathcal{B} = \{m_1, m_2\}$
represented by `Fin 2` (`0 = m1`, `1 = m2`) (`main.tex:583-625`). -/
@[expose]
def exampleTwoMeasBody : Body 2 (Fin 2) :=
  .seq (.measure 0 0) (.measure 1 1)

/-- Exact branching transitions and four distinct terminal states of Example 7
(`main.tex:612-621`). -/
theorem exampleTwoMeas_transitions :
    let init := ReachableState.init (some exampleTwoMeasBody, zeroValuation)
    let s0 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation false))
    let s1 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation true))
    let s00 := s0.step (Step.measure 1 1 _ false)
    let s01 := s0.step (Step.measure 1 1 _ true)
    let s10 := s1.step (Step.measure 1 1 _ false)
    let s11 := s1.step (Step.measure 1 1 _ true)
    (bodyChain exampleTwoMeasBody).IsQMC ∧
    (bodyChain exampleTwoMeasBody).transition init s0 = measSuperOp 0 false ∧
    (bodyChain exampleTwoMeasBody).transition init s1 = measSuperOp 0 true ∧
    (bodyChain exampleTwoMeasBody).transition s0 s00 = measSuperOp 1 false ∧
    (bodyChain exampleTwoMeasBody).transition s0 s01 = measSuperOp 1 true ∧
    (bodyChain exampleTwoMeasBody).transition s1 s10 = measSuperOp 1 false ∧
    (bodyChain exampleTwoMeasBody).transition s1 s11 = measSuperOp 1 true ∧
    (bodyChain exampleTwoMeasBody).label s00 = ∅ ∧
    (bodyChain exampleTwoMeasBody).label s11 = Set.univ := by
  dsimp only
  refine ⟨bodyChain_isQMC exampleTwoMeasBody, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bodyChain_transition_eq_of_step (Step.seqDone (Step.measure 0 0 zeroValuation false))
  · exact bodyChain_transition_eq_of_step (Step.seqDone (Step.measure 0 0 zeroValuation true))
  · exact bodyChain_transition_eq_of_step (Step.measure 1 1 _ false)
  · exact bodyChain_transition_eq_of_step (Step.measure 1 1 _ true)
  · exact bodyChain_transition_eq_of_step (Step.measure 1 1 _ false)
  · exact bodyChain_transition_eq_of_step (Step.measure 1 1 _ true)
  · ext b
    rw [bodyChain_label_iff]
    change Function.update (Function.update (zeroValuation (Var := Fin 2)) 0 false) 1 false b =
      true ↔ b ∈ (∅ : Set (Fin 2))
    fin_cases b <;> simp
  · ext b
    rw [bodyChain_label_iff]
    change Function.update (Function.update (zeroValuation (Var := Fin 2)) 0 true) 1 true b =
      true ↔ b ∈ (Set.univ : Set (Fin 2))
    fin_cases b <;> simp

/-! ### Example 8 (`\label{ex8}`, `main.tex:627-671`): Single-Qubit Conditional Program -/

/-- Single-qubit conditional body `m <- measure q; b <- dynamic_lift m; if b then hadamard_at q
else X_at q` with $\mathcal{B} = \{m, b\}$ (`0 = m`, `1 = b`) (`main.tex:627-671`). -/
@[expose]
noncomputable def exampleCondBody : Body 1 (Fin 2) :=
  .seq (.measure 0 0)
    (.seq (.dynamicLift 1 0)
      (.ite 1 (.gate (hadamardGate 0)) (.gate (pauliXGate 0))))

/-- Exact two-branch execution of Example 8 (`\label{ex8}`, `main.tex:658-667`): outcome `0`
executes `X_at q` and ends with `b = false`, whereas outcome `1` executes `hadamard_at q` and ends
with `b = true`. -/
theorem exampleCond_transitions :
    let init := ReachableState.init (some exampleCondBody, zeroValuation)
    let s2_0 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation false))
    let s3_0 := s2_0.step (Step.seqDone (Step.dynamicLift 1 0 _))
    let sX := s3_0.step (Step.iteFalse 1 _ _ _ (by simp))
    let sDone0 := sX.step (Step.gate (pauliXGate 0) _)
    let s2_1 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation true))
    let s3_1 := s2_1.step (Step.seqDone (Step.dynamicLift 1 0 _))
    let sH := s3_1.step (Step.iteTrue 1 _ _ _ (by simp))
    let sDone1 := sH.step (Step.gate (hadamardGate 0) _)
    (bodyChain exampleCondBody).IsQMC ∧
    (bodyChain exampleCondBody).transition init s2_0 = measSuperOp 0 false ∧
    (bodyChain exampleCondBody).transition s2_0 s3_0 = TraceNonincreasingSuperOp.id ∧
    (bodyChain exampleCondBody).transition s3_0 sX = TraceNonincreasingSuperOp.id ∧
    (bodyChain exampleCondBody).transition sX sDone0 = pauliXSuperOp 0 ∧
    (bodyChain exampleCondBody).transition sDone0 sDone0 = TraceNonincreasingSuperOp.id ∧
    (bodyChain exampleCondBody).transition init s2_1 = measSuperOp 0 true ∧
    (bodyChain exampleCondBody).transition s2_1 s3_1 = TraceNonincreasingSuperOp.id ∧
    (bodyChain exampleCondBody).transition s3_1 sH = TraceNonincreasingSuperOp.id ∧
    (bodyChain exampleCondBody).transition sH sDone1 = hadamardSuperOp 0 ∧
    (bodyChain exampleCondBody).transition sDone1 sDone1 = TraceNonincreasingSuperOp.id := by
  dsimp only
  refine ⟨bodyChain_isQMC exampleCondBody, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bodyChain_transition_eq_of_step (Step.seqDone (Step.measure 0 0 zeroValuation false))
  · exact bodyChain_transition_eq_of_step (Step.seqDone (Step.dynamicLift 1 0 _))
  · exact bodyChain_transition_eq_of_step (Step.iteFalse 1 _ _ _ (by simp))
  · rw [pauliXSuperOp_eq_placedGateSuperOp]
    exact bodyChain_transition_eq_of_step (Step.gate (pauliXGate 0) _)
  · exact bodyChain_transition_eq_of_step (Step.empty _)
  · exact bodyChain_transition_eq_of_step (Step.seqDone (Step.measure 0 0 zeroValuation true))
  · exact bodyChain_transition_eq_of_step (Step.seqDone (Step.dynamicLift 1 0 _))
  · exact bodyChain_transition_eq_of_step (Step.iteTrue 1 _ _ _ (by simp))
  · exact bodyChain_transition_eq_of_step (Step.gate (hadamardGate 0) _)
  · exact bodyChain_transition_eq_of_step (Step.empty _)

/-! ### Example 9 (`main.tex:722-766`): Two-Qubit Tail-Recursive Program & Joint Witness -/

/-- Two-qubit tail-recursive Quip-E program (`main.tex:722-766`):
```
m1 <- measure q1
b1 <- dynamic_lift m1
if b1 then hadamard_at q2 else X_at q2
exitOn b1
```
with $\mathcal{B} = \{m_1, b_1\}$ (`0 = m1`, `1 = b1`). -/
@[expose]
noncomputable def exampleLoopProg : Program 2 (Fin 2) where
  body := .seq (.measure 0 0)
    (.seq (.dynamicLift 1 0)
      (.ite 1 (.gate (hadamardGate 1)) (.gate (pauliXGate 1))))
  exitCond := 1

/-- Non-degenerate intended-domain joint witness for Example 9 (`main.tex:722-766`), Theorem 3.1,
Definition 3.3, and Definition 2.2:
* `programChain exampleLoopProg` is a genuine QMC (Theorem 3.1);
* `bodyQuasiQMC exampleLoopProg.body` is acyclic and is **not** a QMC (Definition 3.3);
* on the `b1 = 0` terminal state `(___, O)`, `programChain` adds the loop-back transition
  `(___, O) --I--> (body, O)` (`main.tex:759`), making `programChain` cyclic;
* on the `b1 = 1` terminal state `(___, O'')`, `programChain` adds the exit self-loop
  `(___, O'') --I--> (___, O'')` (`main.tex:763`). -/
theorem exampleLoopProg_witness :
    let init := ReachableState.init (some exampleLoopProg.body, zeroValuation)
    let s2_0 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation false))
    let s3_0 := s2_0.step (Step.seqDone (Step.dynamicLift 1 0 _))
    let sX := s3_0.step (Step.iteFalse 1 _ _ _ (by simp))
    let sDone0 := sX.step (Step.gate (pauliXGate 1) _)
    let s2_1 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation true))
    let s3_1 := s2_1.step (Step.seqDone (Step.dynamicLift 1 0 _))
    let sH := s3_1.step (Step.iteTrue 1 _ _ _ (by simp))
    let sDone1 := sH.step (Step.gate (hadamardGate 1) _)
    (programChain exampleLoopProg).IsQMC ∧
    (bodyQuasiQMC exampleLoopProg.body).IsAcyclic ∧
    ¬ (bodyQuasiQMC exampleLoopProg.body).IsQMC ∧
    (programChain exampleLoopProg).transition init s2_0 = measSuperOp 0 false ∧
    (programChain exampleLoopProg).transition sX sDone0 = pauliXSuperOp 1 ∧
    (programChain exampleLoopProg).transition sDone0 init = TraceNonincreasingSuperOp.id ∧
    (programChain exampleLoopProg).transition init s2_1 = measSuperOp 0 true ∧
    (programChain exampleLoopProg).transition sH sDone1 = hadamardSuperOp 1 ∧
    (programChain exampleLoopProg).transition sDone1 sDone1 = TraceNonincreasingSuperOp.id ∧
    ¬ (programChain exampleLoopProg).IsAcyclic := by
  dsimp only
  let init := ReachableState.init (some exampleLoopProg.body, zeroValuation)
  let s2_0 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation false))
  let s3_0 := s2_0.step (Step.seqDone (Step.dynamicLift 1 0 _))
  let sX := s3_0.step (Step.iteFalse 1 _ _ _ (by simp))
  let sDone0 := sX.step (Step.gate (pauliXGate 1) _)
  let s2_1 := init.step (Step.seqDone (Step.measure 0 0 zeroValuation true))
  let s3_1 := s2_1.step (Step.seqDone (Step.dynamicLift 1 0 _))
  let sH := s3_1.step (Step.iteTrue 1 _ _ _ (by simp))
  let sDone1 := sH.step (Step.gate (hadamardGate 1) _)
  have hIdNe : (TraceNonincreasingSuperOp.id :
      TraceNonincreasingSuperOp (Fin 2 → Bool)) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg DFunLike.coe h) (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    simp only [TraceNonincreasingSuperOp.id_apply, TraceNonincreasingSuperOp.zero_apply] at h1
    have h00 := congrFun (congrFun h1 (fun _ => false)) (fun _ => false)
    simp at h00
  have hM0Ne : (measSuperOp (n := 2) 0 false) ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg DFunLike.coe h) (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    have h00 := congrFun (congrFun h1 (fun _ => false)) (fun _ => false)
    rw [measSuperOp_entry, TraceNonincreasingSuperOp.zero_apply] at h00
    simp at h00
  have hXNe : pauliXSuperOp (n := 2) 1 ≠ 0 := by
    intro h
    rw [pauliXSuperOp_eq_placedGateSuperOp] at h
    have h1 := congrFun (congrArg DFunLike.coe h) (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    have htr := congrArg Matrix.trace h1
    rw [TraceNonincreasingSuperOp.zero_apply, Matrix.trace_zero] at htr
    have htp := (isTracePreserving_placedGateSuperOp (pauliXGate (n := 2) 1)).trace_eq 1
    rw [TraceNonincreasingSuperOp.coe_toSuperOp_apply, htr, Matrix.trace_one] at htp
    simp at htp
  have hTr1 : (programChain exampleLoopProg).transition init s2_0 = measSuperOp 0 false := by
    rw [programChain_transition_of_isSome exampleLoopProg rfl]
    exact bodyChain_transition_eq_of_step (Step.seqDone (Step.measure 0 0 zeroValuation false))
  have hTr2 : (programChain exampleLoopProg).transition s2_0 s3_0 =
      TraceNonincreasingSuperOp.id := by
    rw [programChain_transition_of_isSome exampleLoopProg rfl]
    exact bodyChain_transition_eq_of_step (Step.seqDone (Step.dynamicLift 1 0 _))
  have hTr3 : (programChain exampleLoopProg).transition s3_0 sX =
      TraceNonincreasingSuperOp.id := by
    rw [programChain_transition_of_isSome exampleLoopProg rfl]
    exact bodyChain_transition_eq_of_step (Step.iteFalse 1 _ _ _ (by simp))
  have hTr4 : (programChain exampleLoopProg).transition sX sDone0 = pauliXSuperOp 1 := by
    rw [programChain_transition_of_isSome exampleLoopProg rfl, pauliXSuperOp_eq_placedGateSuperOp]
    exact bodyChain_transition_eq_of_step (Step.gate (pauliXGate 1) _)
  have hLoop : (programChain exampleLoopProg).transition sDone0 init =
      TraceNonincreasingSuperOp.id := by
    have hnone : sDone0.val.1 = none := rfl
    have hfalse : sDone0.val.2 exampleLoopProg.exitCond = false := by
      simp [sDone0, sX, s3_0, s2_0, init, exampleLoopProg]
    rw [programChain_transition_none_loop exampleLoopProg hnone hfalse init]
    simp [init]
  have hExit : (programChain exampleLoopProg).transition sDone1 sDone1 =
      TraceNonincreasingSuperOp.id := by
    have hnone : sDone1.val.1 = none := rfl
    have htrue : sDone1.val.2 exampleLoopProg.exitCond = true := by
      simp [sDone1, sH, s3_1, s2_1, init, exampleLoopProg]
    rw [programChain_transition_none_exit exampleLoopProg hnone htrue sDone1]
    simp
  refine ⟨programChain_isQMC exampleLoopProg, bodyQuasiQMC_isAcyclic exampleLoopProg.body,
    bodyQuasiQMC_not_isQMC exampleLoopProg.body, hTr1, hTr4, hLoop, ?_, ?_, hExit, ?_⟩
  · rw [programChain_transition_of_isSome exampleLoopProg rfl]
    exact bodyChain_transition_eq_of_step (Step.seqDone (Step.measure 0 0 zeroValuation true))
  · rw [programChain_transition_of_isSome exampleLoopProg rfl]
    exact bodyChain_transition_eq_of_step (Step.gate (hadamardGate 1) _)
  · intro hacyc
    have hEdge1 : (programChain exampleLoopProg).HasEdge init s2_0 := by
      rw [QuantumTransitionSystem.hasEdge_iff, hTr1]; exact hM0Ne
    have hEdge2 : (programChain exampleLoopProg).HasEdge s2_0 s3_0 := by
      rw [QuantumTransitionSystem.hasEdge_iff, hTr2]; exact hIdNe
    have hEdge3 : (programChain exampleLoopProg).HasEdge s3_0 sX := by
      rw [QuantumTransitionSystem.hasEdge_iff, hTr3]; exact hIdNe
    have hEdge4 : (programChain exampleLoopProg).HasEdge sX sDone0 := by
      rw [QuantumTransitionSystem.hasEdge_iff, hTr4]; exact hXNe
    have hEdge5 : (programChain exampleLoopProg).HasEdge sDone0 init := by
      rw [QuantumTransitionSystem.hasEdge_iff, hLoop]; exact hIdNe
    have hcycle : Relation.TransGen (programChain exampleLoopProg).HasEdge init init :=
      ((((Relation.TransGen.single hEdge1).tail hEdge2).tail hEdge3).tail hEdge4).tail hEdge5
    exact ((programChain exampleLoopProg).isAcyclic_iff.mp hacyc) init hcycle

/-- Concrete QCTL formula witness over `Fin 2` qubits and `Fin 2` atomic propositions
(`main.tex:341-348`), together with `qprob` evaluation on the pure basis state $|00\rangle\langle
00|$ (`main.tex:356-359`). -/
noncomputable def exampleQCTLFormula : QCTLStateFormula (Fin 2 → Bool) (Fin 2) :=
  .quant .ge (measSuperOp 0 false) (.until (.neg (.atom 1)) (.atom 1))

/-- On the two-qubit basis state $|00\rangle\langle 00|$, measuring qubit `0` with outcome `0`
succeeds with probability `1` (`qprob = 1`). -/
theorem exampleQProb_zeroState :
    let ρ₀ := Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ : Fin 2 => false))
    Cslib.Quantum.IsDensityMatrix ρ₀ ∧
    qprob (measSuperOp 0 false) ρ₀ = 1 := by
  dsimp only
  have hnorm : ‖Cslib.Quantum.ket (fun _ : Fin 2 => false)‖ = 1 :=
    Cslib.Quantum.norm_ket _
  have hdens := Cslib.Quantum.isDensityMatrix_pureState hnorm
  refine ⟨hdens, ?_⟩
  rw [qprob_eq]
  have heq : measSuperOp (n := 2) 0 false
      (Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ : Fin 2 => false))) =
      Cslib.Quantum.pureState (Cslib.Quantum.ket (fun _ : Fin 2 => false)) := by
    ext x y
    rw [measSuperOp_entry]
    by_cases hx : x = fun _ => false
    · subst hx
      by_cases hy : y = fun _ => false
      · subst hy; simp
      · simp [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, hy]
    · simp [Cslib.Quantum.pureState_apply, Cslib.Quantum.ket_apply, hx]
  rw [heq, hdens.trace_eq_one, Complex.one_re]

end Papers.arxiv_2006_02847
