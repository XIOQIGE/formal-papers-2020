module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose and Christian Glaßer,
   "NP-Completeness, Proof Systems, and Disjoint NP-Pairs", lipics-stacs-2020-9, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.9. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_9.Defs
public import Papers.lipics_stacs_2020_9.ProofSystems
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BakerGillSolovay
import CslibFrontier.Computability.Complexity.AcceptCount
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Lowness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Shared Oracle Construction Infrastructure

Core infrastructure for the oracle constructions in Section 4 of Titus Dose and Christian Glaßer,
*NP-Completeness, Proof Systems, and Disjoint NP-Pairs* (LIPIcs STACS 2020, Article 9):

* The double-exponential tower `tower : ℕ → ℕ` (`tower 0 = 2`, `tower (n + 1) = 2 ^ (2 ^ tower n)`)
  separating oracle query scales in Theorems 11 and 23.
* Deterministic replay query extraction (`replayQueries`, `oracleQueries`), length bounds, and
  oracle agreement theorems (`runOracleMachine_congr_queries`, `runOracleMachine_congr_lt_fuel`).
* Countable enumerations of polynomial-time oracle transducers (`OracleCandidate`) and `NP^O` /
  `UP^O` verifiers (`NPCandidate`).
* Bipartite non-edge double-counting (`exists_pair_not_adjacent`) for disjoint-pair diagonalization.
* Polynomial-time decoding of framed bitstring lists (`decodeFrames`).
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM Turing.MultiTapePTM Probability

/-! ### Double-exponential tower `e(n)` -/

/-- The double-exponential tower `e(0) = 2`, `e(n + 1) = 2 ^ (2 ^ e(n))`. -/
@[expose] def tower : ℕ → ℕ
  | 0 => 2
  | n + 1 => 2 ^ (2 ^ tower n)

/-- Base case of `tower`. -/
theorem tower_zero : tower 0 = 2 := rfl

/-- Recursive step of `tower`. -/
theorem tower_succ (n : ℕ) : tower (n + 1) = 2 ^ (2 ^ tower n) := rfl

theorem two_le_tower (n : ℕ) : 2 ≤ tower n := by
  induction n with
  | zero => simp [tower]
  | succ n _ =>
    have h1 : 1 ≤ 2 ^ tower n := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ (2 ^ tower n) :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ tower n) := Nat.pow_le_pow_right (by norm_num) h1
    simpa [tower] using h2

theorem tower_pos (n : ℕ) : 0 < tower n :=
  lt_of_lt_of_le (by norm_num) (two_le_tower n)

theorem even_tower (n : ℕ) : tower n % 2 = 0 := by
  cases n with
  | zero => simp [tower]
  | succ n =>
    simp only [tower]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := tower n))
    rw [hk, Nat.add_comm, pow_succ]
    omega

theorem two_pow_tower_lt_tower_succ (n : ℕ) : 2 ^ tower n < tower (n + 1) := by
  simp only [tower]
  exact Nat.lt_two_pow_self

theorem tower_lt_tower_succ (n : ℕ) : tower n < tower (n + 1) :=
  Nat.lt_two_pow_self.trans (two_pow_tower_lt_tower_succ n)

theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_tower_succ

theorem lt_tower (n : ℕ) : n < tower n := by
  induction n with
  | zero => simp [tower]
  | succ n ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (tower_lt_tower_succ n)

theorem exists_tower_ge (B : ℕ) : ∃ m, B ≤ tower m :=
  ⟨B, (lt_tower B).le⟩

/-- For every `T ≥ 2`, there is a unique `m` with `tower m ≤ T < tower (m + 1)`. Moreover, for
every `k < m`, `2 ^ (tower k + 1) ≤ 2 * T`. -/
theorem exists_largest_tower_le {T : ℕ} (hT : 2 ≤ T) :
    ∃ m, tower m ≤ T ∧ T < tower (m + 1) ∧ ∀ k < m, 2 ^ (tower k + 1) ≤ 2 * T := by
  classical
  have hex : ∃ m, T < tower m := ⟨T, lt_tower T⟩
  let next := Nat.find hex
  have hnext_gt : T < tower next := Nat.find_spec hex
  have hnext_pos : 0 < next := by
    by_contra h0
    have h0' : next = 0 := by omega
    rw [h0', tower] at hnext_gt
    omega
  refine ⟨next - 1, ?_, ?_, ?_⟩
  · have hnot := Nat.find_min hex (show next - 1 < next by omega)
    omega
  · simpa [Nat.sub_add_cancel hnext_pos] using hnext_gt
  · intro k hk
    have hle1 : tower (k + 1) ≤ tower (next - 1) := tower_strictMono.monotone (by omega)
    have hle2 : tower (next - 1) ≤ T := by
      have hnot := Nat.find_min hex (show next - 1 < next by omega)
      omega
    have hlt : 2 ^ tower k < T :=
      (two_pow_tower_lt_tower_succ k).trans_le (hle1.trans hle2)
    rw [pow_succ, Nat.mul_comm]
    omega

/-! ### Oracle replay queries and agreement -/

/-- The list of oracle queries made during a replayed execution along transcript `answers`. -/
@[expose] def replayQueries {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : MultiTapePTM k Bool Control Operation) (input answers : List Bool) :
    List (List Bool) :=
  (List.range answers.length).filterMap fun i =>
    let cfg := machine.replayPrefix input answers i
    if (machine.pendingQuery cfg).isSome then some (machine.pendingRequest cfg) else none

/-- The list of oracle queries made by `machine` on `input` in `fuel` steps against oracle `O`. -/
@[expose] noncomputable def oracleQueries (O : Set (List Bool)) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool) :
    List (List Bool) :=
  replayQueries machine input
    (machine.oracleReplies (fun w => @decide (w ∈ O) (Classical.propDecidable _)) fuel input)

/-- Characterizing equation for `oracleQueries`. -/
theorem oracleQueries_eq (O : Set (List Bool)) [DecidablePred (· ∈ O)] {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool) :
    oracleQueries O machine fuel input =
      replayQueries machine input (machine.oracleReplies (fun w => decide (w ∈ O)) fuel input) := by
  unfold oracleQueries
  congr 1
  congr 1
  funext w
  exact decide_eq_decide.mpr Iff.rfl

theorem length_replayQueries_le {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : MultiTapePTM k Bool Control Operation) (input answers : List Bool) :
    (replayQueries machine input answers).length ≤ answers.length := by
  unfold replayQueries
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem length_lt_of_mem_replayQueries {k : ℕ} {Control Operation : Type} [DecidableEq Operation]
    (machine : MultiTapePTM k Bool Control Operation) {input answers q : List Bool}
    (hq : q ∈ replayQueries machine input answers) :
    q.length < answers.length := by
  unfold replayQueries at hq
  rw [List.mem_filterMap] at hq
  obtain ⟨i, hi, hqi⟩ := hq
  rw [List.mem_range] at hi
  dsimp only at hqi
  split_ifs at hqi with hsome
  injection hqi with hqeq
  rw [← hqeq]
  have hle := machine.length_pendingRequest_replayPrefix_le input answers i
  omega

theorem length_oracleQueries_le (O : Set (List Bool)) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool) :
    (oracleQueries O machine fuel input).length ≤ fuel := by
  classical
  unfold oracleQueries
  exact (length_replayQueries_le machine input _).trans
    (machine.length_oracleReplies _ fuel input).le

theorem length_lt_of_mem_oracleQueries {O : Set (List Bool)} {k m : ℕ}
    {machine : MultiTapePTM k Bool (Fin m) Unit} {fuel : ℕ} {input q : List Bool}
    (hq : q ∈ oracleQueries O machine fuel input) :
    q.length < fuel := by
  classical
  unfold oracleQueries at hq
  have hlt := length_lt_of_mem_replayQueries machine hq
  rwa [machine.length_oracleReplies] at hlt

theorem sum_length_oracleQueries_le (O : Set (List Bool)) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool) :
    ((oracleQueries O machine fuel input).map List.length).sum ≤ fuel * fuel := by
  have hall : ∀ l ∈ (oracleQueries O machine fuel input).map List.length, l ≤ fuel := by
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨q, hq, rfl⟩ := hl
    exact (length_lt_of_mem_oracleQueries hq).le
  have h1 : ((oracleQueries O machine fuel input).map List.length).sum ≤
      (oracleQueries O machine fuel input).length * fuel := by
    calc ((oracleQueries O machine fuel input).map List.length).sum
        ≤ ((oracleQueries O machine fuel input).map List.length).length • fuel :=
          List.sum_le_length_nsmul _ fuel hall
      _ = (oracleQueries O machine fuel input).length * fuel := by simp
  exact h1.trans (Nat.mul_le_mul_right fuel (length_oracleQueries_le O machine fuel input))

/-- `runOracleMachine` equals `replayOutput` along the canonical `oracleReplies` transcript. -/
theorem runOracleMachine_eq_replayOutput (O : Set (List Bool)) [DecidablePred (· ∈ O)] {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool) :
    runOracleMachine O machine fuel input =
      machine.replayOutput input (machine.oracleReplies (fun w => decide (w ∈ O)) fuel input) := by
  have hlo : languageOracle O = fun (q : Unit × List Bool) => [decide (q.2 ∈ O)] := by
    funext q
    simp [languageOracle, decide_eq_decide]
  rw [runOracleMachine_eq, hlo, machine.replayOutput_oracleReplies]

/-- If two oracles agree on every query in `oracleQueries O machine fuel input`, then they produce
the same transcript, the same query list, and the same output. -/
theorem oracleReplies_congr_of_queries {O O' : Set (List Bool)} [DecidablePred (· ∈ O)]
    [DecidablePred (· ∈ O')] {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool)
    (hagree : ∀ q ∈ oracleQueries O machine fuel input, q ∈ O ↔ q ∈ O') :
    machine.oracleReplies (fun w => decide (w ∈ O)) fuel input =
      machine.oracleReplies (fun w => decide (w ∈ O')) fuel input := by
  set t := machine.oracleReplies (fun w => decide (w ∈ O)) fuel input
  set t' := machine.oracleReplies (fun w => decide (w ∈ O')) fuel input
  have hlen : t.length = fuel := machine.length_oracleReplies _ fuel input
  have hlen' : t'.length = fuel := machine.length_oracleReplies _ fuel input
  have htake : ∀ i ≤ fuel, t.take i = t'.take i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hlt : i < fuel := hi
      have ih := ih hlt.le
      have hcfg : machine.replayPrefix input t i = machine.replayPrefix input t' i := by
        simp only [replayPrefix, ih]
      have hbit : t[i]'(by omega) = t'[i]'(by omega) := by
        rw [← List.getD_eq_getElem t false, ← List.getD_eq_getElem t' false,
          machine.getD_oracleReplies _ fuel input i hlt,
          machine.getD_oracleReplies _ fuel input i hlt]
        dsimp only
        rw [← hcfg]
        split_ifs with hsome
        · have hmem : machine.pendingRequest (machine.replayPrefix input t i) ∈
              oracleQueries O machine fuel input := by
            rw [oracleQueries_eq]
            unfold replayQueries
            rw [List.mem_filterMap]
            refine ⟨i, List.mem_range.mpr (by rw [machine.length_oracleReplies]; exact hlt), ?_⟩
            simp [t, hsome]
          exact decide_eq_decide.mpr (hagree _ hmem)
        · rfl
      rw [List.take_succ_eq_append_getElem (by omega),
        List.take_succ_eq_append_getElem (by omega), ih, hbit]
  simpa only [List.take_of_length_le hlen.le, List.take_of_length_le hlen'.le] using
    htake fuel le_rfl

theorem runOracleMachine_congr_queries {O O' : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool)
    (hagree : ∀ q ∈ oracleQueries O machine fuel input, q ∈ O ↔ q ∈ O') :
    runOracleMachine O machine fuel input = runOracleMachine O' machine fuel input := by
  classical
  rw [runOracleMachine_eq_replayOutput, runOracleMachine_eq_replayOutput,
    oracleReplies_congr_of_queries machine fuel input hagree]

theorem oracleQueries_congr_queries {O O' : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool)
    (hagree : ∀ q ∈ oracleQueries O machine fuel input, q ∈ O ↔ q ∈ O') :
    oracleQueries O machine fuel input = oracleQueries O' machine fuel input := by
  classical
  rw [oracleQueries_eq, oracleQueries_eq, oracleReplies_congr_of_queries machine fuel input hagree]

theorem runOracleMachine_congr_lt_fuel {O O' : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool)
    (hagree : ∀ q : List Bool, q.length < fuel → (q ∈ O ↔ q ∈ O')) :
    runOracleMachine O machine fuel input = runOracleMachine O' machine fuel input :=
  runOracleMachine_congr_queries machine fuel input fun q hq =>
    hagree q (length_lt_of_mem_oracleQueries hq)

theorem oracleQueries_congr_lt_fuel {O O' : Set (List Bool)} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (fuel : ℕ) (input : List Bool)
    (hagree : ∀ q : List Bool, q.length < fuel → (q ∈ O ↔ q ∈ O')) :
    oracleQueries O machine fuel input = oracleQueries O' machine fuel input :=
  oracleQueries_congr_queries machine fuel input fun q hq =>
    hagree q (length_lt_of_mem_oracleQueries hq)

/-- Computing `replayQueries` from `(input, answers)` is polynomial-time. -/
theorem computableInPolyTime_replayQueries {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) :
    ComputableInPolyTime (fun p : List Bool × List Bool => replayQueries machine p.1 p.2)
      (encPair encBits encBits) (encList encBits) := by
  let stepFn : (List Bool × List Bool) → ℕ → List (List Bool) := fun p i =>
    let cfg := machine.replayPrefix p.1 p.2 i
    if (machine.pendingQuery cfg).isSome then [machine.pendingRequest cfg] else []
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × ℕ => stepFn q.1 q.2)
      (encPair (encPair encBits encBits) encUnary) (encList encBits) := by
    have hthen : ComputableInPolyTime
        (fun q : (List Bool × List Bool) × ℕ =>
          [machine.pendingRequest (machine.replayPrefix q.1.1 q.1.2 q.2)])
        (encPair (encPair encBits encBits) encUnary) (encList encBits) :=
      ComputableInPolyTime.cons' machine.replayPrefix_pendingRequest_pt (.const [])
    exact ComputableInPolyTime.ite machine.replayPrefix_isQuery_pt hthen (.const [])
  have hrange : ComputableInPolyTime
      (fun p : List Bool × List Bool => List.range p.2.length)
      (encPair encBits encBits) (encList encUnary) := by fun_prop
  have hflat := ComputableInPolyTime.flatMapWithInput (f := stepFn) hrange hstep
  refine hflat.of_enc_eq fun p => congrArg (encList encBits) ?_
  dsimp only [stepFn]
  unfold replayQueries
  have haux : ∀ (l : List ℕ) (f : ℕ → Option (List Bool)),
      l.filterMap f = l.flatMap (fun i => match f i with | some x => [x] | none => []) := by
    intro l f
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons, List.flatMap_cons, ih]
      cases f a <;> simp
  rw [haux]
  congr 1
  funext i
  dsimp only
  split_ifs <;> simp

/-! ### Countable enumerations of oracle transducers and `NP^O` / `UP^O` verifiers -/

/-- A polynomial-time oracle transducer candidate: a finite multi-tape oracle machine together with
clock constants `(c, d)` for the clock `c * (n + 1) ^ d`. -/
abbrev OracleCandidate : Type := BakerGillSolovay.Candidate

/-- The polynomial clock `c * (n + 1) ^ d` of an oracle candidate. -/
@[expose] def OracleCandidate.clock (cand : OracleCandidate) (n : ℕ) : ℕ :=
  cand.2.2.2.1 * (n + 1) ^ cand.2.2.2.2

/-- Characterizing equation for `OracleCandidate.clock`. -/
theorem OracleCandidate.clock_eq (cand : OracleCandidate) (n : ℕ) :
    cand.clock n = cand.2.2.2.1 * (n + 1) ^ cand.2.2.2.2 := rfl

/-- The output of an oracle candidate on `x` relative to oracle `O`. -/
@[expose] noncomputable def OracleCandidate.eval (O : Set (List Bool))
    (cand : OracleCandidate) (x : List Bool) : List Bool :=
  runOracleMachine O cand.2.2.1 (cand.clock x.length) x

/-- Characterizing equation for `OracleCandidate.eval`. -/
theorem OracleCandidate.eval_eq (O : Set (List Bool)) (cand : OracleCandidate) (x : List Bool) :
    cand.eval O x = runOracleMachine O cand.2.2.1 (cand.clock x.length) x := rfl

/-- The oracle queries made by an oracle candidate on `x` relative to oracle `O`. -/
@[expose] noncomputable def OracleCandidate.queries (O : Set (List Bool))
    (cand : OracleCandidate) (x : List Bool) : List (List Bool) :=
  oracleQueries O cand.2.2.1 (cand.clock x.length) x

/-- Characterizing equation for `OracleCandidate.queries`. -/
theorem OracleCandidate.queries_eq (O : Set (List Bool))
    (cand : OracleCandidate) (x : List Bool) :
    cand.queries O x = oracleQueries O cand.2.2.1 (cand.clock x.length) x := rfl

theorem OracleCandidate.length_queries_le (O : Set (List Bool))
    (cand : OracleCandidate) (x : List Bool) :
    (cand.queries O x).length ≤ cand.clock x.length :=
  length_oracleQueries_le O cand.2.2.1 (cand.clock x.length) x

theorem OracleCandidate.length_lt_of_mem_queries {O : Set (List Bool)}
    {cand : OracleCandidate} {x q : List Bool} (hq : q ∈ cand.queries O x) :
    q.length < cand.clock x.length :=
  length_lt_of_mem_oracleQueries hq

theorem OracleCandidate.eval_congr_queries {O O' : Set (List Bool)}
    (cand : OracleCandidate) (x : List Bool)
    (hagree : ∀ q ∈ cand.queries O x, q ∈ O ↔ q ∈ O') :
    cand.eval O x = cand.eval O' x :=
  runOracleMachine_congr_queries cand.2.2.1 (cand.clock x.length) x hagree

theorem OracleCandidate.eval_congr_lt_clock {O O' : Set (List Bool)}
    (cand : OracleCandidate) (x : List Bool)
    (hagree : ∀ q : List Bool, q.length < cand.clock x.length → (q ∈ O ↔ q ∈ O')) :
    cand.eval O x = cand.eval O' x :=
  runOracleMachine_congr_lt_fuel cand.2.2.1 (cand.clock x.length) x hagree

/-- Every `ComputableInPolyTimeWithOracle O f encBits output` is realized by an
`OracleCandidate`. -/
theorem exists_oracleCandidate_of_computableInPolyTimeWithOracle {β : Type}
    {O : Set (List Bool)} {f : List Bool → β} {output : β ↪ List Bool}
    (hf : ComputableInPolyTimeWithOracle O f encBits output) :
    ∃ cand : OracleCandidate, ∀ x, cand.eval O x = output (f x) := by
  obtain ⟨program, hcert, hprog⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  refine ⟨⟨k, m, machine, c, d⟩, fun x => ?_⟩
  exact (hrun x (languageOracle O)).trans (congrArg output (hprog x))

/-- An `NP^O` (or `UP^O`) verifier candidate: a verifier transducer candidate together with witness
length polynomial constants `(a, b)` for `a * (n + 1) ^ b`. -/
abbrev NPCandidate : Type := OracleCandidate × ℕ × ℕ

/-- The witness length `a * (n + 1) ^ b` of an `NP` verifier candidate on inputs of length `n`. -/
@[expose] def NPCandidate.witnessLen (nc : NPCandidate) (n : ℕ) : ℕ :=
  nc.2.1 * (n + 1) ^ nc.2.2

/-- Characterizing equation for `NPCandidate.witnessLen`. -/
theorem NPCandidate.witnessLen_eq (nc : NPCandidate) (n : ℕ) :
    nc.witnessLen n = nc.2.1 * (n + 1) ^ nc.2.2 := rfl

/-- Upper bound on the verifier clock for any witness of length `nc.witnessLen n`. -/
@[expose] def NPCandidate.stepBound (nc : NPCandidate) (n : ℕ) : ℕ :=
  nc.1.clock (2 * n + 1 + nc.witnessLen n)

/-- Characterizing equation for `NPCandidate.stepBound`. -/
theorem NPCandidate.stepBound_eq (nc : NPCandidate) (n : ℕ) :
    nc.stepBound n = nc.1.clock (2 * n + 1 + nc.witnessLen n) := rfl

/-- Whether `nc` accepts `(x, w)` relative to oracle `O`. -/
@[expose] def NPCandidate.accepts (O : Set (List Bool)) (nc : NPCandidate)
    (x w : List Bool) : Prop :=
  w.length = nc.witnessLen x.length ∧
    nc.1.eval O (encPair encBits encBits (x, w)) = [true]

/-- The language accepted by `nc` relative to oracle `O`. -/
@[expose] def NPCandidate.lang (O : Set (List Bool)) (nc : NPCandidate) : Set (List Bool) :=
  {x | ∃ w, nc.accepts O x w}

/-- Queries made by `nc` on `(x, w)` relative to oracle `O`. -/
@[expose] noncomputable def NPCandidate.queries (O : Set (List Bool)) (nc : NPCandidate)
    (x w : List Bool) : List (List Bool) :=
  nc.1.queries O (encPair encBits encBits (x, w))

/-- Characterizing equation for `NPCandidate.queries`. -/
theorem NPCandidate.queries_eq (O : Set (List Bool)) (nc : NPCandidate) (x w : List Bool) :
    nc.queries O x w = nc.1.queries O (encPair encBits encBits (x, w)) := rfl

theorem NPCandidate.clock_pair_eq (nc : NPCandidate) {x w : List Bool}
    (hw : w.length = nc.witnessLen x.length) :
    nc.1.clock (encPair encBits encBits (x, w)).length = nc.stepBound x.length := by
  simp only [stepBound, length_encPair, encBits_apply, hw]

theorem NPCandidate.length_queries_le (O : Set (List Bool)) (nc : NPCandidate)
    {x w : List Bool} (hw : w.length = nc.witnessLen x.length) :
    (nc.queries O x w).length ≤ nc.stepBound x.length := by
  rw [← nc.clock_pair_eq hw]
  exact nc.1.length_queries_le O _

theorem NPCandidate.length_lt_of_mem_queries {O : Set (List Bool)} {nc : NPCandidate}
    {x w q : List Bool} (hw : w.length = nc.witnessLen x.length)
    (hq : q ∈ nc.queries O x w) :
    q.length < nc.stepBound x.length := by
  rw [← nc.clock_pair_eq hw]
  exact nc.1.length_lt_of_mem_queries hq

theorem NPCandidate.accepts_congr_queries {O O' : Set (List Bool)} {nc : NPCandidate}
    {x w : List Bool} (hagree : ∀ q ∈ nc.queries O x w, q ∈ O ↔ q ∈ O') :
    nc.accepts O x w ↔ nc.accepts O' x w := by
  unfold accepts
  rw [nc.1.eval_congr_queries _ hagree]

theorem NPCandidate.accepts_congr_lt_stepBound {O O' : Set (List Bool)} {nc : NPCandidate}
    {x w : List Bool}
    (hagree : ∀ q : List Bool, q.length < nc.stepBound x.length → (q ∈ O ↔ q ∈ O')) :
    nc.accepts O x w ↔ nc.accepts O' x w := by
  unfold accepts
  constructor <;> rintro ⟨hw, hev⟩ <;> refine ⟨hw, ?_⟩
  · rwa [← nc.1.eval_congr_lt_clock (encPair encBits encBits (x, w))
      (fun q hq => hagree q (by rwa [← nc.clock_pair_eq hw]))]
  · rwa [nc.1.eval_congr_lt_clock (encPair encBits encBits (x, w))
      (fun q hq => hagree q (by rwa [← nc.clock_pair_eq hw]))]

theorem NPCandidate.lang_congr_lt_stepBound {O O' : Set (List Bool)} {nc : NPCandidate}
    {x : List Bool}
    (hagree : ∀ q : List Bool, q.length < nc.stepBound x.length → (q ∈ O ↔ q ∈ O')) :
    x ∈ nc.lang O ↔ x ∈ nc.lang O' := by
  simp only [lang, Set.mem_ofPred_eq]
  exact exists_congr fun _ => nc.accepts_congr_lt_stepBound hagree

private theorem exists_monomial_bound (p : Polynomial ℕ) :
    ∃ a b : ℕ, ∀ n, p.eval n ≤ a * (n + 1) ^ b := by
  obtain ⟨a, b, hab⟩ := (ComputableInPolyTime.unary_eval p).polyBounded_length.exists_le
  exact ⟨a, b, fun n => by simpa [encUnary_apply] using hab n⟩

/-- Every `L ∈ NPWithOracle O encBits` is `nc.lang O` for some `nc : NPCandidate`. -/
theorem exists_npCandidate_of_mem_NPWithOracle {O : Set (List Bool)} {L : Set (List Bool)}
    (hL : L ∈ NPWithOracle O encBits) :
    ∃ nc : NPCandidate, nc.lang O = L := by
  obtain ⟨p, V, hV, hVL⟩ := hL
  obtain ⟨a, b, hab⟩ := exists_monomial_bound p
  let V' : List Bool × List Bool → Bool := fun xw => V (xw.1, xw.2.take (p.eval xw.1.length))
  have hV' : ComputableInPolyTimeWithOracle O V' (encPair encBits encBits) encBool :=
    hV.preprocess (g := fun xw : List Bool × List Bool => (xw.1, xw.2.take (p.eval xw.1.length)))
      (by fun_prop)
  have hV'raw : ComputableInPolyTimeWithOracle O
      (fun z : List Bool => V' (unframe z, dropFrame z)) encBits encBool :=
    hV'.preprocess (ComputableInPolyTime.unframe.prod ComputableInPolyTime.dropFrame)
  obtain ⟨cand, hcand⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle hV'raw
  refine ⟨(cand, a, b), Set.ext fun x => ?_⟩
  simp only [NPCandidate.lang, NPCandidate.accepts, NPCandidate.witnessLen, Set.mem_ofPred_eq]
  rw [hVL x]
  simp only [encBits_apply]
  have heval : ∀ w, cand.eval O (encPair encBits encBits (x, w)) = [true] ↔
      V (x, w.take (p.eval x.length)) = true := by
    intro w
    rw [hcand (encPair encBits encBits (x, w))]
    have hun : unframe (encPair encBits encBits (x, w)) = x := by
      simp [encPair_apply, encBits_apply]
    have hdr : dropFrame (encPair encBits encBits (x, w)) = w := by
      simp [encPair_apply, encBits_apply]
    rw [hun, hdr]
    cases hb : V' (x, w) <;> simp [V', encBool_apply, hb]
  constructor
  · rintro ⟨w, hw, hacc⟩
    have hacc' := (heval w).mp hacc
    exact ⟨w.take (p.eval x.length),
      by rw [List.length_take]; exact min_eq_left (hw ▸ hab x.length), hacc'⟩
  · rintro ⟨w, hw, hacc⟩
    let pad := a * (x.length + 1) ^ b - p.eval x.length
    refine ⟨w ++ List.replicate pad false, ?_, (heval _).mpr ?_⟩
    · simp only [List.length_append, List.length_replicate, hw, pad]
      have := hab x.length
      omega
    · rw [List.take_left' hw]
      exact hacc

/-- Every `L ∈ UPWithOracle O encBits` is `nc.lang O` for some `nc : NPCandidate` whose verifier
has at most one accepting witness per input relative to `O`. -/
theorem exists_upCandidate_of_mem_UPWithOracle {O : Set (List Bool)} {L : Set (List Bool)}
    (hL : L ∈ UPWithOracle O encBits) :
    ∃ nc : NPCandidate,
      (∀ x w₁ w₂, nc.accepts O x w₁ → nc.accepts O x w₂ → w₁ = w₂) ∧
      nc.lang O = L := by
  rw [mem_UPWithOracle] at hL
  obtain ⟨p, V, hV, huniq, hVL⟩ := hL
  obtain ⟨a, b, hab⟩ := exists_monomial_bound p
  let V' : List Bool × List Bool → Bool := fun xw =>
    V (xw.1, xw.2.take (p.eval xw.1.length)) && (xw.2.drop (p.eval xw.1.length)).all (!·)
  have hV' : ComputableInPolyTimeWithOracle O V' (encPair encBits encBits) encBool := by
    have h1 : ComputableInPolyTimeWithOracle O
        (fun xw : List Bool × List Bool => V (xw.1, xw.2.take (p.eval xw.1.length)))
        (encPair encBits encBits) encBool :=
      hV.preprocess (g := fun xw : List Bool × List Bool => (xw.1, xw.2.take (p.eval xw.1.length)))
        (by fun_prop)
    have h2 : ComputableInPolyTime
        (fun xw : List Bool × List Bool => (xw.2.drop (p.eval xw.1.length)).all (!·))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.bitsAllWithInput
        (list := fun xw : List Bool × List Bool => xw.2.drop (p.eval xw.1.length))
        (test := fun (_ : List Bool × List Bool) (c : Bool) => !c)
        (by fun_prop) (by fun_prop)
    exact oracle_bool_and h1 (h2.computableInPolyTimeWithOracle O)
  have hV'raw : ComputableInPolyTimeWithOracle O
      (fun z : List Bool => V' (unframe z, dropFrame z)) encBits encBool :=
    hV'.preprocess (ComputableInPolyTime.unframe.prod ComputableInPolyTime.dropFrame)
  obtain ⟨cand, hcand⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle hV'raw
  have heval : ∀ x w, cand.eval O (encPair encBits encBits (x, w)) = [true] ↔
      V (x, w.take (p.eval x.length)) = true ∧
        ∀ c ∈ w.drop (p.eval x.length), c = false := by
    intro x w
    rw [hcand (encPair encBits encBits (x, w))]
    have hun : unframe (encPair encBits encBits (x, w)) = x := by
      simp [encPair_apply, encBits_apply]
    have hdr : dropFrame (encPair encBits encBits (x, w)) = w := by
      simp [encPair_apply, encBits_apply]
    rw [hun, hdr]
    cases hb : V' (x, w)
    · simp only [encBool_apply, List.cons.injEq, Bool.false_eq_true, and_true, false_iff,
        not_and]
      intro hVtrue hall
      have hall' : (w.drop (p.eval x.length)).all (!·) = true := by
        rw [List.all_eq_true]
        intro c hc
        simp [hall c hc]
      have : V' (x, w) = true := by simp [V', hVtrue, hall']
      rw [this] at hb
      exact Bool.noConfusion hb
    · simp only [encBool_apply, true_iff]
      simp only [V', Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hb
      exact hb
  have hVuniq : ∀ x w₁ w₂, w₁.length = p.eval x.length → w₂.length = p.eval x.length →
      V (x, w₁) = true → V (x, w₂) = true → w₁ = w₂ := by
    intro x w₁ w₂ hlen₁ hlen₂ hv₁ hv₂
    by_contra hne
    have hle : acceptCount V x (p.eval x.length) ≤ 1 := by simpa [encBits_apply] using huniq x
    have hcard : 2 ≤ acceptCount V x (p.eval x.length) := by
      unfold acceptCount
      let v₁ : Fin (p.eval x.length) → Bool := fun i => w₁[i.val]'(by omega)
      let v₂ : Fin (p.eval x.length) → Bool := fun i => w₂[i.val]'(by omega)
      have hof₁ : List.ofFn v₁ = w₁ := by
        apply List.ext_getElem (by simp [hlen₁])
        intro i hi₁ hi₂
        simp [v₁]
      have hof₂ : List.ofFn v₂ = w₂ := by
        apply List.ext_getElem (by simp [hlen₂])
        intro i hi₁ hi₂
        simp [v₂]
      have hvne : v₁ ≠ v₂ := fun h => hne (by rw [← hof₁, ← hof₂, h])
      have hsub : ({v₁, v₂} : Finset _) ⊆ Finset.univ.filter
          (fun w : Fin (p.eval x.length) → Bool => V (x, List.ofFn w) = true) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · simp [hof₁, hv₁]
        · simp [hof₂, hv₂]
      have h2 : ({v₁, v₂} : Finset _).card = 2 := Finset.card_pair hvne
      exact h2 ▸ Finset.card_le_card hsub
    omega
  refine ⟨(cand, a, b), ?_, Set.ext fun x => ?_⟩
  · intro x w₁ w₂ ⟨hl₁, ha₁⟩ ⟨hl₂, ha₂⟩
    obtain ⟨hv₁, hd₁⟩ := (heval x w₁).mp ha₁
    obtain ⟨hv₂, hd₂⟩ := (heval x w₂).mp ha₂
    have hle := hab x.length
    have ht₁ : (w₁.take (p.eval x.length)).length = p.eval x.length := by
      rw [List.length_take]; simp only [NPCandidate.witnessLen] at hl₁; omega
    have ht₂ : (w₂.take (p.eval x.length)).length = p.eval x.length := by
      rw [List.length_take]; simp only [NPCandidate.witnessLen] at hl₂; omega
    have htake : w₁.take (p.eval x.length) = w₂.take (p.eval x.length) :=
      hVuniq x _ _ ht₁ ht₂ hv₁ hv₂
    have hdrop : w₁.drop (p.eval x.length) = w₂.drop (p.eval x.length) := by
      have h1 : w₁.drop (p.eval x.length) =
          List.replicate (w₁.drop (p.eval x.length)).length false :=
        List.eq_replicate_iff.mpr ⟨rfl, hd₁⟩
      have h2 : w₂.drop (p.eval x.length) =
          List.replicate (w₂.drop (p.eval x.length)).length false :=
        List.eq_replicate_iff.mpr ⟨rfl, hd₂⟩
      rw [h1, h2, List.length_drop, List.length_drop, hl₁, hl₂]
    rw [← List.take_append_drop (p.eval x.length) w₁,
      ← List.take_append_drop (p.eval x.length) w₂, htake, hdrop]
  · simp only [NPCandidate.lang, NPCandidate.accepts, NPCandidate.witnessLen, Set.mem_ofPred_eq]
    rw [hVL x]
    simp only [encBits_apply]
    have hux : acceptCount V x (p.eval x.length) ≤ 1 := by simpa [encBits_apply] using huniq x
    constructor
    · rintro ⟨w, hw, hacc⟩
      obtain ⟨hv, _⟩ := (heval x w).mp hacc
      have hle := hab x.length
      have hpos : 0 < acceptCount V x (p.eval x.length) :=
        acceptCount_pos_iff.mpr ⟨w.take (p.eval x.length),
          by rw [List.length_take]; omega, hv⟩
      omega
    · intro hcnt
      have hpos : 0 < acceptCount V x (p.eval x.length) := by omega
      obtain ⟨w, hwl, hv⟩ := acceptCount_pos_iff.mp hpos
      let pad := a * (x.length + 1) ^ b - p.eval x.length
      refine ⟨w ++ List.replicate pad false, ?_, (heval x _).mpr ⟨?_, ?_⟩⟩
      · simp only [List.length_append, List.length_replicate, hwl, pad]
        have := hab x.length
        omega
      · rw [List.take_left' hwl]; exact hv
      · rw [List.drop_left' hwl]
        intro c hc
        exact List.eq_of_mem_replicate hc

theorem nonempty_oracleCandidate : Nonempty OracleCandidate := by
  obtain ⟨cand, _⟩ := exists_oracleCandidate_of_computableInPolyTimeWithOracle
    (ComputableInPolyTime.id'.computableInPolyTimeWithOracle ∅)
  exact ⟨cand⟩

theorem nonempty_npCandidate : Nonempty NPCandidate :=
  let ⟨c⟩ := nonempty_oracleCandidate
  ⟨(c, 0, 0)⟩

/-- Surjective enumeration of all `OracleCandidate`s. -/
noncomputable def enumOracleCandidate : ℕ → OracleCandidate :=
  have _ := nonempty_oracleCandidate
  (exists_surjective_nat OracleCandidate).choose

theorem enumOracleCandidate_surjective : Function.Surjective enumOracleCandidate := by
  have := nonempty_oracleCandidate
  exact (exists_surjective_nat OracleCandidate).choose_spec

/-- Surjective enumeration of all `NPCandidate`s. -/
noncomputable def enumNPCandidate : ℕ → NPCandidate :=
  have _ := nonempty_npCandidate
  (exists_surjective_nat NPCandidate).choose

theorem enumNPCandidate_surjective : Function.Surjective enumNPCandidate := by
  have := nonempty_npCandidate
  exact (exists_surjective_nat NPCandidate).choose_spec

/-! ### Bipartite non-edge double-counting lemma -/

/-- If `U` and `V` are finite sets and each `u ∈ U` forbids at most `d₁` elements of `V` while
each `v ∈ V` forbids at most `d₂` elements of `U`, with `|U| * d₁ + |V| * d₂ < |U| * |V|`, then
some pair `(u, v) ∈ U × V` avoids both forbidden sets. -/
theorem exists_pair_not_adjacent {α : Type*} (U V : Finset α)
    (E₁ E₂ : α → Finset α) {d₁ d₂ : ℕ}
    (hE₁ : ∀ u ∈ U, (E₁ u).card ≤ d₁) (hE₂ : ∀ v ∈ V, (E₂ v).card ≤ d₂)
    (hcard : U.card * d₁ + V.card * d₂ < U.card * V.card) :
    ∃ u ∈ U, ∃ v ∈ V, v ∉ E₁ u ∧ u ∉ E₂ v := by
  classical
  let bad₁ := (U ×ˢ V).filter fun p => p.2 ∈ E₁ p.1
  let bad₂ := (U ×ˢ V).filter fun p => p.1 ∈ E₂ p.2
  have hbad₁ : bad₁.card ≤ U.card * d₁ := by
    have hsub : bad₁ ⊆ U.biUnion (fun u => (E₁ u).map ⟨fun v => (u, v), fun _ _ h =>
        (Prod.mk.inj h).2⟩) := by
      intro p hp
      simp only [bad₁, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_biUnion]
      exact ⟨p.1, hp.1.1, Finset.mem_map.mpr ⟨p.2, hp.2, rfl⟩⟩
    calc bad₁.card
        ≤ (U.biUnion (fun u => (E₁ u).map ⟨fun v => (u, v), fun _ _ h =>
            (Prod.mk.inj h).2⟩)).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ U, ((E₁ u).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩).card :=
          Finset.card_biUnion_le
      _ = ∑ u ∈ U, (E₁ u).card := by simp
      _ ≤ ∑ _u ∈ U, d₁ := Finset.sum_le_sum hE₁
      _ = U.card * d₁ := by simp
  have hbad₂ : bad₂.card ≤ V.card * d₂ := by
    have hsub : bad₂ ⊆ V.biUnion (fun v => (E₂ v).map ⟨fun u => (u, v), fun _ _ h =>
        (Prod.mk.inj h).1⟩) := by
      intro p hp
      simp only [bad₂, Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_biUnion]
      exact ⟨p.2, hp.1.2, Finset.mem_map.mpr ⟨p.1, hp.2, rfl⟩⟩
    calc bad₂.card
        ≤ (V.biUnion (fun v => (E₂ v).map ⟨fun u => (u, v), fun _ _ h =>
            (Prod.mk.inj h).1⟩)).card := Finset.card_le_card hsub
      _ ≤ ∑ v ∈ V, ((E₂ v).map ⟨fun u => (u, v), fun _ _ h => (Prod.mk.inj h).1⟩).card :=
          Finset.card_biUnion_le
      _ = ∑ v ∈ V, (E₂ v).card := by simp
      _ ≤ ∑ _v ∈ V, d₂ := Finset.sum_le_sum hE₂
      _ = V.card * d₂ := by simp
  have hunion : (bad₁ ∪ bad₂).card < (U ×ˢ V).card := by
    rw [Finset.card_product]
    exact lt_of_le_of_lt (Finset.card_union_le bad₁ bad₂)
      (lt_of_le_of_lt (Nat.add_le_add hbad₁ hbad₂) hcard)
  have hdiff : ((U ×ˢ V) \ (bad₁ ∪ bad₂)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : U ×ˢ V ⊆ bad₁ ∪ bad₂ := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨⟨u, v⟩, huv⟩ := hdiff
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union, bad₁, bad₂,
    Finset.mem_filter, not_or] at huv
  exact ⟨u, huv.1.1, v, huv.1.2, fun h => huv.2.1 ⟨huv.1, h⟩, fun h => huv.2.2 ⟨huv.1, h⟩⟩

/-! ### Decoding framed word lists in polynomial time -/

/-- One decoding step for a framed list of bitstrings. -/
@[expose] def decodeFrameStep (state : List Bool × List (List Bool)) :
    List Bool × List (List Bool) :=
  if state.1.isEmpty then state else (dropFrame state.1, state.2 ++ [unframe state.1])

/-- Decode a framed list of bitstrings `encList encBits xs` in at most `w.length` steps. -/
@[expose] def decodeFrames (w : List Bool) : List (List Bool) :=
  (decodeFrameStep^[w.length] (w, [])).2

private lemma length_frame_unframe_add_dropFrame (w : List Bool) :
    (frame (unframe w)).length + (dropFrame w).length ≤ w.length + 1 := by
  match w with
  | [] => simp [unframe, dropFrame]
  | [false] => simp [unframe, dropFrame]
  | [true] => simp [unframe, dropFrame]
  | false :: v => simp [unframe, dropFrame]; omega
  | true :: b :: v =>
    have ih := length_frame_unframe_add_dropFrame v
    simp only [unframe, dropFrame, frame_cons, List.length_cons] at ih ⊢
    omega

private lemma decodeFrameStep_iterate_nil (n : ℕ) (acc : List (List Bool)) :
    decodeFrameStep^[n] ([], acc) = ([], acc) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, decodeFrameStep]; simp [ih]

private lemma decodeFrameStep_iterate_encList (n : ℕ) (xs acc : List (List Bool))
    (hn : xs.length ≤ n) :
    decodeFrameStep^[n] (encList encBits xs, acc) = ([], acc ++ xs) := by
  induction xs generalizing n acc with
  | nil =>
    simpa only [encList_nil, List.append_nil] using decodeFrameStep_iterate_nil n acc
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply]
      have hstep : decodeFrameStep (encList encBits (x :: xs), acc) =
          (encList encBits xs, acc ++ [x]) := by
        unfold decodeFrameStep
        simp [encList_cons, encBits_apply, frame_ne_nil, dropFrame_frame_append,
          unframe_frame_append]
      rw [hstep, ih n (acc ++ [x]) (by simp at hn; omega)]
      simp

theorem length_le_length_encList (xs : List (List Bool)) :
    xs.length ≤ (encList encBits xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_frame]
    omega

@[simp]
theorem decodeFrames_encList (xs : List (List Bool)) :
    decodeFrames (encList encBits xs) = xs := by
  unfold decodeFrames
  rw [decodeFrameStep_iterate_encList _ xs [] (length_le_length_encList xs)]
  simp

theorem length_lt_length_encList_of_mem {xs : List (List Bool)} {x : List Bool} (hx : x ∈ xs) :
    x.length < (encList encBits xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [encList_cons, List.length_append, length_frame, encBits_apply]
    rcases List.mem_cons.mp hx with rfl | hys
    · omega
    · have := ih hys; omega

theorem computableInPolyTime_decodeFrames :
    ComputableInPolyTime decodeFrames encBits (encList encBits) := by
  have hstep : ComputableInPolyTime decodeFrameStep
      (encPair encBits (encList encBits)) (encPair encBits (encList encBits)) := by
    unfold decodeFrameStep
    have hcond : ComputableInPolyTime (fun s : List Bool × List (List Bool) => s.1.isEmpty)
        (encPair encBits (encList encBits)) encBool := by fun_prop
    have helse : ComputableInPolyTime
        (fun s : List Bool × List (List Bool) => (dropFrame s.1, s.2 ++ [unframe s.1]))
        (encPair encBits (encList encBits)) (encPair encBits (encList encBits)) := by
      have h1 : ComputableInPolyTime (fun s : List Bool × List (List Bool) => dropFrame s.1)
          (encPair encBits (encList encBits)) encBits :=
        ComputableInPolyTime.dropFrame.comp (.fst _ _)
      have h2 : ComputableInPolyTime
          (fun s : List Bool × List (List Bool) => [unframe s.1])
          (encPair encBits (encList encBits)) (encList encBits) :=
        ComputableInPolyTime.cons' (ComputableInPolyTime.unframe.comp (.fst _ _)) (.const [])
      have h3 : ComputableInPolyTime
          (fun s : List Bool × List (List Bool) => s.2 ++ [unframe s.1])
          (encPair encBits (encList encBits)) (encList encBits) :=
        ComputableInPolyTime.listAppend' (ComputableInPolyTime.snd _ _) h2
      exact h1.prod h3
    exact ComputableInPolyTime.ite hcond .id' helse
  have hiter : ComputableInPolyTime
      (fun w : List Bool => decodeFrameStep^[w.length] (w, ([] : List (List Bool))))
      encBits (encPair encBits (encList encBits)) :=
    (ComputableInPolyTime.iterate_spec
      (count := List.length) (init := fun w => (w, ([] : List (List Bool))))
      (step := decodeFrameStep)
      (ComputableInPolyTime.length_bits)
      (ComputableInPolyTime.id'.prod (.const []))
      hstep
      (fun w i s => s.1.length + (encList encBits s.2).length ≤ w.length + i)
      (fun w => by simp)
      (fun w i s _ hinv => by
        unfold decodeFrameStep
        split_ifs with hemp
        · omega
        · have hle := length_frame_unframe_add_dropFrame s.1
          simp only [encList_append, encList_cons, encList_nil, List.append_nil,
            List.length_append, encBits_apply]
          omega)
      (size := fun w => 4 * w.length + 1)
      (PolyBounded.of_forall_le 4 1 fun w => by simp [encBits_apply])
      (fun w i s hi hinv => by
        simp only [length_encPair, encBits_apply]
        omega)).1
  exact (ComputableInPolyTime.snd encBits (encList encBits)).comp hiter

end Papers.lipics_stacs_2020_9
