module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Haider, Syed Asad Raza Kazmi, "An
   extended quantum process algebra (eQPAlg) approach for distributed quantum systems",
   arXiv:2001.04249, https://arxiv.org/abs/2001.04249. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Finset.Union
public import Mathlib.Basic.Real.Basic

/-!
# Syntax of eQPAlg and Specification / Program Characterizations

Formalizes Section 3.1 (The Quantum Process Algebra — eQPAlg, `main.tex:288-354`) of Haider &
Kazmi, *An Extended Quantum Process Algebra (eQPAlg) Approach For Distributed Quantum Systems*
(`arXiv:2001.04249`).

## Main definitions

- `VarType`, `VarDecl`, `ClassicalExpr`, `Gate1Op`, `Gate2Op`, `ObsOp`, `CommAction`, `Action`,
  `Process`, `ProcEnv`: full grammar of eQPAlg (`main.tex:290-332`).
- `SpecOp`, `SpecTerm`: syntactic specification grammar (`main.tex:336-346`).
- `Process.substVar`, `Process.freeQVars`, `Process.IsRecursionFree`: substitution and syntactic
  predicates used in the operational semantics of Section 5.
- `Specification`, `Specification.Implementable`, `Program`, `Program.Satisfies`: semantic
  specification and program definitions corresponding to Theorems 1 and 2 (`main.tex:349-354`).

## Main results

- `program_toSpecification_implementable`: every program defines an implementable specification
  (Theorem 2, `main.tex:352-354`).
- `implementable_iff_exists_program`: a specification is implementable iff it is satisfied by an
  executable program (Theorems 1–2, `main.tex:349-354`).
-/

public section

namespace Papers.arxiv_2001_04249

/-! ### Grammar of eQPAlg (`main.tex:289-346`) -/

/-- Variable sort in eQPAlg (`var_type`, `main.tex:324`): classical integer (`Nat`) or `Qubit`. -/
inductive VarType : Type where
  | classical
  | qubit
  deriving DecidableEq, Repr

/-- Variable declaration `variable : var_type` (`main.tex:324`). -/
@[ext]
structure VarDecl (Var : Type*) where
  /-- Declared variable identifier. -/
  var : Var
  /-- Declared variable type (`classical` or `qubit`). -/
  ty : VarType
  deriving DecidableEq, Repr

/-- Classical natural-number expressions for `gate ! exp` (`main.tex:306,551`). -/
inductive ClassicalExpr (Var : Type*) : Type _ where
  /-- Literal natural-number value `v ∈ ℕ`. -/
  | val (n : ℕ)
  /-- Classical variable reference. -/
  | var (x : Var)
  /-- Addition of classical expressions. -/
  | add (e₁ e₂ : ClassicalExpr Var)
  deriving DecidableEq, Repr

/-- Evaluate a classical expression in a partial classical valuation `f : Var → Option ℕ`. -/
def ClassicalExpr.eval {Var : Type*} (env : Var → Option ℕ) : ClassicalExpr Var → Option ℕ
  | .val n => some n
  | .var x => env x
  | .add e₁ e₂ =>
    match e₁.eval env, e₂.eval env with
    | some n₁, some n₂ => some (n₁ + n₂)
    | _, _ => none

@[simp] theorem ClassicalExpr.eval_val {Var : Type*} (env : Var → Option ℕ) (n : ℕ) :
    (ClassicalExpr.val n).eval env = some n := by rfl

@[simp] theorem ClassicalExpr.eval_var {Var : Type*} (env : Var → Option ℕ) (x : Var) :
    (ClassicalExpr.var x).eval env = env x := by rfl

/-- Substitute classical/quantum variable name `fromVar` by `toVar` inside a classical
expression. -/
def ClassicalExpr.substVar {Var : Type*} [DecidableEq Var] (fromVar toVar : Var) :
    ClassicalExpr Var → ClassicalExpr Var
  | .val n => .val n
  | .var x => .var (if x = fromVar then toVar else x)
  | .add e₁ e₂ => .add (e₁.substVar fromVar toVar) (e₂.substVar fromVar toVar)

/-- Single-qubit unitary operators supported in eQPAlg (`main.tex:200-264,627`). -/
inductive Gate1Op : Type where
  /-- Identity gate `I`. -/
  | id
  /-- Hadamard gate `H`. -/
  | hadamard
  /-- Pauli bit-flip gate `X`. -/
  | pauliX
  /-- Pauli `Y` gate. -/
  | pauliY
  /-- Pauli phase-flip gate `Z`. -/
  | pauliZ
  /-- Phase-shift gate `R_φ`. -/
  | phaseShift (φ : ℝ)

/-- Two-qubit unitary operators supported in eQPAlg (`main.tex:213-223,627`). -/
inductive Gate2Op : Type where
  /-- Controlled-NOT gate `CNOT`. -/
  | cnot
  deriving DecidableEq, Repr

/-- Measurement observables in eQPAlg (`main.tex:318`). -/
inductive ObsOp : Type where
  /-- Standard computational-basis observable (`|0⟩`, `|1⟩`). -/
  | compBasis
  deriving DecidableEq, Repr

/-- Communication actions (`com ::= gate!exp | gate!measure | gate?variable`, `main.tex:306`). -/
inductive CommAction (Gate Var : Type*) : Type _ where
  /-- Classical value output `g ! e`. -/
  | cOut (g : Gate) (e : ClassicalExpr Var)
  /-- Quantum variable output `g ! x` (`Q-OUT`, `main.tex:598`). -/
  | qOut (g : Gate) (x : Var)
  /-- Measurement-outcome output `g ! obs[vs]` (`main.tex:306`). -/
  | mOut (g : Gate) (obs : ObsOp) (vs : List Var)
  /-- Classical value input `g ? x` (`C-IN`, `main.tex:543`). -/
  | cIn (g : Gate) (x : Var)
  /-- Quantum variable input `g ? x` (`Q-IN1`/`Q-IN2`, `main.tex:567,576`). -/
  | qIn (g : Gate) (x : Var)
  deriving DecidableEq, Repr

/-- Atomic eQPAlg actions (`action ::= com | unit_transf | measure`, `main.tex:300-320`). -/
inductive Action (Gate Var : Type*) : Type _ where
  /-- Communication action. -/
  | com (c : CommAction Gate Var)
  /-- Single-qubit unitary transformation `U[x]`. -/
  | unit1 (u : Gate1Op) (x : Var)
  /-- Two-qubit unitary transformation `CNOT[x, z]`. -/
  | unit2 (u : Gate2Op) (x z : Var)
  /-- Classically controlled single-qubit unitary `U[c](x)` (applies `U` when classical variable
  `c` has value `1`, identity when `0`; used in `Q^{Bob}` at `main.tex:477`). -/
  | condUnit1 (ctrl : Var) (u : Gate1Op) (target : Var)
  /-- Quantum measurement `obs[x]` optionally storing the classical bit in `dst`. -/
  | measure (obs : ObsOp) (x : Var) (dst : Option Var)

/-- eQPAlg process terms (`main.tex:290-332`). -/
inductive Process (Gate Var ProcName : Type*) : Type _ where
  /-- Inaction `nil`. -/
  | nil
  /-- Successful termination `end`. -/
  | endProc
  /-- Action prefix `a.P`. -/
  | pref (a : Action Gate Var) (p : Process Gate Var ProcName)
  /-- Sequential composition `P ; Q`. -/
  | seq (p q : Process Gate Var ProcName)
  /-- Channel restriction `P \ {gate_list}`. -/
  | restrict (p : Process Gate Var ProcName) (gs : List Gate)
  /-- Local variable declaration block `[var_decl_list.P]`. -/
  | varBlock (decls : List (VarDecl Var)) (p : Process Gate Var ProcName)
  /-- Variable instantiation `P[var_list]`. -/
  | inst (p : Process Gate Var ProcName) (vs : List Var)
  /-- Parallel composition `P ∥ Q`. -/
  | par (p q : Process Gate Var ProcName)
  /-- Entangled / shared-variable parallel composition `P ∥_{vars} Q`. -/
  | entPar (p q : Process Gate Var ProcName) (vs : List Var)
  /-- Process definition invocation (`proc_def ::= process_name ->^{def} process`). -/
  | call (name : ProcName)

/-- Process-definition environment mapping process names to bodies (`main.tex:330`). -/
abbrev ProcEnv (Gate Var ProcName : Type*) :=
  ProcName → Option (Process Gate Var ProcName)

/-- Logical and resource operators of the eQPAlg specification language (`main.tex:342`). -/
inductive SpecOp : Type where
  | and
  | or
  | imp
  | plus
  | ge
  | assign
  | equiv
  deriving DecidableEq, Repr

/-- Syntactic specification tuple `Spec ::= (Var, Op, Eq, State)` (`main.tex:336-346`). -/
@[ext]
structure SpecTerm (Var Eq State : Type*) where
  /-- Classical or quantum variables referenced in the specification. -/
  vars : List Var
  /-- Primary specification operator (`∧`, `∨`, `⇒`, `+`, `≥`, `:=`, `≡`). -/
  op : SpecOp
  /-- Equation or expression component. -/
  eq : Eq
  /-- Quantum state component (in Dirac / Hilbert-space notation). -/
  state : State

/-! ### Substitution and Free Quantum Variables -/

section SyntacticOps

variable {Gate Var ProcName : Type*} [DecidableEq Var]

/-- Rename a variable `fromVar` to `toVar`. -/
def renameVar (fromVar toVar x : Var) : Var :=
  if x = fromVar then toVar else x

@[simp] theorem renameVar_self (fromVar toVar : Var) :
    renameVar fromVar toVar fromVar = toVar := by
  simp [renameVar]

@[simp] theorem renameVar_of_ne {fromVar toVar x : Var} (h : x ≠ fromVar) :
    renameVar fromVar toVar x = x := by
  simp [renameVar, h]

/-- Substitute quantum/classical variable `fromVar` with `toVar` inside an action. -/
def Action.substVar (fromVar toVar : Var) : Action Gate Var → Action Gate Var
  | .com (.cOut g e) => .com (.cOut g (e.substVar fromVar toVar))
  | .com (.qOut g x) => .com (.qOut g (renameVar fromVar toVar x))
  | .com (.mOut g obs vs) => .com (.mOut g obs (vs.map (renameVar fromVar toVar)))
  | .com (.cIn g x) => .com (.cIn g x)
  | .com (.qIn g x) => .com (.qIn g x)
  | .unit1 u x => .unit1 u (renameVar fromVar toVar x)
  | .unit2 u x z => .unit2 u (renameVar fromVar toVar x) (renameVar fromVar toVar z)
  | .condUnit1 c u x =>
    .condUnit1 (renameVar fromVar toVar c) u (renameVar fromVar toVar x)
  | .measure obs x dst => .measure obs (renameVar fromVar toVar x) dst

/-- Substitute `toVar` for free occurrences of `fromVar` in a process `P` (`P{toVar/fromVar}`). -/
def Process.substVar (fromVar toVar : Var) :
    Process Gate Var ProcName → Process Gate Var ProcName
  | .nil => .nil
  | .endProc => .endProc
  | .pref a p =>
    match a with
    | .com (.qIn g x) =>
      if x = fromVar then .pref (.com (.qIn g x)) p
      else .pref (.com (.qIn g x)) (p.substVar fromVar toVar)
    | .com (.cIn g x) =>
      if x = fromVar then .pref (.com (.cIn g x)) p
      else .pref (.com (.cIn g x)) (p.substVar fromVar toVar)
    | _ => .pref (a.substVar fromVar toVar) (p.substVar fromVar toVar)
  | .seq p q => .seq (p.substVar fromVar toVar) (q.substVar fromVar toVar)
  | .restrict p gs => .restrict (p.substVar fromVar toVar) gs
  | .varBlock decls p =>
    if decls.any (fun d => d.var == fromVar) then .varBlock decls p
    else .varBlock decls (p.substVar fromVar toVar)
  | .inst p vs => .inst (p.substVar fromVar toVar) (vs.map (renameVar fromVar toVar))
  | .par p q => .par (p.substVar fromVar toVar) (q.substVar fromVar toVar)
  | .entPar p q vs =>
    .entPar (p.substVar fromVar toVar) (q.substVar fromVar toVar)
      (vs.map (renameVar fromVar toVar))
  | .call name => .call name

/-- Free quantum variables occurring in an action (excluding binders). -/
def Action.freeQVars : Action Gate Var → Finset Var
  | .com (.cOut _ _) => ∅
  | .com (.qOut _ x) => {x}
  | .com (.mOut _ _ vs) => vs.toFinset
  | .com (.cIn _ _) => ∅
  | .com (.qIn _ _) => ∅
  | .unit1 _ x => {x}
  | .unit2 _ x z => {x, z}
  | .condUnit1 _ _ x => {x}
  | .measure _ x _ => {x}

/-- Free quantum variables of an eQPAlg process (`qv(P)`, used in `Q-IN2`, `main.tex:580`). -/
def Process.freeQVars : Process Gate Var ProcName → Finset Var
  | .nil => ∅
  | .endProc => ∅
  | .pref a p =>
    match a with
    | .com (.qIn _ x) => p.freeQVars.erase x
    | _ => a.freeQVars ∪ p.freeQVars
  | .seq p q => p.freeQVars ∪ q.freeQVars
  | .restrict p _ => p.freeQVars
  | .varBlock decls p => p.freeQVars \ (decls.map VarDecl.var).toFinset
  | .inst p vs => p.freeQVars ∪ vs.toFinset
  | .par p q => p.freeQVars ∪ q.freeQVars
  | .entPar p q vs => p.freeQVars ∪ q.freeQVars ∪ vs.toFinset
  | .call _ => ∅

/-- A process is recursion-free if it contains no `call` invocations. -/
inductive Process.IsRecursionFree : Process Gate Var ProcName → Prop where
  | nil : Process.IsRecursionFree .nil
  | endProc : Process.IsRecursionFree .endProc
  | pref {a : Action Gate Var} {p : Process Gate Var ProcName} :
      p.IsRecursionFree → Process.IsRecursionFree (.pref a p)
  | seq {p q : Process Gate Var ProcName} :
      p.IsRecursionFree → q.IsRecursionFree → Process.IsRecursionFree (.seq p q)
  | restrict {p : Process Gate Var ProcName} {gs : List Gate} :
      p.IsRecursionFree → Process.IsRecursionFree (.restrict p gs)
  | varBlock {decls : List (VarDecl Var)} {p : Process Gate Var ProcName} :
      p.IsRecursionFree → Process.IsRecursionFree (.varBlock decls p)
  | inst {p : Process Gate Var ProcName} {vs : List Var} :
      p.IsRecursionFree → Process.IsRecursionFree (.inst p vs)
  | par {p q : Process Gate Var ProcName} :
      p.IsRecursionFree → q.IsRecursionFree → Process.IsRecursionFree (.par p q)
  | entPar {p q : Process Gate Var ProcName} {vs : List Var} :
      p.IsRecursionFree → q.IsRecursionFree → Process.IsRecursionFree (.entPar p q vs)

@[simp] theorem Process.substVar_pref_unit1 (fromVar toVar x : Var) (u : Gate1Op)
    (p : Process Gate Var ProcName) :
    (Process.pref (.unit1 u x) p).substVar fromVar toVar =
      .pref (.unit1 u (renameVar fromVar toVar x)) (p.substVar fromVar toVar) := by rfl

@[simp] theorem Process.substVar_pref_unit2 (fromVar toVar x z : Var) (u : Gate2Op)
    (p : Process Gate Var ProcName) :
    (Process.pref (.unit2 u x z) p).substVar fromVar toVar =
      .pref (.unit2 u (renameVar fromVar toVar x) (renameVar fromVar toVar z))
        (p.substVar fromVar toVar) := by rfl

@[simp] theorem Process.freeQVars_nil :
    (Process.nil : Process Gate Var ProcName).freeQVars = ∅ := by rfl

@[simp] theorem Process.freeQVars_pref_qIn (g : Gate) (x : Var)
    (p : Process Gate Var ProcName) :
    (Process.pref (.com (.qIn g x)) p).freeQVars = p.freeQVars.erase x := by rfl

@[simp] theorem Process.freeQVars_pref_unit1 (u : Gate1Op) (x : Var)
    (p : Process Gate Var ProcName) :
    (Process.pref (.unit1 u x) p).freeQVars = {x} ∪ p.freeQVars := by rfl

@[simp] theorem Process.freeQVars_pref_unit2 (u : Gate2Op) (x z : Var)
    (p : Process Gate Var ProcName) :
    (Process.pref (.unit2 u x z) p).freeQVars = {x, z} ∪ p.freeQVars := by rfl

/-- Substituting a variable preserves recursion-freeness. -/
theorem Process.IsRecursionFree.substVar {p : Process Gate Var ProcName}
    (hp : p.IsRecursionFree) (fromVar toVar : Var) :
    (p.substVar fromVar toVar).IsRecursionFree := by
  induction hp with
  | nil => exact .nil
  | endProc => exact .endProc
  | @pref a p hp ih =>
    cases a with
    | com c =>
      cases c with
      | qIn g x =>
        simp only [Process.substVar]
        split_ifs
        · exact .pref hp
        · exact .pref ih
      | cIn g x =>
        simp only [Process.substVar]
        split_ifs
        · exact .pref hp
        · exact .pref ih
      | cOut _ _ | qOut _ _ | mOut _ _ _ => exact .pref ih
    | unit1 _ _ | unit2 _ _ _ | condUnit1 _ _ _ | measure _ _ _ => exact .pref ih
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | restrict _ ih => exact .restrict ih
  | @varBlock decls p hp ih =>
    simp only [Process.substVar]
    split_ifs
    · exact .varBlock hp
    · exact .varBlock ih
  | inst _ ih => exact .inst ih
  | par _ _ ihp ihq => exact .par ihp ihq
  | entPar _ _ ihp ihq => exact .entPar ihp ihq

end SyntacticOps

/-! ### Specifications and Programs (Theorems 1 & 2, `main.tex:349-354`) -/

/-- A mathematical specification relating input states to permissible output states
(Theorem 1, `main.tex:349-351`). -/
@[ext]
structure Specification (S : Type*) where
  /-- Input-output relation `rel s s'` asserting that `s'` is an admissible output for input `s`. -/
  rel : S → S → Prop

/-- A specification is implementable iff at least one output state exists for every input state
(Theorem 1, `main.tex:350`). -/
def Specification.Implementable {S : Type*} (spec : Specification S) : Prop :=
  ∀ s : S, ∃ s' : S, spec.rel s s'

/-- Conjunction of two specifications (`∧`, `main.tex:350`). -/
def Specification.conj {S : Type*} (spec₁ spec₂ : Specification S) : Specification S where
  rel s s' := spec₁.rel s s' ∧ spec₂.rel s s'

/-- Disjunction of two specifications (`∨`, `main.tex:350`). -/
def Specification.disj {S : Type*} (spec₁ spec₂ : Specification S) : Specification S where
  rel s s' := spec₁.rel s s' ∨ spec₂.rel s s'

/-- Refinement (`spec₁` implies `spec₂`): every input-output pair permitted by `spec₁` is permitted
by `spec₂` (`⇒`, `main.tex:350`). -/
def Specification.Refines {S : Type*} (spec₁ spec₂ : Specification S) : Prop :=
  ∀ s s', spec₁.rel s s' → spec₂.rel s s'

/-- An executable program mapping each input state to an output state
(Theorem 2, `main.tex:352-354`). -/
@[ext]
structure Program (S : Type*) where
  /-- State-transition semantics of the program. -/
  run : S → S

/-- The graph specification induced by a program (`s ↦ prog.run s`). -/
def Program.toSpecification {S : Type*} (prog : Program S) : Specification S where
  rel s s' := prog.run s = s'

/-- A program satisfies (implements) a specification if its output is admissible on every input. -/
def Program.Satisfies {S : Type*} (prog : Program S) (spec : Specification S) : Prop :=
  ∀ s : S, spec.rel s (prog.run s)

/-- Characterization of `Program.Satisfies`. -/
theorem Program.satisfies_iff {S : Type*} (prog : Program S) (spec : Specification S) :
    prog.Satisfies spec ↔ ∀ s : S, spec.rel s (prog.run s) := by rfl

/-- Theorem 2 (`main.tex:352-354`): every program induces an implementable specification. -/
theorem program_toSpecification_implementable {S : Type*} (prog : Program S) :
    prog.toSpecification.Implementable :=
  fun s => ⟨prog.run s, rfl⟩

/-- A program satisfies `spec` iff its induced specification refines `spec`. -/
theorem program_satisfies_iff_refines {S : Type*} (prog : Program S) (spec : Specification S) :
    prog.Satisfies spec ↔ prog.toSpecification.Refines spec := by
  constructor
  · intro h s s' hs'
    rw [← hs']
    exact h s
  · intro h s
    exact h s (prog.run s) rfl

/-- Theorems 1 & 2 (`main.tex:349-354`): a specification is implementable iff there exists a
program satisfying it. -/
theorem implementable_iff_exists_program {S : Type*} (spec : Specification S) :
    spec.Implementable ↔ ∃ prog : Program S, prog.Satisfies spec := by
  constructor
  · intro h
    classical
    exact ⟨⟨fun s => (h s).choose⟩, fun s => (h s).choose_spec⟩
  · rintro ⟨prog, hprog⟩ s
    exact ⟨prog.run s, hprog s⟩

/-- If `spec₁` refines `spec₂` and `spec₁` is implementable, then `spec₂` is implementable. -/
theorem Specification.Implementable.of_refines {S : Type*} {spec₁ spec₂ : Specification S}
    (himp : spec₁.Implementable) (href : spec₁.Refines spec₂) : spec₂.Implementable :=
  fun s => let ⟨s', hs'⟩ := himp s; ⟨s', href s s' hs'⟩

end Papers.arxiv_2001_04249
