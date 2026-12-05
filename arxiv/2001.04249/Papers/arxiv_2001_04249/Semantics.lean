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

public import Cslib.Foundations.Semantics.LTS.Basic
public import Cslib.Foundations.Semantics.LTS.HasTau
public import Papers.arxiv_2001_04249.QuantumPrelims
public import Papers.arxiv_2001_04249.Syntax
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operational Semantics of eQPAlg and Communication Meta-Theorems

Formalizes Section 5.1–5.3 (Improved Transition Rules for Modelling Communication,
`main.tex:533-623`) of Haider & Kazmi, *An Extended Quantum Process Algebra (eQPAlg) Approach For
Distributed Quantum Systems* (`arXiv:2001.04249`), as a `Cslib.LTS` with `Cslib.HasTau`.

## Main definitions

- `Gate1Op.toMatrix`, `Gate2Op.toMatrix`: unitary matrix semantics of eQPAlg gates.
- `QuantumContext`: runtime context `C = ⟨s, q = ρ, f⟩` (`main.tex:546,570,601`).
- `Config`, `Label`: process-context configurations and transition labels (with `Cslib.HasTau`).
- `Tr`, `eqpalgLTS`: structural operational semantics implementing `C-IN`, `C-OUT`, `C-COM`,
  `Q-IN1`, `Q-IN2`, `Q-OUT`, `Q-COM`, unitary operations, projective measurement, parallel
  interleaving, sequential composition, restriction, and process calls.
- `NaiveEntangledTr`, `naiveEntangledLTS`: the unrestricted entangled-input rule discussed in
  `main.tex:582-593`.
- `QuantumContext.oldQOut`: the legacy Lalire partial-trace output context (`main.tex:606-612`).

## Main results

- `cCom_preserves_quantum_state`: classical communication leaves the quantum register and density
  operator unchanged while propagating the classical store update (`main.tex:540-563`).
- `strictCCom_blocked_when_env_differs`: Formalization Note witness showing that literal
  unchanged-context `C-COM` (`main.tex:559-560`) blocks communication whenever `f(x) ≠ some v`.
- `qIn1_deterministicStateLabel`, `qIn2_deterministicStateLabel`, `qOut_deterministicStateLabel`:
  the improved quantum communication prefix rules are deterministic for every fixed label.
- `eqpalgLTS_imageFinite`: every recursion-free eQPAlg configuration has finite transition image
  for every label.
- `naiveEntangledLTS_not_imageFinite`: the naive entangled-input rule fails `Cslib.LTS.ImageFinite`
  (`main.tex:592`).
- `oldQOut_bell_maximally_mixed` vs `qOut_preserves_context`: old partial-trace `Q-OUT` collapses
  a shared Bell pair to the maximally mixed state `(1/2) I`, whereas improved `Q-OUT` preserves
  the entangled context (`main.tex:604-615`).
-/

public section

namespace Papers.arxiv_2001_04249

open Matrix Finset Cslib Cslib.Quantum Cslib.Quantum.Gate
open scoped Kronecker

/-! ### Unitary Semantics of Syntactic Gates -/

/-- Unitary `2 × 2` matrix interpretation of a single-qubit eQPAlg gate. -/
noncomputable def Gate1Op.toMatrix : Gate1Op → Matrix Bool Bool ℂ
  | .id => 1
  | .hadamard => hadamardMatrix
  | .pauliX => Cslib.Quantum.pauliX
  | .pauliY => Papers.arxiv_2001_04249.pauliY
  | .pauliZ => Cslib.Quantum.pauliZ
  | .phaseShift φ => phaseShiftMatrix φ

/-- Unitary `4 × 4` matrix interpretation of a two-qubit eQPAlg gate. -/
noncomputable def Gate2Op.toMatrix : Gate2Op → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | .cnot => cnotMatrix

@[simp] theorem Gate1Op.toMatrix_id : Gate1Op.id.toMatrix = 1 := by rfl
@[simp] theorem Gate1Op.toMatrix_hadamard : Gate1Op.hadamard.toMatrix = hadamardMatrix := by rfl
@[simp] theorem Gate1Op.toMatrix_pauliX : Gate1Op.pauliX.toMatrix = Cslib.Quantum.pauliX := by rfl
@[simp] theorem Gate1Op.toMatrix_pauliY :
    Gate1Op.pauliY.toMatrix = Papers.arxiv_2001_04249.pauliY := by rfl
@[simp] theorem Gate1Op.toMatrix_pauliZ : Gate1Op.pauliZ.toMatrix = Cslib.Quantum.pauliZ := by rfl
@[simp] theorem Gate1Op.toMatrix_phaseShift (φ : ℝ) :
    (Gate1Op.phaseShift φ).toMatrix = phaseShiftMatrix φ := by rfl
@[simp] theorem Gate2Op.toMatrix_cnot : Gate2Op.cnot.toMatrix = cnotMatrix := by rfl

/-- Every single-qubit eQPAlg gate denotes a unitary matrix. -/
theorem Gate1Op.toMatrix_mem_unitaryGroup (u : Gate1Op) :
    u.toMatrix ∈ unitaryGroup Bool ℂ := by
  cases u with
  | id => exact one_mem _
  | hadamard => exact hadamardMatrix_mem_unitaryGroup
  | pauliX => exact pauliX_mem_unitaryGroup
  | pauliY => exact pauliY_mem_unitaryGroup
  | pauliZ => exact pauliZ_mem_unitaryGroup
  | phaseShift φ => exact phaseShiftMatrix_mem_unitaryGroup φ

/-- Every two-qubit eQPAlg gate denotes a unitary matrix. -/
theorem Gate2Op.toMatrix_mem_unitaryGroup (u : Gate2Op) :
    u.toMatrix ∈ unitaryGroup (Bool × Bool) ℂ := by
  cases u with
  | cnot => exact cnotMatrix_mem_unitaryGroup

/-! ### Runtime Quantum Context `C = ⟨s, q = ρ, f⟩` (`main.tex:546,570,601`) -/

/-- Runtime context `C = ⟨s, q = ρ, f⟩` pairing declared variables `declVars`, active quantum
variables `qvars ⊆ declVars`, a valid density matrix `state ∈ D(H_q)`, and classical valuation
`classicalEnv : Var → Option ℕ`. -/
structure QuantumContext (Var : Type*) [DecidableEq Var] where
  /-- Declared variables `Var(s)`. -/
  declVars : Finset Var
  /-- Active quantum register variables `q`. -/
  qvars : Finset Var
  /-- Every active quantum variable is declared. -/
  qvars_subset : qvars ⊆ declVars
  /-- Joint density matrix `ρ ∈ D(H_q)`. -/
  state : Matrix (qvars → Bool) (qvars → Bool) ℂ
  /-- Density-matrix invariant (`PosSemidef` and `trace = 1`). -/
  isDensity : IsDensityMatrix state
  /-- Classical environment `f` mapping classical variables to values in `ℕ`. -/
  classicalEnv : Var → Option ℕ

section ContextOps

variable {Var : Type*} [DecidableEq Var]

/-- Update the classical valuation `f ↦ f ∪ {x ↦ v}` while leaving `s, q, ρ` unchanged
(`C-IN`, `main.tex:547`). -/
@[expose] def QuantumContext.updateClassical (C : QuantumContext Var) (x : Var) (v : ℕ) :
    QuantumContext Var where
  declVars := C.declVars
  qvars := C.qvars
  qvars_subset := C.qvars_subset
  state := C.state
  isDensity := C.isDensity
  classicalEnv := Function.update C.classicalEnv x (some v)

/-- Adjoin a fresh qubit `v ∉ C.qvars` with density matrix `σ ∈ D(H_2)` (`Q-IN1`,
`main.tex:571`). -/
@[expose] def QuantumContext.adjoin (C : QuantumContext Var) {v : Var} (hv : v ∉ C.qvars)
    (σ : Matrix Bool Bool ℂ) (hσ : IsDensityMatrix σ) : QuantumContext Var where
  declVars := insert v C.declVars
  qvars := insert v C.qvars
  qvars_subset := Finset.insert_subset_insert v C.qvars_subset
  state := adjoinQubit hv C.state σ
  isDensity := isDensityMatrix_adjoinQubit hv C.isDensity hσ
  classicalEnv := C.classicalEnv

/-- Apply a single-qubit unitary gate `u` on qubit `x ∈ C.qvars`. -/
@[expose] noncomputable def QuantumContext.applyU1 (C : QuantumContext Var) {x : Var}
    (hx : x ∈ C.qvars) (u : Gate1Op) : QuantumContext Var where
  declVars := C.declVars
  qvars := C.qvars
  qvars_subset := C.qvars_subset
  state := applyGate1 hx u.toMatrix * C.state * (applyGate1 hx u.toMatrix)ᴴ
  isDensity := C.isDensity.conj_unitary (applyGate1_mem_unitaryGroup hx u.toMatrix_mem_unitaryGroup)
  classicalEnv := C.classicalEnv

/-- Apply a two-qubit unitary gate `u` on distinct qubits `x, z ∈ C.qvars`. -/
@[expose] noncomputable def QuantumContext.applyU2 (C : QuantumContext Var) {x z : Var}
    (hx : x ∈ C.qvars) (hz : z ∈ C.qvars) (hxz : x ≠ z) (u : Gate2Op) : QuantumContext Var where
  declVars := C.declVars
  qvars := C.qvars
  qvars_subset := C.qvars_subset
  state := applyGate2 hx hz hxz u.toMatrix * C.state * (applyGate2 hx hz hxz u.toMatrix)ᴴ
  isDensity :=
    C.isDensity.conj_unitary (applyGate2_mem_unitaryGroup hx hz hxz u.toMatrix_mem_unitaryGroup)
  classicalEnv := C.classicalEnv

/-- Projectively measure qubit `x ∈ C.qvars` with outcome `b : Bool` of positive probability,
optionally recording `0`/`1` into classical variable `dst`. -/
@[expose] noncomputable def QuantumContext.measureQubit (C : QuantumContext Var) {x : Var}
    (hx : x ∈ C.qvars) (b : Bool) (hpos : 0 < measureQubitProb hx C.state b)
    (dst : Option Var) : QuantumContext Var where
  declVars := C.declVars
  qvars := C.qvars
  qvars_subset := C.qvars_subset
  state := projectQubit hx C.state b
  isDensity := isDensityMatrix_projectQubit hx C.isDensity b hpos
  classicalEnv :=
    match dst with
    | none => C.classicalEnv
    | some c => Function.update C.classicalEnv c (some (if b then 1 else 0))

/-- Legacy Lalire `Q-OUT` context update (`main.tex:610`): removes `x` from `s` and `q` and takes
the partial trace over `x`. -/
@[expose] def QuantumContext.oldQOut (C : QuantumContext Var) {x : Var} (hx : x ∈ C.qvars) :
    QuantumContext Var where
  declVars := C.declVars.erase x
  qvars := C.qvars.erase x
  qvars_subset := Finset.erase_subset_erase x C.qvars_subset
  state := traceOutQubit hx C.state
  isDensity := isDensityMatrix_traceOutQubit hx C.isDensity
  classicalEnv := C.classicalEnv

@[simp] theorem QuantumContext.updateClassical_qvars (C : QuantumContext Var) (x : Var) (v : ℕ) :
    (C.updateClassical x v).qvars = C.qvars := by rfl

@[simp] theorem QuantumContext.updateClassical_classicalEnv (C : QuantumContext Var)
    (x : Var) (v : ℕ) :
    (C.updateClassical x v).classicalEnv = Function.update C.classicalEnv x (some v) := by rfl

@[simp] theorem QuantumContext.applyU1_qvars (C : QuantumContext Var) {x : Var} (hx : x ∈ C.qvars)
    (u : Gate1Op) : (C.applyU1 hx u).qvars = C.qvars := by rfl

@[simp] theorem QuantumContext.applyU1_state (C : QuantumContext Var) {x : Var} (hx : x ∈ C.qvars)
    (u : Gate1Op) :
    (C.applyU1 hx u).state = applyGate1 hx u.toMatrix * C.state * (applyGate1 hx u.toMatrix)ᴴ := by
  rfl

@[simp] theorem QuantumContext.applyU2_qvars (C : QuantumContext Var) {x z : Var}
    (hx : x ∈ C.qvars) (hz : z ∈ C.qvars) (hxz : x ≠ z) (u : Gate2Op) :
    (C.applyU2 hx hz hxz u).qvars = C.qvars := by rfl

@[simp] theorem QuantumContext.applyU2_state (C : QuantumContext Var) {x z : Var}
    (hx : x ∈ C.qvars) (hz : z ∈ C.qvars) (hxz : x ≠ z) (u : Gate2Op) :
    (C.applyU2 hx hz hxz u).state =
      applyGate2 hx hz hxz u.toMatrix * C.state * (applyGate2 hx hz hxz u.toMatrix)ᴴ := by rfl

@[simp] theorem QuantumContext.measureQubit_qvars (C : QuantumContext Var) {x : Var}
    (hx : x ∈ C.qvars) (b : Bool) (hpos : 0 < measureQubitProb hx C.state b) (dst : Option Var) :
    (C.measureQubit hx b hpos dst).qvars = C.qvars := by rfl

@[simp] theorem QuantumContext.measureQubit_state (C : QuantumContext Var) {x : Var}
    (hx : x ∈ C.qvars) (b : Bool) (hpos : 0 < measureQubitProb hx C.state b) (dst : Option Var) :
    (C.measureQubit hx b hpos dst).state = projectQubit hx C.state b := by rfl

@[simp] theorem QuantumContext.measureQubit_classicalEnv_some (C : QuantumContext Var) {x : Var}
    (hx : x ∈ C.qvars) (b : Bool) (hpos : 0 < measureQubitProb hx C.state b) (c : Var) :
    (C.measureQubit hx b hpos (some c)).classicalEnv =
      Function.update C.classicalEnv c (some (if b then 1 else 0)) := by rfl

@[simp] theorem QuantumContext.measureQubit_classicalEnv_none (C : QuantumContext Var) {x : Var}
    (hx : x ∈ C.qvars) (b : Bool) (hpos : 0 < measureQubitProb hx C.state b) :
    (C.measureQubit hx b hpos none).classicalEnv = C.classicalEnv := by rfl

@[simp] theorem QuantumContext.oldQOut_qvars (C : QuantumContext Var) {x : Var} (hx : x ∈ C.qvars) :
    (C.oldQOut hx).qvars = C.qvars.erase x := by rfl

@[simp] theorem QuantumContext.oldQOut_state (C : QuantumContext Var) {x : Var} (hx : x ∈ C.qvars) :
    (C.oldQOut hx).state = traceOutQubit hx C.state := by rfl

end ContextOps

/-! ### Configurations, Labels, and Operational Semantics (`Cslib.LTS`) -/

/-- A runtime configuration `P \ C` pairing an eQPAlg process `proc` with quantum/classical
context `ctx`. -/
@[ext]
structure Config (Gate Var ProcName : Type*) [DecidableEq Var] where
  /-- Current process term. -/
  proc : Process Gate Var ProcName
  /-- Current quantum and classical context. -/
  ctx : QuantumContext Var

/-- Transition labels of the eQPAlg labelled transition system (`main.tex:540-623`). -/
inductive Label (Gate Var : Type*) : Type _ where
  /-- Silent internal synchronization `τ`. -/
  | tau
  /-- Classical input `g?v` (`C-IN`). -/
  | cIn (g : Gate) (v : ℕ)
  /-- Classical output `g!v` (`C-OUT`). -/
  | cOut (g : Gate) (v : ℕ)
  /-- Fresh external quantum input `g?v:σ` (`Q-IN1`). -/
  | qInFresh (g : Gate) (v : Var) (σ : Matrix Bool Bool ℂ)
  /-- Shared in-context quantum input `g?v` (`Q-IN2`). -/
  | qInShared (g : Gate) (v : Var)
  /-- Quantum output `g!x` (`Q-OUT`). -/
  | qOut (g : Gate) (x : Var)
  /-- Single-qubit unitary action `U[x]`. -/
  | unitary1 (u : Gate1Op) (x : Var)
  /-- Two-qubit unitary action `CNOT[x, z]`. -/
  | unitary2 (u : Gate2Op) (x z : Var)
  /-- Computational-basis measurement outcome `b` at qubit `x`. -/
  | measure (x : Var) (b : Bool)

/-- `Cslib.HasTau` instance registering `Label.tau` as the silent action `τ`. -/
instance instHasTauLabel {Gate Var : Type*} : HasTau (Label Gate Var) where
  τ := .tau

/-- Channel accessed by a communication label, or `none` for silent/local quantum actions. -/
def Label.channel {Gate Var : Type*} : Label Gate Var → Option Gate
  | .tau => none
  | .cIn g _ => some g
  | .cOut g _ => some g
  | .qInFresh g _ _ => some g
  | .qInShared g _ => some g
  | .qOut g _ => some g
  | .unitary1 _ _ => none
  | .unitary2 _ _ _ => none
  | .measure _ _ => none

@[simp] theorem Label.channel_tau {Gate Var : Type*} :
    (Label.tau : Label Gate Var).channel = none := by rfl

@[simp] theorem Label.channel_unitary1 {Gate Var : Type*} (u : Gate1Op) (x : Var) :
    (Label.unitary1 u x : Label Gate Var).channel = none := by rfl

@[simp] theorem Label.channel_unitary2 {Gate Var : Type*} (u : Gate2Op) (x z : Var) :
    (Label.unitary2 u x z : Label Gate Var).channel = none := by rfl

@[simp] theorem Label.channel_measure {Gate Var : Type*} (x : Var) (b : Bool) :
    (Label.measure x b : Label Gate Var).channel = none := by rfl

/-- Structural operational semantics of eQPAlg (`main.tex:540-623`). -/
inductive Tr {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) :
    Config Gate Var ProcName → Label Gate Var → Config Gate Var ProcName → Prop where
  /-- Classical input `C-IN` (`main.tex:542-549`): updates `f ↦ f ∪ {x ↦ v}` for `v ∈ ℕ`. -/
  | cIn {g : Gate} {x : Var} {v : ℕ} {p : Process Gate Var ProcName} {C : QuantumContext Var} :
      x ∈ C.declVars → x ∉ C.qvars →
      Tr defs ⟨.pref (.com (.cIn g x)) p, C⟩ (.cIn g v) ⟨p, C.updateClassical x v⟩
  /-- Classical output `C-OUT` (`main.tex:550-556`): emits evaluated natural number `v` without
  changing context `C`. -/
  | cOut {g : Gate} {e : ClassicalExpr Var} {v : ℕ} {p : Process Gate Var ProcName}
      {C : QuantumContext Var} :
      e.eval C.classicalEnv = some v →
      Tr defs ⟨.pref (.com (.cOut g e)) p, C⟩ (.cOut g v) ⟨p, C⟩
  /-- Classical synchronization `C-COM` (left receives, right sends, `main.tex:557-563`):
  propagates the receiver's classical-store update while keeping the quantum state unchanged. -/
  | cComL {g : Gate} {v : ℕ} {p p' q q' : Process Gate Var ProcName}
      {C C' : QuantumContext Var} :
      Tr defs ⟨p, C⟩ (.cIn g v) ⟨p', C'⟩ →
      Tr defs ⟨q, C⟩ (.cOut g v) ⟨q', C⟩ →
      Tr defs ⟨.par p q, C⟩ .tau ⟨.par p' q', C'⟩
  /-- Classical synchronization `C-COM` (left sends, right receives, `main.tex:557-563`). -/
  | cComR {g : Gate} {v : ℕ} {p p' q q' : Process Gate Var ProcName}
      {C C' : QuantumContext Var} :
      Tr defs ⟨p, C⟩ (.cOut g v) ⟨p', C⟩ →
      Tr defs ⟨q, C⟩ (.cIn g v) ⟨q', C'⟩ →
      Tr defs ⟨.par p q, C⟩ .tau ⟨.par p' q', C'⟩
  /-- Fresh quantum input `Q-IN1` (`main.tex:566-574`): adjoins fresh qubit `v ∉ q` in product
  state `ρ ⊗ σ` and substitutes `v` for `x` in `p`. -/
  | qIn1 {g : Gate} {x v : Var} {σ : Matrix Bool Bool ℂ} {p : Process Gate Var ProcName}
      {C : QuantumContext Var} :
      x ∈ C.declVars → (hv : v ∉ C.qvars) → (hσ : IsDensityMatrix σ) →
      Tr defs ⟨.pref (.com (.qIn g x)) p, C⟩ (.qInFresh g v σ) ⟨p.substVar x v, C.adjoin hv σ hσ⟩
  /-- Shared in-context quantum input `Q-IN2` (`main.tex:575-581`): references qubit `v ∈ q` not
  free in `g?x.p` without modifying context `C`. -/
  | qIn2 {g : Gate} {x v : Var} {p : Process Gate Var ProcName} {C : QuantumContext Var} :
      x ∈ C.declVars → v ∈ C.qvars →
      v ∉ (Process.pref (.com (.qIn g x)) p).freeQVars →
      Tr defs ⟨.pref (.com (.qIn g x)) p, C⟩ (.qInShared g v) ⟨p.substVar x v, C⟩
  /-- Improved quantum output `Q-OUT` (`main.tex:597-603`): outputs qubit reference `x ∈ q` while
  retaining `x` and all its entanglement correlations in context `C`. -/
  | qOut {g : Gate} {x : Var} {p : Process Gate Var ProcName} {C : QuantumContext Var} :
      x ∈ C.declVars → x ∈ C.qvars →
      Tr defs ⟨.pref (.com (.qOut g x)) p, C⟩ (.qOut g x) ⟨p, C⟩
  /-- Quantum synchronization `Q-COM` (left receives, right sends, `main.tex:616-623`): passes
  qubit reference `v` within shared context `C`, leaving `C` untouched. -/
  | qComL {g : Gate} {v : Var} {p p' q q' : Process Gate Var ProcName} {C : QuantumContext Var} :
      Tr defs ⟨p, C⟩ (.qInShared g v) ⟨p', C⟩ →
      Tr defs ⟨q, C⟩ (.qOut g v) ⟨q', C⟩ →
      Tr defs ⟨.par p q, C⟩ .tau ⟨.par p' q', C⟩
  /-- Quantum synchronization `Q-COM` (left sends, right receives, `main.tex:616-623`). -/
  | qComR {g : Gate} {v : Var} {p p' q q' : Process Gate Var ProcName} {C : QuantumContext Var} :
      Tr defs ⟨p, C⟩ (.qOut g v) ⟨p', C⟩ →
      Tr defs ⟨q, C⟩ (.qInShared g v) ⟨q', C⟩ →
      Tr defs ⟨.par p q, C⟩ .tau ⟨.par p' q', C⟩
  /-- Single-qubit unitary execution `U[x]`. -/
  | unit1 {u : Gate1Op} {x : Var} {p : Process Gate Var ProcName} {C : QuantumContext Var} :
      (hx : x ∈ C.qvars) →
      Tr defs ⟨.pref (.unit1 u x) p, C⟩ (.unitary1 u x) ⟨p, C.applyU1 hx u⟩
  /-- Two-qubit unitary execution `CNOT[x, z]`. -/
  | unit2 {u : Gate2Op} {x z : Var} {p : Process Gate Var ProcName} {C : QuantumContext Var} :
      (hx : x ∈ C.qvars) → (hz : z ∈ C.qvars) → (hxz : x ≠ z) →
      Tr defs ⟨.pref (.unit2 u x z) p, C⟩ (.unitary2 u x z) ⟨p, C.applyU2 hx hz hxz u⟩
  /-- Classically controlled single-qubit unitary when control bit is `0` (applies identity). -/
  | condUnit1Zero {c x : Var} {u : Gate1Op} {p : Process Gate Var ProcName}
      {C : QuantumContext Var} :
      C.classicalEnv c = some 0 → (hx : x ∈ C.qvars) →
      Tr defs ⟨.pref (.condUnit1 c u x) p, C⟩ (.unitary1 .id x) ⟨p, C.applyU1 hx .id⟩
  /-- Classically controlled single-qubit unitary when control bit is `1` (applies `u`). -/
  | condUnit1One {c x : Var} {u : Gate1Op} {p : Process Gate Var ProcName}
      {C : QuantumContext Var} :
      C.classicalEnv c = some 1 → (hx : x ∈ C.qvars) →
      Tr defs ⟨.pref (.condUnit1 c u x) p, C⟩ (.unitary1 u x) ⟨p, C.applyU1 hx u⟩
  /-- Projective computational-basis measurement on qubit `x ∈ C.qvars`. -/
  | measure {x : Var} {dst : Option Var} {b : Bool} {p : Process Gate Var ProcName}
      {C : QuantumContext Var} :
      (hx : x ∈ C.qvars) → (hpos : 0 < measureQubitProb hx C.state b) →
      Tr defs ⟨.pref (.measure .compBasis x dst) p, C⟩ (.measure x b)
        ⟨p, C.measureQubit hx b hpos dst⟩
  /-- Left parallel interleaving. -/
  | parL {p p' q : Process Gate Var ProcName} {C C' : QuantumContext Var} {μ : Label Gate Var} :
      Tr defs ⟨p, C⟩ μ ⟨p', C'⟩ →
      Tr defs ⟨.par p q, C⟩ μ ⟨.par p' q, C'⟩
  /-- Right parallel interleaving. -/
  | parR {p q q' : Process Gate Var ProcName} {C C' : QuantumContext Var} {μ : Label Gate Var} :
      Tr defs ⟨q, C⟩ μ ⟨q', C'⟩ →
      Tr defs ⟨.par p q, C⟩ μ ⟨.par p q', C'⟩
  /-- Channel restriction `P \ gs`: permits any transition whose label does not communicate on
  a restricted channel in `gs`. -/
  | restrict {p p' : Process Gate Var ProcName} {gs : List Gate} {C C' : QuantumContext Var}
      {μ : Label Gate Var} :
      Tr defs ⟨p, C⟩ μ ⟨p', C'⟩ → (∀ g, μ.channel = some g → g ∉ gs) →
      Tr defs ⟨.restrict p gs, C⟩ μ ⟨.restrict p' gs, C'⟩
  /-- Sequential composition step on the left operand. -/
  | seqStep {p p' q : Process Gate Var ProcName} {C C' : QuantumContext Var} {μ : Label Gate Var} :
      Tr defs ⟨p, C⟩ μ ⟨p', C'⟩ →
      Tr defs ⟨.seq p q, C⟩ μ ⟨.seq p' q, C'⟩
  /-- Sequential composition continuation after `end`. -/
  | seqEnd {q q' : Process Gate Var ProcName} {C C' : QuantumContext Var} {μ : Label Gate Var} :
      Tr defs ⟨q, C⟩ μ ⟨q', C'⟩ →
      Tr defs ⟨.seq .endProc q, C⟩ μ ⟨q', C'⟩
  /-- Process definition unfolding (`proc_def`). -/
  | call {name : ProcName} {p : Process Gate Var ProcName} {C : QuantumContext Var}
      {μ : Label Gate Var} {cfg' : Config Gate Var ProcName} :
      defs name = some p → Tr defs ⟨p, C⟩ μ cfg' →
      Tr defs ⟨.call name, C⟩ μ cfg'

/-- The `Cslib.LTS` of eQPAlg induced by `Tr defs`. -/
@[expose] def eqpalgLTS {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) :
    LTS (Config Gate Var ProcName) (Label Gate Var) :=
  ⟨Tr defs⟩

/-! ### Classical Communication Context Invariance & Formalization Note (`main.tex:540-563`) -/

/-- Any classical input transition (`C-IN`, possibly under parallel/restriction/sequence/call)
preserves the quantum register `qvars` and quantum density matrix `state` (`main.tex:563`). -/
theorem cIn_preserves_quantum_state {Gate Var ProcName : Type*} [DecidableEq Var]
    {defs : ProcEnv Gate Var ProcName} {cfg cfg' : Config Gate Var ProcName}
    {g : Gate} {v : ℕ} (h : (eqpalgLTS defs).Tr cfg (.cIn g v) cfg') :
    cfg'.ctx.declVars = cfg.ctx.declVars ∧
      ∃ hq : cfg'.ctx.qvars = cfg.ctx.qvars,
        hq ▸ cfg'.ctx.state = cfg.ctx.state := by
  generalize hμ : Label.cIn g v = μ at h
  induction h with
  | cIn => exact ⟨rfl, rfl, rfl⟩
  | parL _ ih | parR _ ih | restrict _ _ ih | seqStep _ ih | seqEnd _ ih | call _ _ ih =>
    exact ih hμ
  | _ => cases hμ

/-- Classical communication synchronization `C-COM` preserves the quantum register and density
matrix while propagating the receiver's classical valuation update (`main.tex:557-563`). -/
theorem cCom_preserves_quantum_state {Gate Var ProcName : Type*} [DecidableEq Var]
    {defs : ProcEnv Gate Var ProcName} {p p' q q' : Process Gate Var ProcName}
    {C C' : QuantumContext Var} {g : Gate} {v : ℕ}
    (hin : (eqpalgLTS defs).Tr ⟨p, C⟩ (.cIn g v) ⟨p', C'⟩)
    (_hout : (eqpalgLTS defs).Tr ⟨q, C⟩ (.cOut g v) ⟨q', C⟩) :
    (eqpalgLTS defs).Tr ⟨.par p q, C⟩ .tau ⟨.par p' q', C'⟩ ∧
      C'.declVars = C.declVars ∧
      ∃ hq : C'.qvars = C.qvars, hq ▸ C'.state = C.state :=
  ⟨Tr.cComL hin _hout, cIn_preserves_quantum_state hin⟩

/-- Literal unchanged-context `C-COM` rule as written in `main.tex:559-560`, requiring `C' = C`
in the input premise as well as the output premise. -/
def StrictCComStep {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName)
    (p q p' q' : Process Gate Var ProcName) (C : QuantumContext Var) : Prop :=
  ∃ g v, (eqpalgLTS defs).Tr ⟨p, C⟩ (.cIn g v) ⟨p', C⟩ ∧
    (eqpalgLTS defs).Tr ⟨q, C⟩ (.cOut g v) ⟨q', C⟩

/-- Formalization Note witness (`main.tex:547` vs `main.tex:559-560`): because `C-IN` updates `f`
to `f ∪ {x ↦ v}`, the literal unchanged-context `C-COM` rule cannot fire between `g?x.P'` and
`g!v.Q'` whenever `f(x) ≠ some v`. -/
theorem strictCCom_blocked_when_env_differs {Gate Var ProcName : Type*} [DecidableEq Var]
    (defs : ProcEnv Gate Var ProcName) (g : Gate) (x : Var) (v : ℕ)
    (p' q' : Process Gate Var ProcName) (C : QuantumContext Var)
    (hdiff : C.classicalEnv x ≠ some v) :
    ¬ StrictCComStep defs (.pref (.com (.cIn g x)) p') (.pref (.com (.cOut g (.val v))) q')
      p' q' C := by
  rintro ⟨g', v', hin, hout⟩
  cases hout with
  | cOut hev =>
    simp only [ClassicalExpr.eval_val, Option.some.injEq] at hev
    subst hev
    generalize hcfg : (Config.mk p' C) = cfg' at hin
    cases hin with
    | cIn _ _ =>
      have hCeq : C.updateClassical x v = C := congrArg Config.ctx hcfg.symm
      have hf := congrArg (fun C1 : QuantumContext Var => C1.classicalEnv x) hCeq
      simp [QuantumContext.updateClassical] at hf
      exact hdiff hf.symm

/-! ### Determinism and Image-Finiteness of Improved Rules (`main.tex:566-623`) -/

section DeterminismAndImageFinite

variable {Gate Var ProcName : Type*} [DecidableEq Var]

/-- `Q-IN1` and `Q-IN2` input prefixes are deterministic for every fixed transition label. -/
theorem qIn_deterministicStateLabel (defs : ProcEnv Gate Var ProcName)
    (g : Gate) (x : Var) (p : Process Gate Var ProcName) (C : QuantumContext Var)
    (μ : Label Gate Var) :
    (eqpalgLTS defs).DeterministicStateLabel ⟨.pref (.com (.qIn g x)) p, C⟩ μ := by
  intro s₁ s₂ h₁ h₂
  cases h₁ <;> cases h₂ <;> rfl

/-- `Q-OUT` prefixes are deterministic for every fixed transition label. -/
theorem qOut_deterministicStateLabel (defs : ProcEnv Gate Var ProcName)
    (g : Gate) (x : Var) (p : Process Gate Var ProcName) (C : QuantumContext Var)
    (μ : Label Gate Var) :
    (eqpalgLTS defs).DeterministicStateLabel ⟨.pref (.com (.qOut g x)) p, C⟩ μ := by
  intro s₁ s₂ h₁ h₂
  cases h₁; cases h₂; rfl

/-- `C-IN` prefixes are deterministic for every fixed transition label. -/
theorem cIn_deterministicStateLabel (defs : ProcEnv Gate Var ProcName)
    (g : Gate) (x : Var) (p : Process Gate Var ProcName) (C : QuantumContext Var)
    (μ : Label Gate Var) :
    (eqpalgLTS defs).DeterministicStateLabel ⟨.pref (.com (.cIn g x)) p, C⟩ μ := by
  intro s₁ s₂ h₁ h₂
  cases h₁; cases h₂; rfl

/-- `C-OUT` prefixes are deterministic for every fixed transition label. -/
theorem cOut_deterministicStateLabel (defs : ProcEnv Gate Var ProcName)
    (g : Gate) (e : ClassicalExpr Var) (p : Process Gate Var ProcName) (C : QuantumContext Var)
    (μ : Label Gate Var) :
    (eqpalgLTS defs).DeterministicStateLabel ⟨.pref (.com (.cOut g e)) p, C⟩ μ := by
  intro s₁ s₂ h₁ h₂
  cases h₁; cases h₂; rfl

private theorem finite_cOut_transitions (defs : ProcEnv Gate Var ProcName)
    (p : Process Gate Var ProcName) (hp : p.IsRecursionFree) (C : QuantumContext Var) :
    Set.Finite { t : (Gate × ℕ) × Config Gate Var ProcName |
      Tr defs ⟨p, C⟩ (.cOut t.1.1 t.1.2) t.2 } := by
  induction hp with
  | nil | endProc | varBlock _ | inst _ | entPar _ _ =>
    refine Set.finite_empty.subset ?_
    rintro ⟨⟨g, v⟩, cfg'⟩ h
    cases h
  | @pref a p' _ =>
    cases a with
    | com c =>
      cases c with
      | cOut g e =>
        cases hev : e.eval C.classicalEnv with
        | none =>
          refine Set.finite_empty.subset ?_
          rintro ⟨⟨g', v⟩, cfg'⟩ h
          cases h with
          | cOut h' => rw [hev] at h'; cases h'
        | some v0 =>
          refine (Set.finite_singleton ((g, v0), ⟨p', C⟩)).subset ?_
          rintro ⟨⟨g', v⟩, cfg'⟩ h
          cases h with
          | cOut h' =>
            rw [hev] at h'
            injection h' with hv
            subst hv
            rfl
      | qOut _ _ | mOut _ _ _ | cIn _ _ | qIn _ _ =>
        refine Set.finite_empty.subset ?_
        rintro ⟨⟨g, v⟩, cfg'⟩ h; cases h
    | unit1 _ _ | unit2 _ _ _ | condUnit1 _ _ _ | measure _ _ _ =>
      refine Set.finite_empty.subset ?_
      rintro ⟨⟨g, v⟩, cfg'⟩ h; cases h
  | @restrict p' gs _ ih =>
    refine ih.image (fun t => (t.1, ⟨.restrict t.2.proc gs, t.2.ctx⟩)) |>.subset ?_
    rintro ⟨⟨g, v⟩, cfg'⟩ h
    cases h with
    | restrict hsub _ => exact ⟨((g, v), ⟨_, _⟩), hsub, rfl⟩
  | @seq p₁ p₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁.image (fun t => (t.1, Config.mk (.seq t.2.proc p₂) t.2.ctx))
    refine (h1.union ih₂).subset ?_
    rintro ⟨⟨g, v⟩, cfg'⟩ h
    cases h with
    | seqStep hsub => exact Or.inl ⟨((g, v), Config.mk _ _), hsub, rfl⟩
    | seqEnd hsub => exact Or.inr hsub
  | @par p₁ p₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁.image (fun t => (t.1, Config.mk (.par t.2.proc p₂) t.2.ctx))
    have h2 := ih₂.image (fun t => (t.1, Config.mk (.par p₁ t.2.proc) t.2.ctx))
    refine (h1.union h2).subset ?_
    rintro ⟨⟨g, v⟩, cfg'⟩ h
    cases h with
    | parL hsub => exact Or.inl ⟨((g, v), Config.mk _ _), hsub, rfl⟩
    | parR hsub => exact Or.inr ⟨((g, v), Config.mk _ _), hsub, rfl⟩

private theorem finite_qOut_transitions (defs : ProcEnv Gate Var ProcName)
    (p : Process Gate Var ProcName) (hp : p.IsRecursionFree) (C : QuantumContext Var) :
    Set.Finite { t : (Gate × Var) × Config Gate Var ProcName |
      Tr defs ⟨p, C⟩ (.qOut t.1.1 t.1.2) t.2 } := by
  induction hp with
  | nil | endProc | varBlock _ | inst _ | entPar _ _ =>
    refine Set.finite_empty.subset ?_
    rintro ⟨⟨g, x⟩, cfg'⟩ h; cases h
  | @pref a p' _ =>
    cases a with
    | com c =>
      cases c with
      | qOut g x =>
        refine (Set.finite_singleton ((g, x), ⟨p', C⟩)).subset ?_
        rintro ⟨⟨g', x'⟩, cfg'⟩ h
        cases h
        rfl
      | cOut _ _ | mOut _ _ _ | cIn _ _ | qIn _ _ =>
        refine Set.finite_empty.subset ?_
        rintro ⟨⟨g, x⟩, cfg'⟩ h; cases h
    | unit1 _ _ | unit2 _ _ _ | condUnit1 _ _ _ | measure _ _ _ =>
      refine Set.finite_empty.subset ?_
      rintro ⟨⟨g, x⟩, cfg'⟩ h; cases h
  | @restrict p' gs _ ih =>
    refine ih.image (fun t => (t.1, ⟨.restrict t.2.proc gs, t.2.ctx⟩)) |>.subset ?_
    rintro ⟨⟨g, x⟩, cfg'⟩ h
    cases h with
    | restrict hsub _ => exact ⟨((g, x), ⟨_, _⟩), hsub, rfl⟩
  | @seq p₁ p₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁.image (fun t => (t.1, Config.mk (.seq t.2.proc p₂) t.2.ctx))
    refine (h1.union ih₂).subset ?_
    rintro ⟨⟨g, x⟩, cfg'⟩ h
    cases h with
    | seqStep hsub => exact Or.inl ⟨((g, x), Config.mk _ _), hsub, rfl⟩
    | seqEnd hsub => exact Or.inr hsub
  | @par p₁ p₂ _ _ ih₁ ih₂ =>
    have h1 := ih₁.image (fun t => (t.1, Config.mk (.par t.2.proc p₂) t.2.ctx))
    have h2 := ih₂.image (fun t => (t.1, Config.mk (.par p₁ t.2.proc) t.2.ctx))
    refine (h1.union h2).subset ?_
    rintro ⟨⟨g, x⟩, cfg'⟩ h
    cases h with
    | parL hsub => exact Or.inl ⟨((g, x), Config.mk _ _), hsub, rfl⟩
    | parR hsub => exact Or.inr ⟨((g, x), Config.mk _ _), hsub, rfl⟩

/-- Every recursion-free eQPAlg configuration has a finite set of `μ`-derivatives for every
label `μ` (image-finiteness of the improved communication rules, contrasting with
`naiveEntangledLTS_not_imageFinite` at `main.tex:592-596`). -/
theorem eqpalgLTS_image_finite_of_recursionFree (defs : ProcEnv Gate Var ProcName)
    (cfg : Config Gate Var ProcName) (hfree : cfg.proc.IsRecursionFree) (μ : Label Gate Var) :
    Finite ((eqpalgLTS defs).image cfg μ) := by
  rcases cfg with ⟨p, C⟩
  dsimp only at hfree
  change Set.Finite { cfg' | Tr defs ⟨p, C⟩ μ cfg' }
  induction hfree generalizing μ with
  | nil | endProc | varBlock _ | inst _ | entPar _ _ =>
    refine Set.finite_empty.subset ?_
    intro cfg' h; cases h
  | @pref a p' _ =>
    have hsub : Set.Subsingleton { cfg' | Tr defs ⟨.pref a p', C⟩ μ cfg' } := by
      intro s₁ h₁ s₂ h₂
      cases h₁ <;> cases h₂ <;> rfl
    exact hsub.finite
  | @restrict p' gs _ ih =>
    refine (ih μ).image (fun cfg' => Config.mk (.restrict cfg'.proc gs) cfg'.ctx) |>.subset ?_
    intro cfg' h
    cases h with
    | restrict hsub _ => exact ⟨Config.mk _ _, hsub, rfl⟩
  | @seq p₁ p₂ _ _ ih₁ ih₂ =>
    have h1 := (ih₁ μ).image (fun cfg' => Config.mk (.seq cfg'.proc p₂) cfg'.ctx)
    refine (h1.union (ih₂ μ)).subset ?_
    intro cfg' h
    cases h with
    | seqStep hsub => exact Or.inl ⟨Config.mk _ _, hsub, rfl⟩
    | seqEnd hsub => exact Or.inr hsub
  | @par p₁ p₂ hp₁ hp₂ ih₁ ih₂ =>
    have hL := (ih₁ μ).image (fun cfg' => Config.mk (.par cfg'.proc p₂) cfg'.ctx)
    have hR := (ih₂ μ).image (fun cfg' => Config.mk (.par p₁ cfg'.proc) cfg'.ctx)
    have hCL : Set.Finite
        (⋃ t ∈ { t : (Gate × ℕ) × Config Gate Var ProcName |
          Tr defs ⟨p₂, C⟩ (.cOut t.1.1 t.1.2) t.2 },
          (fun s : Config Gate Var ProcName => Config.mk (.par s.proc t.2.proc) s.ctx) ''
            { s | Tr defs ⟨p₁, C⟩ (.cIn t.1.1 t.1.2) s }) :=
      (finite_cOut_transitions defs p₂ hp₂ C).biUnion fun t _ =>
        (ih₁ (.cIn t.1.1 t.1.2)).image _
    have hCR : Set.Finite
        (⋃ t ∈ { t : (Gate × ℕ) × Config Gate Var ProcName |
          Tr defs ⟨p₁, C⟩ (.cOut t.1.1 t.1.2) t.2 },
          (fun s : Config Gate Var ProcName => Config.mk (.par t.2.proc s.proc) s.ctx) ''
            { s | Tr defs ⟨p₂, C⟩ (.cIn t.1.1 t.1.2) s }) :=
      (finite_cOut_transitions defs p₁ hp₁ C).biUnion fun t _ =>
        (ih₂ (.cIn t.1.1 t.1.2)).image _
    have hQL : Set.Finite
        (⋃ t ∈ { t : (Gate × Var) × Config Gate Var ProcName |
          Tr defs ⟨p₂, C⟩ (.qOut t.1.1 t.1.2) t.2 },
          (fun s : Config Gate Var ProcName => Config.mk (.par s.proc t.2.proc) s.ctx) ''
            { s | Tr defs ⟨p₁, C⟩ (.qInShared t.1.1 t.1.2) s }) :=
      (finite_qOut_transitions defs p₂ hp₂ C).biUnion fun t _ =>
        (ih₁ (.qInShared t.1.1 t.1.2)).image _
    have hQR : Set.Finite
        (⋃ t ∈ { t : (Gate × Var) × Config Gate Var ProcName |
          Tr defs ⟨p₁, C⟩ (.qOut t.1.1 t.1.2) t.2 },
          (fun s : Config Gate Var ProcName => Config.mk (.par t.2.proc s.proc) s.ctx) ''
            { s | Tr defs ⟨p₂, C⟩ (.qInShared t.1.1 t.1.2) s }) :=
      (finite_qOut_transitions defs p₁ hp₁ C).biUnion fun t _ =>
        (ih₂ (.qInShared t.1.1 t.1.2)).image _
    refine ((((hL.union hR).union (hCL.union hCR)).union (hQL.union hQR))).subset ?_
    intro cfg' h
    cases h with
    | parL hsub => exact Or.inl (Or.inl (Or.inl ⟨Config.mk _ _, hsub, rfl⟩))
    | parR hsub => exact Or.inl (Or.inl (Or.inr ⟨Config.mk _ _, hsub, rfl⟩))
    | cComL hin hout =>
      rename_i g v p₁' p₂' C'
      refine Or.inl (Or.inr (Or.inl ?_))
      exact Set.mem_biUnion (x := ((g, v), Config.mk p₂' C)) hout ⟨Config.mk p₁' C', hin, rfl⟩
    | cComR hout hin =>
      rename_i g v p₁' p₂' C'
      refine Or.inl (Or.inr (Or.inr ?_))
      exact Set.mem_biUnion (x := ((g, v), Config.mk p₁' C)) hout ⟨Config.mk p₂' C', hin, rfl⟩
    | qComL hin hout =>
      rename_i g v p₁' p₂'
      refine Or.inr (Or.inl ?_)
      exact Set.mem_biUnion (x := ((g, v), Config.mk p₂' C)) hout ⟨Config.mk p₁' C, hin, rfl⟩
    | qComR hout hin =>
      rename_i g v p₁' p₂'
      refine Or.inr (Or.inr ?_)
      exact Set.mem_biUnion (x := ((g, v), Config.mk p₁' C)) hout ⟨Config.mk p₂' C, hin, rfl⟩

/-- The restriction of `eqpalgLTS` to recursion-free processes is `Cslib.LTS.ImageFinite`. -/
theorem eqpalgLTS_imageFinite (defs : ProcEnv Gate Var ProcName) :
    ({ Tr := fun (s₁ : { c : Config Gate Var ProcName // c.proc.IsRecursionFree })
        μ (s₂ : { c : Config Gate Var ProcName // c.proc.IsRecursionFree }) =>
        (eqpalgLTS defs).Tr s₁.1 μ s₂.1 } :
      LTS { c : Config Gate Var ProcName // c.proc.IsRecursionFree } (Label Gate Var)).ImageFinite
    := by
  intro s μ
  have hfin : Set.Finite ((eqpalgLTS defs).image s.1 μ) :=
    eqpalgLTS_image_finite_of_recursionFree defs s.1 s.2 μ
  have hinj :
      Function.Injective
        (fun (t : { c : Config Gate Var ProcName // c.proc.IsRecursionFree }) => t.1) :=
    Subtype.val_injective
  exact Set.Finite.preimage hinj.injOn hfin

end DeterminismAndImageFinite

/-! ### Non-Image-Finiteness of the Naive Entangled Input Rule (`main.tex:582-593`) -/

/-- The unrestricted entangled-input transition relation discussed in `main.tex:582-593`, where
receiving `g?v:ρ'` permits any joint density matrix `σ` whose marginals are `Tr_q(σ) = ρ'` and
`Tr_v(σ) = ρ`. -/
inductive NaiveEntangledTr {Gate Var ProcName : Type*} [DecidableEq Var] :
    Config Gate Var ProcName → Label Gate Var → Config Gate Var ProcName → Prop where
  | qInEntangled {g : Gate} {x v : Var} {p : Process Gate Var ProcName}
      {C : QuantumContext Var} {ρ' : Matrix Bool Bool ℂ}
      (hx : x ∈ C.declVars) (hv : v ∉ C.qvars)
      (σ : Matrix (↑(insert v C.qvars) → Bool) (↑(insert v C.qvars) → Bool) ℂ)
      (hσ : IsDensityMatrix σ)
      (hTrQ : partialTraceLeft (σ.reindex (insertQubitEquiv hv) (insertQubitEquiv hv)) = ρ')
      (hTrV : partialTraceRight (σ.reindex (insertQubitEquiv hv) (insertQubitEquiv hv)) = C.state) :
      NaiveEntangledTr ⟨.pref (.com (.qIn g x)) p, C⟩ (.qInFresh g v ρ')
        ⟨p.substVar x v,
          { declVars := insert v C.declVars
            qvars := insert v C.qvars
            qvars_subset := Finset.insert_subset_insert v C.qvars_subset
            state := σ
            isDensity := hσ
            classicalEnv := C.classicalEnv }⟩

/-- The `Cslib.LTS` induced by `NaiveEntangledTr`. -/
def naiveEntangledLTS {Gate Var ProcName : Type*} [DecidableEq Var] :
    LTS (Config Gate Var ProcName) (Label Gate Var) :=
  ⟨NaiveEntangledTr⟩

private noncomputable def unitPhase (n : ℕ) : ℂ :=
  (((n + 1 : ℝ) : ℂ) + Complex.I) / ((‖((n + 1 : ℝ) : ℂ) + Complex.I‖ : ℝ) : ℂ)

private theorem unitPhase_norm (n : ℕ) : ‖unitPhase n‖ = 1 := by
  have hne : (((n + 1 : ℝ) : ℂ) + Complex.I) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  rw [unitPhase, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hne)]

private theorem unitPhase_injective : Function.Injective unitPhase := by
  intro m n h
  have hpos : ∀ k : ℕ, 0 < ‖((k + 1 : ℝ) : ℂ) + Complex.I‖ := fun k => by
    apply norm_pos_iff.mpr
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [unitPhase, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    add_zero, zero_add] at hre him
  have hnorm : ‖((m + 1 : ℝ) : ℂ) + Complex.I‖ = ‖((n + 1 : ℝ) : ℂ) + Complex.I‖ := by
    have hm := (hpos m).ne'
    have hn := (hpos n).ne'
    field_simp [hm, hn] at him
    linarith
  rw [hnorm] at hre
  have hmn : (m : ℝ) + 1 = (n : ℝ) + 1 :=
    mul_right_cancel₀ (inv_ne_zero (hpos n).ne') (by simpa [div_eq_mul_inv] using hre)
  exact Nat.cast_injective (add_right_cancel hmn)

private noncomputable def phaseBell (n : ℕ) : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (false, false) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    | (true, true) => unitPhase n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    | _ => 0

private theorem norm_phaseBell (n : ℕ) : ‖phaseBell n‖ = 1 := by
  have hsq : ‖phaseBell n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp [phaseBell, unitPhase_norm, Complex.norm_real]
    norm_num
  nlinarith [norm_nonneg (phaseBell n)]

private theorem partialTraceLeft_phaseBell (n : ℕ) :
    partialTraceLeft (pureState (phaseBell n)) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hunit : unitPhase n * star (unitPhase n) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unitPhase_norm]
    norm_num
  ext a b
  cases a <;> cases b <;>
    simp only [partialTraceLeft_apply, pureState_apply, phaseBell, Matrix.smul_apply,
      Matrix.one_apply, Fintype.sum_bool, smul_eq_mul]
  · simp [hsq]
  · simp
  · simp
  · simp only [zero_mul, add_zero, ↓reduceIte, mul_one, star_mul']
    calc unitPhase n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (star (unitPhase n) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = (unitPhase n * star (unitPhase n)) *
            (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) := by
          simp only [Complex.ofReal_inv, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
      _ = (2 : ℂ)⁻¹ := by rw [hunit, hsq, one_mul]

private theorem partialTraceRight_phaseBell (n : ℕ) :
    partialTraceRight (pureState (phaseBell n)) = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hunit : unitPhase n * star (unitPhase n) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, unitPhase_norm]
    norm_num
  ext a b
  cases a <;> cases b <;>
    simp only [partialTraceRight_apply, pureState_apply, phaseBell, Matrix.smul_apply,
      Matrix.one_apply, Fintype.sum_bool, smul_eq_mul]
  · simp [hsq]
  · simp
  · simp
  · simp only [zero_mul, add_zero, ↓reduceIte, mul_one, star_mul']
    calc unitPhase n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (star (unitPhase n) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))
        = (unitPhase n * star (unitPhase n)) *
            (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) := by
          simp only [Complex.ofReal_inv, star_inv₀, Complex.star_def, Complex.conj_ofReal]
          ring
      _ = (2 : ℂ)⁻¹ := by rw [hunit, hsq, one_mul]

private theorem phaseBell_pureState_injective :
    Function.Injective (fun n : ℕ => pureState (phaseBell n)) := by
  intro m n h
  have hent := congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) ℂ =>
    M (true, true) (false, false)) h
  simp only [pureState_apply, phaseBell, Complex.ofReal_inv, star_inv₀, Complex.star_def,
    Complex.conj_ofReal] at hent
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hent' : unitPhase m * (2 : ℂ)⁻¹ = unitPhase n * (2 : ℂ)⁻¹ := by
    calc unitPhase m * (2 : ℂ)⁻¹
        = unitPhase m * ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ := by
          rw [mul_assoc, hsq]
      _ = unitPhase n * ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ := hent
      _ = unitPhase n * (2 : ℂ)⁻¹ := by rw [mul_assoc, hsq]
  exact unitPhase_injective (mul_right_cancel₀ (by norm_num) hent')

private theorem isDensityMatrix_maximallyMixed :
    IsDensityMatrix ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) := by
  have h := (isDensityMatrix_pureState norm_bell).partialTraceLeft
  rwa [bell_eq_maxEntangled, partialTraceLeft_pureState_maxEntangled, Fintype.card_bool,
    Nat.cast_ofNat] at h

/-- Theorem (`main.tex:592`): the naive entangled quantum input rule is **not** image-finite —
for fixed channel `g`, distinct qubits `x ≠ v`, and maximally mixed states `ρ = ρ' = (1/2) I`,
infinitely many distinct bipartite density matrices `|ψ_n⟩⟨ψ_n|` (`n : ℕ`) satisfy
`Tr_q(σ) = ρ'` and `Tr_v(σ) = ρ`. -/
theorem naiveEntangledLTS_not_imageFinite {Gate Var ProcName : Type*} [DecidableEq Var]
    (g : Gate) {x v : Var} (hxv : x ≠ v) :
    ¬ (naiveEntangledLTS (Gate := Gate) (Var := Var) (ProcName := ProcName)).ImageFinite := by
  intro hIF
  let e1 : (↑({x} : Finset Var) → Bool) ≃ Bool :=
    { toFun := fun f => f ⟨x, Finset.mem_singleton_self x⟩
      invFun := fun b _ => b
      left_inv := fun f => by
        funext ⟨w, hw⟩
        have hwx : w = x := Finset.mem_singleton.mp hw
        subst hwx; rfl
      right_inv := fun _ => rfl }
  let ρ0 : Matrix (↑({x} : Finset Var) → Bool) (↑({x} : Finset Var) → Bool) ℂ :=
    ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)).reindex e1.symm e1.symm
  let C0 : QuantumContext Var :=
    { declVars := {x}
      qvars := {x}
      qvars_subset := Finset.Subset.refl _
      state := ρ0
      isDensity := isDensityMatrix_reindex e1.symm isDensityMatrix_maximallyMixed
      classicalEnv := fun _ => none }
  have hx : x ∈ C0.declVars := Finset.mem_singleton_self x
  have hv : v ∉ C0.qvars := by simp [C0, hxv.symm]
  let eProd : (↑(insert v C0.qvars) → Bool) ≃ Bool × Bool :=
    (insertQubitEquiv hv).trans (Equiv.prodCongr e1 (Equiv.refl Bool))
  let σOf : ℕ → Matrix (↑(insert v C0.qvars) → Bool) (↑(insert v C0.qvars) → Bool) ℂ :=
    fun n => (pureState (phaseBell n)).reindex eProd.symm eProd.symm
  have hmem : ∀ n : ℕ,
      (⟨Process.nil.substVar x v,
          { declVars := insert v C0.declVars
            qvars := insert v C0.qvars
            qvars_subset := Finset.insert_subset_insert v C0.qvars_subset
            state := σOf n
            isDensity := isDensityMatrix_reindex eProd.symm
              (isDensityMatrix_pureState (norm_phaseBell n))
            classicalEnv := C0.classicalEnv }⟩ : Config Gate Var ProcName) ∈
        (naiveEntangledLTS (Gate := Gate) (Var := Var) (ProcName := ProcName)).image
          ⟨.pref (.com (.qIn g x)) .nil, C0⟩
          (.qInFresh g v ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))) := by
    intro n
    refine NaiveEntangledTr.qInEntangled hx hv (σOf n)
      (isDensityMatrix_reindex eProd.symm (isDensityMatrix_pureState (norm_phaseBell n))) ?_ ?_
    · ext a b
      rw [← partialTraceLeft_phaseBell n]
      simp only [σOf, partialTraceLeft_apply, reindex_apply, submatrix_apply, eProd,
        Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply]
      exact Equiv.sum_comp e1 (fun i => pureState (phaseBell n) (i, a) (i, b))
    · ext f₁ f₂
      simp only [σOf, C0, ρ0, partialTraceRight_apply, reindex_apply, submatrix_apply, eProd,
        Equiv.trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.prodCongr_apply,
        Prod.map_apply, Equiv.refl_apply]
      have hpr := congrFun (congrFun (partialTraceRight_phaseBell n) (e1 f₁)) (e1 f₂)
      simpa [partialTraceRight_apply] using hpr
  let fMap : ℕ →
      (naiveEntangledLTS (Gate := Gate) (Var := Var) (ProcName := ProcName)).image
        ⟨.pref (.com (.qIn g x)) .nil, C0⟩
        (.qInFresh g v ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ))) :=
    fun n => ⟨_, hmem n⟩
  have hinj : Function.Injective fMap := by
    intro m n hmn
    have hval : (fMap m).1.ctx = (fMap n).1.ctx := congrArg (fun z => z.1.ctx) hmn
    have hst_heq : HEq (fMap m).1.ctx.state (fMap n).1.ctx.state := by rw [hval]
    have hst : σOf m = σOf n := eq_of_heq hst_heq
    have hpure : pureState (phaseBell m) = pureState (phaseBell n) := by
      have h1 := congrArg (fun M => M.reindex eProd eProd) hst
      simpa [σOf] using h1
    exact phaseBell_pureState_injective hpure
  have hfin := hIF ⟨.pref (.com (.qIn g x)) .nil, C0⟩
    (.qInFresh g v ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)))
  have hinf : Infinite ((naiveEntangledLTS (Gate := Gate) (Var := Var) (ProcName := ProcName)).image
      ⟨.pref (.com (.qIn g x)) .nil, C0⟩
      (.qInFresh g v ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)))) :=
    Infinite.of_injective fMap hinj
  exact not_finite_iff_infinite.mpr hinf hfin

/-! ### Legacy Partial-Trace `Q-OUT` vs Improved `Q-OUT` (`main.tex:597-615`) -/

/-- On a 2-qubit register `{x, z}` (`x ≠ z`) holding the entangled Bell state `|Φ⁺⟩⟨Φ⁺|`, the
legacy partial-trace `Q-OUT` rule (`main.tex:606-612`) removes `x` and collapses the remaining
qubit `z` to the maximally mixed state `(1/2) I`, whereas the improved `Q-OUT` rule
(`main.tex:597-603`) retains both `x, z` and the full entangled state `|Φ⁺⟩⟨Φ⁺|`. -/
theorem oldQOut_loses_bell_entanglement_vs_improved_qOut {Gate Var ProcName : Type*}
    [DecidableEq Var] (defs : ProcEnv Gate Var ProcName) (g : Gate)
    {x z : Var} (hxz : x ≠ z) (p : Process Gate Var ProcName) :
    let q : Finset Var := {x, z}
    let hx : x ∈ q := Finset.mem_insert_self x {z}
    let e2 : (↑q → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f ⟨x, hx⟩, f ⟨z, Finset.mem_insert_of_mem (Finset.mem_singleton_self z)⟩)
        invFun := fun b w => if w.1 = x then b.1 else b.2
        left_inv := fun f => by
          funext ⟨w, hw⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp
          · have hwz : w = z := Finset.mem_singleton.mp hw'
            subst hwz; simp [hxz.symm]
        right_inv := fun ⟨a, b⟩ => by simp [hxz.symm] }
    let e1 : (↑(q.erase x) → Bool) ≃ Bool :=
      { toFun := fun f =>
          f ⟨z, Finset.mem_erase.mpr
            ⟨hxz.symm, Finset.mem_insert_of_mem (Finset.mem_singleton_self z)⟩⟩
        invFun := fun b _ => b
        left_inv := fun f => by
          funext ⟨w, hw⟩
          have h1 := Finset.mem_erase.mp hw
          have hwz : w = z := by
            rcases Finset.mem_insert.mp h1.2 with rfl | h2
            · exact (h1.1 rfl).elim
            · exact Finset.mem_singleton.mp h2
          subst hwz; rfl
        right_inv := fun _ => rfl }
    let C : QuantumContext Var :=
      { declVars := q
        qvars := q
        qvars_subset := Finset.Subset.refl q
        state := (pureState bell).reindex e2.symm e2.symm
        isDensity := isDensityMatrix_reindex e2.symm (isDensityMatrix_pureState norm_bell)
        classicalEnv := fun _ => none }
    (eqpalgLTS defs).Tr ⟨.pref (.com (.qOut g x)) p, C⟩ (.qOut g x) ⟨p, C⟩ ∧
      x ∉ (C.oldQOut hx).qvars ∧
      (C.oldQOut hx).state.reindex e1 e1 = (2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ) := by
  intro q hx e2 e1 C
  refine ⟨Tr.qOut hx hx, Finset.notMem_erase x q, ?_⟩
  ext a b
  have hbell := congrFun (congrFun (partialTraceLeft_pureState_maxEntangled (ι := Bool)) a) b
  simp only [← bell_eq_maxEntangled, Fintype.card_bool, Nat.cast_ofNat] at hbell
  rw [← hbell]
  change (traceOutQubit hx C.state).reindex e1 e1 a b = _
  simp only [traceOutQubit_apply, C, partialTraceLeft_apply, reindex_apply, submatrix_apply,
    Equiv.symm_symm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : e2 ((splitOneEquiv hx).symm (i, e1.symm a)) = (i, a) := by
    simp [e2, e1, hxz.symm]
  have h2 : e2 ((splitOneEquiv hx).symm (i, e1.symm b)) = (i, b) := by
    simp [e2, e1, hxz.symm]
  rw [h1, h2]

end Papers.arxiv_2001_04249
