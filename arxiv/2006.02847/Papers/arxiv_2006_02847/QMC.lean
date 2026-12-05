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

public import Papers.arxiv_2006_02847.Superoperator

/-!
# Quantum Markov Chains and Quantum Computation Tree Logic (QCTL)

This module formalizes Definition 2.1 (Quantum Markov Chain, `main.tex:323-332`),
Definition 2.2 (Quantum Computation Tree Logic, `main.tex:341-348`), and the associated QPMC
evaluation/probability helpers (`main.tex:353-359`) and path-superoperator composition
(`main.tex:436-439`) of Anticoli and Taglialegne, *Quantum Markov Chain Semantics for Quip-E
Programs* (`arXiv:2006.02847`).

## Main definitions

* `Papers.arxiv_2006_02847.QuantumTransitionSystem`: unbundled superoperator-weighted transition
  structure $(S, Q, AP, L)$ over $\mathcal{S}^{\mathcal{I}}(\mathbb{C}^\iota)$, used for both
  quantum chains $QC(s)$ and quasi-QMCs $QC^-(\texttt{Body\_C})$.
* `Papers.arxiv_2006_02847.QuantumTransitionSystem.IsQMC`: predicate stating that a quantum
  transition system has finite state space, finite atomic propositions, and trace-preserving row
  sums (`main.tex:323-332`).
* `Papers.arxiv_2006_02847.QuantumMarkovChain`: bundled Quantum Markov Chain
  (Definition 2.1, `main.tex:323-332`).
* `Papers.arxiv_2006_02847.QCTLComp`, `QCTLStateFormula`, `QCTLPathFormula`: syntax of QCTL
  state and path formulae (Definition 2.2, `main.tex:341-348`).
* `Papers.arxiv_2006_02847.qeval`, `qprob`: QPMC density-matrix evaluation and satisfaction
  probability (`main.tex:356-359`).

## Main results

* `Papers.arxiv_2006_02847.QuantumMarkovChain.isQMC`,
  `Papers.arxiv_2006_02847.QuantumTransitionSystem.toQMC`: equivalence between bundled QMCs and
  quantum transition systems satisfying `IsQMC`.
* `Papers.arxiv_2006_02847.QuantumMarkovChain.sum_trace_re_eq_one`: outgoing transition
  probabilities from any state of a QMC sum to `1` on any density matrix.
* `Papers.arxiv_2006_02847.qprob_mem_Icc`: `qprob` lies in $[0, 1]$ on every density matrix.
-/

public section

namespace Papers.arxiv_2006_02847

open Matrix Finset

/-- An unbundled superoperator-weighted transition structure $(S, Q, AP, L)$ over $\mathbb{C}^\iota$
with transition weights $Q : S \times S \to \mathcal{S}^{\mathcal{I}}(\mathbb{C}^\iota)$ and atomic
proposition labelling $L : S \to 2^{AP}$. This is the common carrier for QMCs
(`main.tex:323-332`), quantum chains $QC(s)$ (`main.tex:443-452`), and quasi-QMCs
$QC^-(\texttt{Body\_C})$ (`main.tex:489-491`). -/
@[ext]
structure QuantumTransitionSystem (ι State AP : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Transition matrix $Q : S \times S \to \mathcal{S}^{\mathcal{I}}(\mathcal{H})$. -/
  transition : State → State → TraceNonincreasingSuperOp ι
  /-- Labelling function $L : S \to 2^{AP}$. -/
  label : State → Set AP

namespace QuantumTransitionSystem

variable {ι State AP : Type*} [Fintype ι] [DecidableEq ι]

/-- A quantum transition system $(S, Q, AP, L)$ is a **Quantum Markov Chain** (Definition 2.1,
`main.tex:323-332`) if $S$ and $AP$ are finite and for each $s \in S$, the row sum
$\sum_{t \in S} Q(s, t)$ is trace-preserving. -/
def IsQMC (M : QuantumTransitionSystem ι State AP) : Prop :=
  Finite State ∧ Finite AP ∧
    ∀ [Fintype State] (s : State), (∑ t : State, (M.transition s t).toSuperOp).IsTracePreserving

/-- A QMC has a finite classical state space (`main.tex:326`). -/
theorem IsQMC.finite_state {M : QuantumTransitionSystem ι State AP} (h : M.IsQMC) :
    Finite State :=
  h.1

/-- A QMC has a finite set of atomic propositions (`main.tex:329`). -/
theorem IsQMC.finite_ap {M : QuantumTransitionSystem ι State AP} (h : M.IsQMC) :
    Finite AP :=
  h.2.1

/-- Characterization of `IsQMC` when `Fintype State` and `Finite AP` are already present. -/
theorem isQMC_iff_of_fintype [instS : Fintype State] [Finite AP]
    (M : QuantumTransitionSystem ι State AP) :
    M.IsQMC ↔ ∀ s : State, (∑ t : State, (M.transition s t).toSuperOp).IsTracePreserving := by
  constructor
  · intro ⟨_, _, h⟩ s
    exact h s
  · intro h
    refine ⟨inferInstance, inferInstance, ?_⟩
    intro inst s
    obtain rfl := Subsingleton.elim inst instS
    exact h s

/-- Directed edge relation: an edge from `s` to `t` exists when $Q(s, t) \neq 0$. -/
def HasEdge (M : QuantumTransitionSystem ι State AP) (s t : State) : Prop :=
  M.transition s t ≠ 0

theorem hasEdge_iff (M : QuantumTransitionSystem ι State AP) (s t : State) :
    M.HasEdge s t ↔ M.transition s t ≠ 0 :=
  Iff.rfl

/-- A quantum transition system is **acyclic** if its nonzero transition relation has no nonempty
directed cycle (`main.tex:487-488`). -/
def IsAcyclic (M : QuantumTransitionSystem ι State AP) : Prop :=
  ∀ s : State, ¬ Relation.TransGen M.HasEdge s s

theorem isAcyclic_iff (M : QuantumTransitionSystem ι State AP) :
    M.IsAcyclic ↔ ∀ s : State, ¬ Relation.TransGen M.HasEdge s s :=
  Iff.rfl

/-- Removing all self-loops from a quantum transition system sets $Q(s, s) = 0$ and preserves all
other transitions and state labels (`main.tex:489-491`). -/
noncomputable def removeSelfLoops (M : QuantumTransitionSystem ι State AP) :
    QuantumTransitionSystem ι State AP where
  transition s t := by
    classical
    exact if s = t then 0 else M.transition s t
  label := M.label

@[simp]
theorem removeSelfLoops_transition_self (M : QuantumTransitionSystem ι State AP) (s : State) :
    M.removeSelfLoops.transition s s = 0 := by
  classical
  simp [removeSelfLoops]

theorem removeSelfLoops_transition_of_ne (M : QuantumTransitionSystem ι State AP) {s t : State}
    (hne : s ≠ t) : M.removeSelfLoops.transition s t = M.transition s t := by
  classical
  simp [removeSelfLoops, hne]

@[simp]
theorem removeSelfLoops_label (M : QuantumTransitionSystem ι State AP) (s : State) :
    M.removeSelfLoops.label s = M.label s := by
  rfl

/-- `removeSelfLoops` eliminates all self-edges. -/
theorem not_hasEdge_removeSelfLoops_self (M : QuantumTransitionSystem ι State AP) (s : State) :
    ¬ M.removeSelfLoops.HasEdge s s := by
  simp [HasEdge]

/-- Non-self edges are preserved by `removeSelfLoops`. -/
theorem hasEdge_removeSelfLoops_iff (M : QuantumTransitionSystem ι State AP) (s t : State) :
    M.removeSelfLoops.HasEdge s t ↔ s ≠ t ∧ M.HasEdge s t := by
  by_cases h : s = t
  · subst h; simp [HasEdge]
  · simp [HasEdge, removeSelfLoops_transition_of_ne M h, h]

/-- Composed superoperator along a finite state path `s :: ts`, applying edge transitions in order
(`main.tex:436-439`). -/
noncomputable def pathSuperOp (M : QuantumTransitionSystem ι State AP) :
    State → List State → TraceNonincreasingSuperOp ι
  | _, [] => TraceNonincreasingSuperOp.id
  | s, t :: ts => (M.pathSuperOp t ts).comp (M.transition s t)

@[simp]
theorem pathSuperOp_nil (M : QuantumTransitionSystem ι State AP) (s : State) :
    M.pathSuperOp s [] = TraceNonincreasingSuperOp.id := by
  rfl

@[simp]
theorem pathSuperOp_cons (M : QuantumTransitionSystem ι State AP) (s t : State)
    (ts : List State) :
    M.pathSuperOp s (t :: ts) = (M.pathSuperOp t ts).comp (M.transition s t) := by
  rfl

end QuantumTransitionSystem

/-! ### Definition 2.1: Quantum Markov Chain -/

/-- A **Quantum Markov Chain** (QMC) over $\mathbb{C}^\iota$ (Definition 2.1,
`main.tex:323-332`): a tuple $(S, Q, AP, L)$ with finite state space $S$, transition matrix
$Q : S \times S \to \mathcal{S}^{\mathcal{I}}(\mathbb{C}^\iota)$ whose row sums are
trace-preserving, finite atomic propositions $AP$, and labelling $L : S \to 2^{AP}$. -/
@[ext]
structure QuantumMarkovChain (ι State AP : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype State] [Fintype AP] extends QuantumTransitionSystem ι State AP where
  /-- For every classical state $s \in S$, $\sum_{t \in S} Q(s, t)$ is trace-preserving. -/
  row_tracePreserving :
    ∀ s : State, (∑ t : State, (transition s t).toSuperOp).IsTracePreserving

namespace QuantumMarkovChain

variable {ι State AP : Type*} [Fintype ι] [DecidableEq ι] [Fintype State] [Fintype AP]

/-- Every bundled `QuantumMarkovChain` satisfies `QuantumTransitionSystem.IsQMC`. -/
theorem isQMC (M : QuantumMarkovChain ι State AP) : M.toQuantumTransitionSystem.IsQMC :=
  (M.toQuantumTransitionSystem.isQMC_iff_of_fintype).mpr M.row_tracePreserving

/-- Outgoing transition probabilities from any state `s` of a QMC sum to `1` on any density
matrix `ρ`. -/
theorem sum_trace_re_eq_one (M : QuantumMarkovChain ι State AP) (s : State)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ∑ t : State, ((M.transition s t) ρ).trace.re = 1 := by
  have htp := (M.row_tracePreserving s).trace_eq ρ
  rw [SuperOp.sum_apply, Matrix.trace_sum, hρ.trace_eq_one] at htp
  have hre := congrArg Complex.re htp
  simpa [Complex.re_sum, TraceNonincreasingSuperOp.coe_toSuperOp_apply] using hre

/-- Every outgoing transition row sum of a QMC maps density matrices to density matrices. -/
theorem isDensityMatrix_rowSum (M : QuantumMarkovChain ι State AP) (s : State)
    {ρ : Matrix ι ι ℂ} (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix ((∑ t : State, (M.transition s t).toSuperOp) ρ) :=
  (M.row_tracePreserving s).map_isDensityMatrix hρ

end QuantumMarkovChain

/-- Bundle a `QuantumTransitionSystem` satisfying `IsQMC` into a `QuantumMarkovChain`. -/
def QuantumTransitionSystem.toQMC {ι State AP : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype State] [Fintype AP]
    (M : QuantumTransitionSystem ι State AP) (h : M.IsQMC) :
    QuantumMarkovChain ι State AP where
  transition := M.transition
  label := M.label
  row_tracePreserving := (M.isQMC_iff_of_fintype).mp h

/-! ### Definition 2.2: Quantum Computation Tree Logic (QCTL) and QPMC Operators -/

/-- Superoperator comparison symbol $\sim \in \{\lesssim, \gtrsim, \eqsim\}$ in QCTL
(Definition 2.2, `main.tex:345`). -/
inductive QCTLComp : Type
  /-- $\lesssim$: $\mathrm{tr}(\mathcal{E}(\rho)) \le
  \mathrm{tr}(\mathcal{F}(\rho))$. -/
  | le
  /-- $\gtrsim$: $\mathrm{tr}(\mathcal{E}(\rho)) \ge
  \mathrm{tr}(\mathcal{F}(\rho))$. -/
  | ge
  /-- $\eqsim$: $\mathrm{tr}(\mathcal{E}(\rho)) =
  \mathrm{tr}(\mathcal{F}(\rho))$. -/
  | eqv
  deriving DecidableEq

/-- Semantic interpretation of a `QCTLComp` symbol on superoperators (`main.tex:318`, `345`). -/
def QCTLComp.eval {ι : Type*} [Fintype ι] [DecidableEq ι] :
    QCTLComp → SuperOp ι → SuperOp ι → Prop
  | .le => SuperOp.Le
  | .ge => SuperOp.Ge
  | .eqv => SuperOp.Equiv

universe u v

mutual
  /-- QCTL **state formula** $SF ::= a \mid \neg SF \mid SF \wedge SF \mid \mathbb{Q}_{\sim
  \mathcal{E}}[PF]$ (Definition 2.2, `main.tex:341-348`). -/
  inductive QCTLStateFormula (ι : Type u) (AP : Type v) [Fintype ι] [DecidableEq ι]
    /-- Atomic proposition $a \in AP$. -/
    | atom (a : AP)
    /-- Classical negation $\neg SF$. -/
    | neg (φ : QCTLStateFormula ι AP)
    /-- Classical conjunction $SF_1 \wedge SF_2$. -/
    | and (φ ψ : QCTLStateFormula ι AP)
    /-- Quantum operator $\mathbb{Q}_{\sim \mathcal{E}}[PF]$ with
    $\mathcal{E} \in \mathcal{S}^{\mathcal{I}}(\mathcal{H})$. -/
    | quant (cmp : QCTLComp) (bound : TraceNonincreasingSuperOp ι)
        (ψ : QCTLPathFormula ι AP)

  /-- QCTL **path formula** $PF ::= X\, SF \mid SF\, U^{\le k}\, SF \mid SF\, U\, SF$
  (Definition 2.2, `main.tex:341-348`). -/
  inductive QCTLPathFormula (ι : Type u) (AP : Type v) [Fintype ι] [DecidableEq ι]
    /-- Next operator $X\, SF$. -/
    | next (φ : QCTLStateFormula ι AP)
    /-- Step-bounded until $SF_1\, U^{\le k}\, SF_2$ ($k \in \mathbb{N}$). -/
    | boundedUntil (φ : QCTLStateFormula ι AP) (k : ℕ) (ψ : QCTLStateFormula ι AP)
    /-- Unbounded until $SF_1\, U\, SF_2$. -/
    | until (φ ψ : QCTLStateFormula ι AP)
end

/-- QPMC evaluation operator `qeval`: applies a superoperator $\mathcal{E} \in
\mathcal{S}^{\mathcal{I}}(\mathcal{H})$ to a density matrix $\rho$ (`main.tex:356-357`). -/
def qeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : TraceNonincreasingSuperOp ι) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ℰ ρ

@[simp]
theorem qeval_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : TraceNonincreasingSuperOp ι) (ρ : Matrix ι ι ℂ) :
    qeval ℰ ρ = ℰ ρ := by
  rfl

/-- QPMC satisfaction probability `qprob(ℰ, ρ) = tr(qeval(ℰ, ρ))` (`main.tex:358-359`). -/
def qprob {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : TraceNonincreasingSuperOp ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (qeval ℰ ρ).trace.re

@[simp]
theorem qprob_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : TraceNonincreasingSuperOp ι) (ρ : Matrix ι ι ℂ) :
    qprob ℰ ρ = (ℰ ρ).trace.re := by
  rfl

/-- `qprob` evaluates to a real probability in $[0, 1]$ on every density matrix
(`main.tex:313-315`, `358-359`). -/
theorem qprob_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ℰ : TraceNonincreasingSuperOp ι) {ρ : Matrix ι ι ℂ}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    qprob ℰ ρ ∈ Set.Icc (0 : ℝ) 1 :=
  ℰ.trace_re_mem_Icc hρ

end Papers.arxiv_2006_02847
