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

public import Papers.arxiv_2006_02847.QMC
public import Papers.arxiv_2006_02847.QuipE

/-!
# Quantum Markov Chain Semantics for Quip-E Bodies and Programs

This module formalizes Definitions 3.1–3.4, Lemma 3.1, and Theorem 3.1 of Anticoli
and Taglialegne, *Quantum Markov Chain Semantics for Quip-E Programs* (`arXiv:2006.02847`,
`main.tex:443-513`).

## Main definitions

* `Papers.arxiv_2006_02847.ReachableState`: the state space $S(s)$ of configurations reachable
  from $s$ via the rules of Table 1 (`main.tex:446`).
* `Papers.arxiv_2006_02847.quantumChain`: Definition 3.1, the quantum chain
  $QC(s) = (S(s), Q(s), AP(s), Lab(s))$ (`main.tex:443-452`).
* `Papers.arxiv_2006_02847.bodyChain`, `bodyQMC`: Definition 3.2, the QMC $QC(\texttt{Body\_C})
  = QC((\texttt{Body\_C}, O))$ associated to a body (`main.tex:482-484`).
* `Papers.arxiv_2006_02847.bodyQuasiQMC`: Definition 3.3, the quasi-QMC $QC^-(\texttt{Body\_C})$
  obtained by removing self-loops from $QC(\texttt{Body\_C})$ (`main.tex:489-491`).
* `Papers.arxiv_2006_02847.programChain`, `programQMC`: Definition 3.4, the QMC
  $QC(\texttt{trc\_C})$ associated to a tail-recursive Quip-E program (`main.tex:494-504`).

## Main results

* `Papers.arxiv_2006_02847.quantumChain_isQMC`: **Lemma 3.1** (`\label{pqc}`,
  `main.tex:454-479`): for every state $s$, the quantum chain $QC(s)$ is a QMC.
* `Papers.arxiv_2006_02847.bodyQuasiQMC_isAcyclic`: $QC^-(\texttt{Body\_C})$ is acyclic
  (`main.tex:487-488`).
* `Papers.arxiv_2006_02847.bodyQuasiQMC_not_isQMC`: $QC^-(\texttt{Body\_C})$ is not a QMC,
  since terminal empty-body states violate the trace-preserving sum condition (`main.tex:492`).
* `Papers.arxiv_2006_02847.programChain_isQMC`: **Theorem 3.1** (`main.tex:506-513`): for every
  tail-recursive Quip-E program `trc_C`, $QC(\texttt{trc\_C})$ is a QMC.
-/

public section

namespace Papers.arxiv_2006_02847

open Finset

section Semantics

variable {n : ℕ} {Var : Type*} [DecidableEq Var]

/-! ### Reachable State Space $S(s)$ (`main.tex:446`) -/

/-- A configuration reachable from an initial configuration `s` under the Quip-E operational
semantics (`main.tex:446`). -/
@[ext]
structure ReachableState (s : Config n Var) where
  /-- The underlying operational configuration `(B', L')`. -/
  val : Config n Var
  /-- Proof that `val` is reachable from `s` in `quipELTS n Var`. -/
  reachable : (quipELTS n Var).CanReach s val

/-- The initial configuration `s` itself as an element of `ReachableState s`. -/
@[expose]
def ReachableState.init (s : Config n Var) : ReachableState s :=
  ⟨s, Cslib.LTS.CanReach.refl (quipELTS n Var) s⟩

/-- Extending reachability along a single operational step. -/
@[expose]
def ReachableState.step {s : Config n Var} (u : ReachableState s)
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} {v : Config n Var}
    (hstep : Step u.val ℰ v) : ReachableState s :=
  ⟨v, by
    rcases u.reachable with ⟨μs, hmtr⟩
    exact ⟨μs ++ [ℰ], hmtr.stepR (quipELTS n Var) ((quipELTS_tr_iff u.val v ℰ).mpr hstep)⟩⟩

@[simp]
theorem ReachableState.init_val (s : Config n Var) : (ReachableState.init s).val = s := by
  rfl

@[simp]
theorem ReachableState.step_val {s : Config n Var} (u : ReachableState s)
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} {v : Config n Var}
    (hstep : Step u.val ℰ v) : (u.step hstep).val = v := by
  rfl

/-- `ReachableState s` is equivalent to the subtype `{t // (quipELTS n Var).CanReach s t}`
underlying `(quipELTS n Var).generatedBy s`. -/
def ReachableState.equivSubtype (s : Config n Var) :
    ReachableState s ≃ {t : Config n Var // (quipELTS n Var).CanReach s t} where
  toFun u := ⟨u.val, u.reachable⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteReachableState [Finite Var] (s : Config n Var) :
    Finite (ReachableState s) :=
  Finite.of_equiv {t : Config n Var // (quipELTS n Var).CanReach s t}
    (ReachableState.equivSubtype s).symm
    (h := (finite_canReach s).to_subtype)

noncomputable instance instFintypeReachableState [Finite Var] (s : Config n Var) :
    Fintype (ReachableState s) :=
  Fintype.ofFinite (ReachableState s)

/-! ### Transition Weight Extraction and Definition 3.1 ($QC(s)$) -/

/-- Transition superoperator associated to an ordered pair of configurations `(u, v)` by Table 1:
the unique superoperator `ℰ` with `Step u ℰ v` if one exists, and `0` otherwise (`main.tex:447`). -/
noncomputable def stepWeight (u v : Config n Var) : TraceNonincreasingSuperOp (Fin n → Bool) := by
  classical
  exact if h : ∃ ℰ, Step u ℰ v then h.choose else 0

/-- If `Step u ℰ v`, then `stepWeight u v = ℰ`. -/
theorem stepWeight_eq_of_step {u v : Config n Var}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} (h : Step u ℰ v) :
    stepWeight u v = ℰ := by
  classical
  have hex : ∃ ℰ', Step u ℰ' v := ⟨ℰ, h⟩
  simp only [stepWeight, hex, dite_true]
  exact step_unique_label hex.choose_spec h

/-- If no transition exists from `u` to `v`, then `stepWeight u v = 0`. -/
theorem stepWeight_eq_zero_of_not_step {u v : Config n Var}
    (h : ∀ ℰ, ¬ Step u ℰ v) : stepWeight u v = 0 := by
  classical
  have hnex : ¬ ∃ ℰ, Step u ℰ v := fun ⟨ℰ, hℰ⟩ => h ℰ hℰ
  simp [stepWeight, hnex]

/-- If `stepWeight u v ≠ 0`, then `Step u (stepWeight u v) v`. -/
theorem step_of_stepWeight_ne_zero {u v : Config n Var} (h : stepWeight u v ≠ 0) :
    Step u (stepWeight u v) v := by
  by_contra hns
  have hall : ∀ ℰ, ¬ Step u ℰ v := by
    intro ℰ hℰ
    rw [stepWeight_eq_of_step hℰ] at hns
    exact hns hℰ
  exact h (stepWeight_eq_zero_of_not_step hall)

/-- **Definition 3.1** (Quantum Chains — $QC(s)$, `main.tex:443-452`): given a configuration
$s = (\texttt{Body\_C}, L)$, $QC(s) = (S(s), Q(s), AP(s), Lab(s))$ has reachable state space
$S(s)$, Table 1 transition weights $Q(s)$, atomic propositions $AP(s) = \mathcal{B}$, and labels
$Lab(s)((B', L')) = \{b \in \mathcal{B} \mid L'(b) = 1\}$. -/
noncomputable def quantumChain (s : Config n Var) :
    QuantumTransitionSystem (Fin n → Bool) (ReachableState s) Var where
  transition u v := stepWeight u.val v.val
  label u := {b : Var | u.val.2 b = true}

theorem quantumChain_transition_eq_of_step {s : Config n Var} {u v : ReachableState s}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} (h : Step u.val ℰ v.val) :
    (quantumChain s).transition u v = ℰ :=
  stepWeight_eq_of_step h

theorem quantumChain_transition_eq_zero_of_not_step {s : Config n Var} {u v : ReachableState s}
    (h : ∀ ℰ, ¬ Step u.val ℰ v.val) :
    (quantumChain s).transition u v = 0 :=
  stepWeight_eq_zero_of_not_step h

theorem quantumChain_label_iff {s : Config n Var} (u : ReachableState s) (b : Var) :
    b ∈ (quantumChain s).label u ↔ u.val.2 b = true :=
  Iff.rfl

/-! ### Lemma 3.1 (`\label{pqc}`, `main.tex:454-479`): $QC(s)$ is a QMC -/

/-- Row-sum trace preservation for every reachable state `u` of `quantumChain s`
(`main.tex:458-479`). -/
theorem quantumChain_row_tracePreserving {s : Config n Var} [Fintype (ReachableState s)]
    (u : ReachableState s) :
    (∑ v : ReachableState s, ((quantumChain s).transition u v).toSuperOp).IsTracePreserving := by
  classical
  rcases step_outgoing_cases u.val with ⟨ℰ, w, htp, hiff⟩ | ⟨q, v₀, v₁, hne, hiff⟩
  · have hstep : Step u.val ℰ w := (hiff ℰ w).mpr ⟨rfl, rfl⟩
    let w' : ReachableState s := u.step hstep
    have hsum : ∑ v : ReachableState s, ((quantumChain s).transition u v).toSuperOp =
        ℰ.toSuperOp := by
      rw [Finset.sum_eq_single w']
      · rw [quantumChain_transition_eq_of_step hstep]
      · intro v _ hvw
        have hval : v.val ≠ w := fun h => hvw (ReachableState.ext h)
        rw [quantumChain_transition_eq_zero_of_not_step fun ℰ' h' =>
          hval ((hiff ℰ' v.val).mp h').2, TraceNonincreasingSuperOp.toSuperOp_zero]
      · intro h; exact (h (Finset.mem_univ w')).elim
    rw [hsum]
    exact htp
  · have hstep₀ : Step u.val (measSuperOp q false) v₀ := (hiff _ v₀).mpr (Or.inl ⟨rfl, rfl⟩)
    have hstep₁ : Step u.val (measSuperOp q true) v₁ := (hiff _ v₁).mpr (Or.inr ⟨rfl, rfl⟩)
    let w₀ : ReachableState s := u.step hstep₀
    let w₁ : ReachableState s := u.step hstep₁
    have hne' : w₀ ≠ w₁ := fun h => hne (congrArg ReachableState.val h)
    have hsum : ∑ v : ReachableState s, ((quantumChain s).transition u v).toSuperOp =
        (measSuperOp q false).toSuperOp + (measSuperOp q true).toSuperOp := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₀)]
      have hw₁_mem : w₁ ∈ (Finset.univ : Finset (ReachableState s)).erase w₀ :=
        Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ w₁⟩
      rw [← Finset.add_sum_erase _ _ hw₁_mem]
      have hrest : ∑ v ∈ ((Finset.univ : Finset (ReachableState s)).erase w₀).erase w₁,
          ((quantumChain s).transition u v).toSuperOp = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        have hv1 : v ≠ w₁ := (Finset.mem_erase.mp hv).1
        have hv0 : v ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        rw [quantumChain_transition_eq_zero_of_not_step fun ℰ' h' => by
          rcases (hiff ℰ' v.val).mp h' with ⟨_, h0⟩ | ⟨_, h1⟩
          · exact hv0 (ReachableState.ext h0)
          · exact hv1 (ReachableState.ext h1), TraceNonincreasingSuperOp.toSuperOp_zero]
      rw [hrest, add_zero, quantumChain_transition_eq_of_step hstep₀,
        quantumChain_transition_eq_of_step hstep₁]
    rw [hsum]
    exact isTracePreserving_measSuperOp_add q

/-- **Lemma 3.1** (`\label{pqc}`, `main.tex:454-456`): given a state $s = (\texttt{Body\_C}, L)$,
the quantum chain $QC(s)$ is a QMC. -/
theorem quantumChain_isQMC [Finite Var] (s : Config n Var) :
    (quantumChain s).IsQMC :=
  ((quantumChain s).isQMC_iff_of_fintype).mpr fun u => quantumChain_row_tracePreserving u

/-- The quantum chain $QC(s)$ bundled as a `QuantumMarkovChain` (Lemma 3.1). -/
noncomputable def quantumChainQMC [Fintype Var] (s : Config n Var) :
    QuantumMarkovChain (Fin n → Bool) (ReachableState s) Var :=
  (quantumChain s).toQMC (quantumChain_isQMC s)

/-! ### Definition 3.2: QMC Associated to a Body (`main.tex:482-484`) -/

/-- **Definition 3.2** (QMC associated to a body, `main.tex:482-484`): $QC(\texttt{Body\_C}) =
QC((\texttt{Body\_C}, O))$, where $O$ is the all-zero valuation. -/
noncomputable def bodyChain (B : Body n Var) :
    QuantumTransitionSystem (Fin n → Bool) (ReachableState (some B, zeroValuation)) Var :=
  quantumChain (some B, zeroValuation)

theorem bodyChain_transition_eq_of_step {B : Body n Var}
    {u v : ReachableState (some B, zeroValuation)}
    {ℰ : TraceNonincreasingSuperOp (Fin n → Bool)} (h : Step u.val ℰ v.val) :
    (bodyChain B).transition u v = ℰ :=
  quantumChain_transition_eq_of_step h

theorem bodyChain_label_iff {B : Body n Var}
    (u : ReachableState (some B, zeroValuation)) (b : Var) :
    b ∈ (bodyChain B).label u ↔ u.val.2 b = true :=
  Iff.rfl

/-- $QC(\texttt{Body\_C})$ is a QMC (immediate instance of Lemma 3.1). -/
theorem bodyChain_isQMC [Finite Var] (B : Body n Var) :
    (bodyChain B).IsQMC :=
  quantumChain_isQMC (some B, zeroValuation)

/-- Bundled QMC $QC(\texttt{Body\_C})$ associated to a Quip-E body (`main.tex:482-484`). -/
noncomputable def bodyQMC [Fintype Var] (B : Body n Var) :
    QuantumMarkovChain (Fin n → Bool) (ReachableState (some B, zeroValuation)) Var :=
  quantumChainQMC (some B, zeroValuation)

/-! ### Definition 3.3: Quasi QMC Associated to a Body (`main.tex:489-492`) -/

/-- **Definition 3.3** (Quasi QMC associated to a body, `main.tex:489-491`):
$QC^-(\texttt{Body\_C})$ is obtained by removing all self-loops from $QC(\texttt{Body\_C})$. -/
noncomputable def bodyQuasiQMC (B : Body n Var) :
    QuantumTransitionSystem (Fin n → Bool) (ReachableState (some B, zeroValuation)) Var :=
  (bodyChain B).removeSelfLoops

/-- Every edge of $QC^-(\texttt{Body\_C})$ strictly decreases `configWeight`. -/
theorem bodyQuasiQMC_hasEdge_weight_lt (B : Body n Var)
    {u v : ReachableState (some B, zeroValuation)}
    (h : (bodyQuasiQMC B).HasEdge u v) :
    configWeight v.val < configWeight u.val := by
  have ⟨hne, hq⟩ := ((bodyChain B).hasEdge_removeSelfLoops_iff u v).mp h
  have hq' : stepWeight u.val v.val ≠ 0 := ((bodyChain B).hasEdge_iff u v).mp hq
  have hstep : Step u.val (stepWeight u.val v.val) v.val := step_of_stepWeight_ne_zero hq'
  rcases hu : u.val with ⟨o, L⟩
  cases o with
  | none =>
    rw [hu] at hstep
    obtain ⟨_, hv⟩ := (step_none_iff L _ v.val).mp hstep
    exact (hne (ReachableState.ext (hu.trans hv.symm))).elim
  | some B' =>
    rw [hu] at hstep
    rw [configWeight_some]
    exact hstep.weight_lt

/-- $QC^-(\texttt{Body\_C})$ is acyclic (`main.tex:487-488`). -/
theorem bodyQuasiQMC_isAcyclic (B : Body n Var) : (bodyQuasiQMC B).IsAcyclic := by
  rw [(bodyQuasiQMC B).isAcyclic_iff]
  intro u hcycle
  have hlt : ∀ {x y : ReachableState (some B, zeroValuation)},
      Relation.TransGen (bodyQuasiQMC B).HasEdge x y →
      configWeight y.val < configWeight x.val := by
    intro x y htr
    induction htr with
    | single h => exact bodyQuasiQMC_hasEdge_weight_lt B h
    | tail _ h ih => exact (bodyQuasiQMC_hasEdge_weight_lt B h).trans ih
  exact lt_irrefl _ (hlt hcycle)

/-- In $QC^-(\texttt{Body\_C})$, every terminal state `(___, L)` has zero outgoing transition to
every state (`main.tex:492`). -/
theorem bodyQuasiQMC_transition_eq_zero_of_none (B : Body n Var)
    {u : ReachableState (some B, zeroValuation)} (hu : u.val.1 = none)
    (v : ReachableState (some B, zeroValuation)) :
    (bodyQuasiQMC B).transition u v = 0 := by
  by_cases huv : u = v
  · subst huv; exact (bodyChain B).removeSelfLoops_transition_self u
  · rw [bodyQuasiQMC, (bodyChain B).removeSelfLoops_transition_of_ne huv]
    refine quantumChain_transition_eq_zero_of_not_step fun ℰ hstep => ?_
    rcases hval : u.val with ⟨o, L⟩
    rw [hval] at hu hstep
    simp only at hu
    subst hu
    obtain ⟨_, hv⟩ := (step_none_iff L ℰ v.val).mp hstep
    exact huv (ReachableState.ext (hval.trans hv.symm))

/-- On every non-terminal state `(some B', L)`, $QC^-(\texttt{Body\_C})$ has the exact same
outgoing transitions as $QC(\texttt{Body\_C})$ (`main.tex:487-492`). -/
theorem bodyQuasiQMC_transition_eq_of_isSome (B : Body n Var)
    {u : ReachableState (some B, zeroValuation)} {B' : Body n Var} (hu : u.val.1 = some B')
    (v : ReachableState (some B, zeroValuation)) :
    (bodyQuasiQMC B).transition u v = (bodyChain B).transition u v := by
  by_cases huv : u = v
  · subst huv
    rw [bodyQuasiQMC, (bodyChain B).removeSelfLoops_transition_self]
    symm
    refine quantumChain_transition_eq_zero_of_not_step fun ℰ hstep => ?_
    rcases hval : u.val with ⟨o, L⟩
    rw [hval] at hu hstep
    simp only at hu
    subst hu
    exact hstep.ne_of_isSome rfl
  · exact (bodyChain B).removeSelfLoops_transition_of_ne huv

/-- The quasi-QMC $QC^-(\texttt{Body\_C})$ is **not** a QMC (`main.tex:492`): every body reaches
at least one terminal empty-body state `(___, L')` whose outgoing row sum vanishes and therefore
fails to be trace-preserving. -/
theorem bodyQuasiQMC_not_isQMC (B : Body n Var) :
    ¬ (bodyQuasiQMC B).IsQMC := by
  intro hqmc
  let : Finite Var := hqmc.finite_ap
  obtain ⟨L', hreach⟩ := exists_canReach_none (n := n) (Var := Var) (some B, zeroValuation)
  let u : ReachableState (some B, zeroValuation) := ⟨(none, L'), hreach⟩
  have htp := ((bodyQuasiQMC B).isQMC_iff_of_fintype.mp hqmc u).trace_eq 1
  have hzero : ∑ v : ReachableState (some B, zeroValuation),
      ((bodyQuasiQMC B).transition u v).toSuperOp = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [bodyQuasiQMC_transition_eq_zero_of_none B rfl v,
        TraceNonincreasingSuperOp.toSuperOp_zero]
  rw [hzero, SuperOp.zero_apply, Matrix.trace_zero, Matrix.trace_one] at htp
  have hcard : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by
    simp
  exact hcard htp.symm

/-! ### Definition 3.4 & Theorem 3.1: QMC Associated to a Program (`main.tex:494-513`) -/

/-- **Definition 3.4** (QMC associated to a program, `main.tex:494-504`): given a tail-recursive
Quip-E program `P = (Body_C, exitOn bool)`, $QC(\texttt{trc\_C})$ is obtained from
$QC^-(\texttt{Body\_C})$ by adding the exit/loop edges on terminal states `(___, L)`:
* if `L(bool) = 1`: `(___, L) --I--> (___, L)`;
* if `L(bool) = 0`: `(___, L) --I--> (Body_C, O)`. -/
noncomputable def programChain (P : Program n Var) :
    QuantumTransitionSystem (Fin n → Bool) (ReachableState (some P.body, zeroValuation)) Var where
  transition u v := by
    classical
    exact match u.val.1 with
    | some _ => (bodyQuasiQMC P.body).transition u v
    | none =>
      if u.val.2 P.exitCond = true then
        if v = u then TraceNonincreasingSuperOp.id else 0
      else
        if v = ReachableState.init (some P.body, zeroValuation) then
          TraceNonincreasingSuperOp.id
        else 0
  label := (bodyQuasiQMC P.body).label

/-- On any non-terminal state, `programChain P` agrees identically with `bodyChain P.body`. -/
theorem programChain_transition_of_isSome (P : Program n Var)
    {u : ReachableState (some P.body, zeroValuation)} {B' : Body n Var}
    (hu : u.val.1 = some B') (v : ReachableState (some P.body, zeroValuation)) :
    (programChain P).transition u v = (bodyChain P.body).transition u v := by
  classical
  change (match u.val.1 with
    | some _ => (bodyQuasiQMC P.body).transition u v
    | none => _) = _
  rw [hu]
  exact bodyQuasiQMC_transition_eq_of_isSome P.body hu v

/-- On a terminal state `(___, L)` with `L(exitCond) = true`, `programChain P` adds the self-loop
`(___, L) --I--> (___, L)` (`main.tex:499`). -/
theorem programChain_transition_none_exit (P : Program n Var)
    {u : ReachableState (some P.body, zeroValuation)}
    (hu : u.val.1 = none) (hexit : u.val.2 P.exitCond = true)
    (v : ReachableState (some P.body, zeroValuation)) :
    (programChain P).transition u v =
      (by classical exact if v = u then TraceNonincreasingSuperOp.id else 0) := by
  classical
  change (match u.val.1 with
    | some _ => _
    | none =>
      if u.val.2 P.exitCond = true then
        if v = u then TraceNonincreasingSuperOp.id else 0
      else _) = _
  rw [hu, hexit]
  simp

/-- On a terminal state `(___, L)` with `L(exitCond) = false`, `programChain P` adds the loop-back
edge `(___, L) --I--> (Body_C, O)` (`main.tex:501`). -/
theorem programChain_transition_none_loop (P : Program n Var)
    {u : ReachableState (some P.body, zeroValuation)}
    (hu : u.val.1 = none) (hloop : u.val.2 P.exitCond = false)
    (v : ReachableState (some P.body, zeroValuation)) :
    (programChain P).transition u v =
      (by
        classical
        exact if v = ReachableState.init (some P.body, zeroValuation) then
          TraceNonincreasingSuperOp.id
        else 0) := by
  classical
  change (match u.val.1 with
    | some _ => _
    | none =>
      if u.val.2 P.exitCond = true then _
      else
        if v = ReachableState.init (some P.body, zeroValuation) then
          TraceNonincreasingSuperOp.id
        else 0) = _
  rw [hu, hloop]
  simp

/-- Row-sum trace preservation for every state `u` of `programChain P` (`main.tex:510-513`). -/
theorem programChain_row_tracePreserving (P : Program n Var)
    [Fintype (ReachableState (some P.body, zeroValuation))]
    (u : ReachableState (some P.body, zeroValuation)) :
    (∑ v : ReachableState (some P.body, zeroValuation),
      ((programChain P).transition u v).toSuperOp).IsTracePreserving := by
  classical
  have hid_tp : (TraceNonincreasingSuperOp.id :
      TraceNonincreasingSuperOp (Fin n → Bool)).toSuperOp.IsTracePreserving := by
    simpa using (SuperOp.isTracePreserving_id (ι := Fin n → Bool))
  cases hu : u.val.1 with
  | some B' =>
    have hcongr : ∑ v : ReachableState (some P.body, zeroValuation),
        ((programChain P).transition u v).toSuperOp =
        ∑ v : ReachableState (some P.body, zeroValuation),
          ((bodyChain P.body).transition u v).toSuperOp :=
      Finset.sum_congr rfl fun v _ => by rw [programChain_transition_of_isSome P hu v]
    rw [hcongr]
    exact quantumChain_row_tracePreserving u
  | none =>
    cases hb : u.val.2 P.exitCond with
    | true =>
      have hsum : ∑ v : ReachableState (some P.body, zeroValuation),
          ((programChain P).transition u v).toSuperOp =
          (TraceNonincreasingSuperOp.id : TraceNonincreasingSuperOp (Fin n → Bool)).toSuperOp := by
        rw [Finset.sum_eq_single u]
        · rw [programChain_transition_none_exit P hu hb u]
          simp
        · intro v _ hvu
          rw [programChain_transition_none_exit P hu hb v]
          simp [hvu]
        · intro h; exact (h (Finset.mem_univ u)).elim
      rw [hsum]
      exact hid_tp
    | false =>
      let init := ReachableState.init (n := n) (Var := Var) (some P.body, zeroValuation)
      have hsum : ∑ v : ReachableState (some P.body, zeroValuation),
          ((programChain P).transition u v).toSuperOp =
          (TraceNonincreasingSuperOp.id : TraceNonincreasingSuperOp (Fin n → Bool)).toSuperOp := by
        rw [Finset.sum_eq_single init]
        · rw [programChain_transition_none_loop P hu hb init]
          simp [init]
        · intro v _ hvinit
          rw [programChain_transition_none_loop P hu hb v]
          simp [init, hvinit]
        · intro h; exact (h (Finset.mem_univ init)).elim
      rw [hsum]
      exact hid_tp

/-- **Theorem 3.1** (`main.tex:506-513`): let `trc_C` be a tail-recursive Quip-E program. Then
$QC(\texttt{trc\_C})$ is a QMC. -/
theorem programChain_isQMC [Finite Var] (P : Program n Var) :
    (programChain P).IsQMC :=
  ((programChain P).isQMC_iff_of_fintype).mpr fun u => programChain_row_tracePreserving P u

/-- Bundled QMC $QC(\texttt{trc\_C})$ associated to a tail-recursive Quip-E program
(Definition 3.4 & Theorem 3.1, `main.tex:494-513`). -/
noncomputable def programQMC [Fintype Var] (P : Program n Var) :
    QuantumMarkovChain (Fin n → Bool) (ReachableState (some P.body, zeroValuation)) Var :=
  (programChain P).toQMC (programChain_isQMC P)

end Semantics

end Papers.arxiv_2006_02847
