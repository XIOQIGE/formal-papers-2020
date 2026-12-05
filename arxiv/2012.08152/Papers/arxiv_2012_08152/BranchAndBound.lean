module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Fomin, Boris Goldengorin, "An
   efficient model for the preemptive single machine scheduling of equal-length jobs",
   arXiv:2012.08152, https://arxiv.org/abs/2012.08152. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_08152.ContinuousExactness

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Exact Branch-and-Bound Algorithm for Equal-Length Single-Machine Scheduling

Formalization of Section 4.4 (`main.tex` lines 458–465, 491) of Fomin and Goldengorin, *"An
efficient model for the preemptive single machine scheduling of equal-length jobs"*
(`arXiv:2012.08152`), under standard Lean axioms: root optimality certificate, compact LP
relaxation solver, largest-fractional variable branching, node heuristics (`WSRPT`, `Algorithm 1`,
`Algorithm 2`), tie-preserving LP-bound pruning, minimum-preemption tie-breaking, and tree
exactness.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

public section

/-! ### Part 3: Section 4.4 Branch-and-Bound Exact Algorithm -/

/-- Variable index `(j, k, t)` in the BLP model. -/
abbrev BLPVar (inst : EqualLengthInstance) :=
  Fin inst.n × Fin inst.p × Fin inst.horizon

/-- Branching constraint fixing $x_{jkt} = b$ ($b \in \{0, 1\}$) at a Branch-and-Bound node
(`main.tex` line 462). -/
structure BnBConstraint (inst : EqualLengthInstance) where
  /-- Fixed variable coordinate `(j, k, t)`. -/
  var : BLPVar inst
  /-- Forced binary value `0` or `1`. -/
  val : ℕ
  /-- Binary bound `val ≤ 1`. -/
  hval : val ≤ 1

/-- LP relaxation feasibility at a Branch-and-Bound node with branching constraints `cs`
(`main.tex` lines 462–464). -/
def LPFeasibleWith (inst : EqualLengthInstance) (cs : List (BnBConstraint inst))
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : Prop :=
  LPFeasible inst x ∧ ∀ c ∈ cs, x c.var.1 c.var.2.1 c.var.2.2 = (c.val : ℝ)

/-- BLP feasibility at a Branch-and-Bound node with branching constraints `cs`. -/
def BLPFeasibleWith (inst : EqualLengthInstance) (cs : List (BnBConstraint inst))
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : Prop :=
  BLPFeasible inst x ∧ ∀ c ∈ cs, x c.var.1 c.var.2.1 c.var.2.2 = c.val

/-- **Section 4.4 Root Optimality Certificate (`main.tex` lines 460–461)**: if an LP relaxation
lower bound $l_b$ satisfies $l_b \le \mathrm{blpObjective}(x)$ for all BLP-feasible $x$, and a
heuristic BLP-feasible solution $x_{\mathrm{heur}}$ achieves
$\mathrm{blpObjective}(x_{\mathrm{heur}}) \le \lceil l_b \rceil$, then $x_{\mathrm{heur}}$ is
globally optimal without branching. -/
theorem rootOptimalityCertificate {inst : EqualLengthInstance} {lb : ℝ}
    (hlb : ∀ x, BLPFeasible inst x → lb ≤ (blpObjective inst x : ℝ))
    {xHeur : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hceil : (blpObjective inst xHeur : ℤ) ≤ ⌈lb⌉) :
    ∀ x, BLPFeasible inst x → blpObjective inst xHeur ≤ blpObjective inst x := by
  intro x hx
  have h1 : lb ≤ (blpObjective inst x : ℝ) := hlb x hx
  have h2 : ⌈lb⌉ ≤ (blpObjective inst x : ℤ) := Int.ceil_le.mpr h1
  exact_mod_cast le_trans hceil h2

/-- **Root WSRPT Optimality Certificate (`main.tex` lines 460–461)**: under `NoForcedIdle inst`,
since `wsrptSchedule` always satisfies Corollary 2.2 gap divisibility (`wsrpt_structured`), if
its TWCT satisfies `noIdleTWCT inst f ≤ ⌈lpObjective inst xStar⌉` for an LP optimum `xStar`, then
`scheduleToBLP inst f` is directly BLP-feasible and globally optimal. -/
theorem wsrpt_root_optimal {inst : EqualLengthInstance} (hNFI : NoForcedIdle inst)
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hopt : ∀ x', LPFeasible inst x' → lpObjective inst xStar ≤ lpObjective inst x')
    {f : Fin inst.horizon → Fin inst.n}
    (hf : ∀ t, wsrptSchedule inst t = some (f t))
    (hceil : (noIdleTWCT inst f : ℤ) ≤ ⌈lpObjective inst xStar⌉) :
    BLPFeasible inst (scheduleToBLP inst f) ∧
      blpObjective inst (scheduleToBLP inst f) = noIdleTWCT inst f ∧
      ∀ x, BLPFeasible inst x →
        blpObjective inst (scheduleToBLP inst f) ≤ blpObjective inst x := by
  obtain ⟨hblp, hobj⟩ := wsrpt_blpFeasible hNFI hf
  have hceil' : (blpObjective inst (scheduleToBLP inst f) : ℤ) ≤ ⌈lpObjective inst xStar⌉ := by
    rw [hobj]; exact hceil
  exact ⟨hblp, hobj,
    rootOptimalityCertificate (fun _ hx ↦ lp_relaxation_lower_bound hopt hx) hceil'⟩

/-- **Root Heuristic Suite Optimality (`main.tex` lines 460–461)**: given an LP relaxation optimum
`xStar`, if any of the three root heuristics (`wsrptSchedule`, `algorithm1Schedule`,
`algorithm2Schedule`) produces a schedule `f` with `noIdleTWCT inst f ≤ ⌈lpObjective inst xStar⌉`,
then `noIdleTWCT inst f` matches the global BLP minimum, and normalizing `f` yields a BLP-feasible
global optimum `xHeur` with `blpObjective inst xHeur ≤ noIdleTWCT inst f`. -/
theorem root_heuristics_optimal {inst : EqualLengthInstance}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hxStar : LPFeasible inst xStar)
    (hopt : ∀ x', LPFeasible inst x' → lpObjective inst xStar ≤ lpObjective inst x')
    {f : Fin inst.horizon → Fin inst.n}
    (hfrom : (∀ t, wsrptSchedule inst t = some (f t)) ∨
      (∀ t, algorithm1Schedule inst xStar t = some (f t)) ∨
      (∀ t, algorithm2Schedule inst xStar t = some (f t)))
    (hceil : (noIdleTWCT inst f : ℤ) ≤ ⌈lpObjective inst xStar⌉) :
    (∀ x, BLPFeasible inst x → noIdleTWCT inst f ≤ blpObjective inst x) ∧
    ∃ xHeur, BLPFeasible inst xHeur ∧ blpObjective inst xHeur ≤ noIdleTWCT inst f ∧
      ∀ x, BLPFeasible inst x → blpObjective inst xHeur ≤ blpObjective inst x := by
  have hNFI := noForcedIdle_of_lpFeasible hxStar
  have hopt_f : ∀ x, BLPFeasible inst x → noIdleTWCT inst f ≤ blpObjective inst x := by
    intro x hx
    have h1 : lpObjective inst xStar ≤ (blpObjective inst x : ℝ) :=
      lp_relaxation_lower_bound hopt hx
    have h2 : ⌈lpObjective inst xStar⌉ ≤ (blpObjective inst x : ℤ) := Int.ceil_le.mpr h1
    exact_mod_cast le_trans hceil h2
  refine ⟨hopt_f, ?_⟩
  rcases hfrom with hwsrpt | halg1 | halg2
  · obtain ⟨hblp, hobj, hglob⟩ := wsrpt_root_optimal hNFI hopt hwsrpt hceil
    exact ⟨scheduleToBLP inst f, hblp, hobj.le, hglob⟩
  · obtain ⟨_, hcard, hrel⟩ := algorithm1_feasible hNFI hxStar
    have hcard' : ∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card =
        inst.p := fun j ↦ by
      have h := hcard j
      have heq : (Finset.univ.filter fun t : Fin inst.horizon ↦
          algorithm1Schedule inst xStar t = some j) =
          Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j := by
        ext t; simp [halg1 t]
      rwa [← heq]
    have hrel' : ∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1 :=
      fun t ↦ hrel t (f t) (halg1 t)
    obtain ⟨_, hblp, _, hobj, htwct⟩ := normalizeStructuredSchedule_spec hNFI hcard' hrel'
    have hceil' :
        (blpObjective inst (scheduleToBLP inst (normalizeStructuredSchedule inst f)) : ℤ) ≤
          ⌈lpObjective inst xStar⌉ := by
      rw [hobj]
      exact le_trans (Int.ofNat_le.mpr htwct) hceil
    exact ⟨scheduleToBLP inst (normalizeStructuredSchedule inst f), hblp, hobj ▸ htwct,
      rootOptimalityCertificate (fun _ hx ↦ lp_relaxation_lower_bound hopt hx) hceil'⟩
  · obtain ⟨_, hcard, hrel⟩ := algorithm2_feasible hNFI hxStar
    have hcard' : ∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card =
        inst.p := fun j ↦ by
      have h := hcard j
      have heq : (Finset.univ.filter fun t : Fin inst.horizon ↦
          algorithm2Schedule inst xStar t = some j) =
          Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j := by
        ext t; simp [halg2 t]
      rwa [← heq]
    have hrel' : ∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1 :=
      fun t ↦ hrel t (f t) (halg2 t)
    obtain ⟨_, hblp, _, hobj, htwct⟩ := normalizeStructuredSchedule_spec hNFI hcard' hrel'
    have hceil' :
        (blpObjective inst (scheduleToBLP inst (normalizeStructuredSchedule inst f)) : ℤ) ≤
          ⌈lpObjective inst xStar⌉ := by
      rw [hobj]
      exact le_trans (Int.ofNat_le.mpr htwct) hceil
    exact ⟨scheduleToBLP inst (normalizeStructuredSchedule inst f), hblp, hobj ▸ htwct,
      rootOptimalityCertificate (fun _ hx ↦ lp_relaxation_lower_bound hopt hx) hceil'⟩

/-- Number of preemptions in a no-idle schedule `f : Fin inst.horizon → Fin inst.n`
(`main.tex` line 491): total adjacent job-switches minus the `n - 1` switches needed when all
`n` jobs run contiguously. -/
@[expose] def preemptionCount (inst : EqualLengthInstance)
    (f : Fin inst.horizon → Fin inst.n) : ℕ :=
  (Finset.univ.filter fun t : Fin (inst.horizon - 1) ↦
    f ⟨t.val, by omega⟩ ≠ f ⟨t.val + 1, by omega⟩).card - (inst.n - 1)

lemma preemptionCount_def (inst : EqualLengthInstance) (f : Fin inst.horizon → Fin inst.n) :
    preemptionCount inst f =
      (Finset.univ.filter fun t : Fin (inst.horizon - 1) ↦
        f ⟨t.val, by omega⟩ ≠ f ⟨t.val + 1, by omega⟩).card - (inst.n - 1) :=
  rfl

/-- Preemption count of the decoded schedule `blpToSchedule inst x` (`main.tex` line 491). -/
@[expose] noncomputable def schedulePreemptionCount (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : ℕ :=
  preemptionCount inst (blpToSchedule inst x)

lemma schedulePreemptionCount_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    schedulePreemptionCount inst x = preemptionCount inst (blpToSchedule inst x) :=
  rfl

/-- Lexicographic optimality preorder `(blpObjective, schedulePreemptionCount)` (`main.tex`
line 491): `bnbLe inst x₁ x₂` holds iff `x₁` has strictly lower BLP objective or ties with
`x₂` on objective while having no more preemptions. -/
@[expose] def bnbLe (inst : EqualLengthInstance)
    (x₁ x₂ : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : Prop :=
  blpObjective inst x₁ < blpObjective inst x₂ ∨
    (blpObjective inst x₁ = blpObjective inst x₂ ∧
      schedulePreemptionCount inst x₁ ≤ schedulePreemptionCount inst x₂)

lemma bnbLe_def (inst : EqualLengthInstance)
    (x₁ x₂ : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    bnbLe inst x₁ x₂ =
      (blpObjective inst x₁ < blpObjective inst x₂ ∨
        (blpObjective inst x₁ = blpObjective inst x₂ ∧
          schedulePreemptionCount inst x₁ ≤ schedulePreemptionCount inst x₂)) :=
  rfl

lemma bnbLe_iff (inst : EqualLengthInstance)
    (x₁ x₂ : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    bnbLe inst x₁ x₂ ↔
      blpObjective inst x₁ ≤ blpObjective inst x₂ ∧
        (blpObjective inst x₁ = blpObjective inst x₂ →
          schedulePreemptionCount inst x₁ ≤ schedulePreemptionCount inst x₂) := by
  dsimp only [bnbLe]
  constructor
  · rintro (hlt | ⟨heq, hle⟩)
    · exact ⟨hlt.le, fun h ↦ absurd h hlt.ne⟩
    · exact ⟨heq.le, fun _ ↦ hle⟩
  · rintro ⟨hle, himp⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, himp heq⟩

private lemma bnbLe_refl (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : bnbLe inst x x :=
  Or.inr ⟨rfl, le_rfl⟩

private lemma bnbLe_trans {inst : EqualLengthInstance}
    {x₁ x₂ x₃ : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (h12 : bnbLe inst x₁ x₂) (h23 : bnbLe inst x₂ x₃) : bnbLe inst x₁ x₃ := by
  rcases h12 with hlt12 | ⟨heq12, hle12⟩
  · rcases h23 with hlt23 | ⟨heq23, _⟩
    · exact Or.inl (lt_trans hlt12 hlt23)
    · exact Or.inl (heq23 ▸ hlt12)
  · rcases h23 with hlt23 | ⟨heq23, hle23⟩
    · exact Or.inl (heq12 ▸ hlt23)
    · exact Or.inr ⟨heq12.trans heq23, le_trans hle12 hle23⟩

/-- Lexicographic incumbent preference (`main.tex` lines 462, 491): prefers strictly lower BLP
objective `blpObjective`, breaking equal-objective ties in favor of fewer preemptions. -/
@[expose] noncomputable def bnbBetter (inst : EqualLengthInstance)
    (xNew xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : Bool :=
  decide (blpObjective inst xNew < blpObjective inst xBest ∨
    (blpObjective inst xNew = blpObjective inst xBest ∧
      schedulePreemptionCount inst xNew < schedulePreemptionCount inst xBest))

lemma bnbBetter_def (inst : EqualLengthInstance)
    (xNew xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    bnbBetter inst xNew xBest =
      decide (blpObjective inst xNew < blpObjective inst xBest ∨
        (blpObjective inst xNew = blpObjective inst xBest ∧
          schedulePreemptionCount inst xNew < schedulePreemptionCount inst xBest)) :=
  rfl

private lemma bnbLe_of_bnbBetter {inst : EqualLengthInstance}
    {xNew xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (h : bnbBetter inst xNew xBest = true) : bnbLe inst xNew xBest := by
  dsimp only [bnbBetter] at h
  rcases of_decide_eq_true h with hlt | ⟨heq, hlt_c⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_of_lt hlt_c⟩

private lemma bnbLe_of_not_bnbBetter {inst : EqualLengthInstance}
    {xNew xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (h : bnbBetter inst xNew xBest = false) : bnbLe inst xBest xNew := by
  dsimp only [bnbBetter] at h
  have hnot := of_decide_eq_false h
  rw [not_or, not_and, not_lt, not_lt] at hnot
  rcases lt_or_eq_of_le hnot.1 with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, hnot.2 heq.symm⟩

/-- Tie-preserving node pruning condition (`main.tex` lines 464, 491): a node with LP relaxation
solution `xStar` can be pruned against incumbent `xBest` iff either `xBest` strictly beats the LP
bound (`(blpObjective inst xBest : ℝ) < lpObjective inst xStar`) or `xBest` matches the LP bound
with zero preemptions (`schedulePreemptionCount inst xBest = 0`). -/
@[expose] def bnbCanPrune (inst : EqualLengthInstance)
    (xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : Prop :=
  (blpObjective inst xBest : ℝ) < lpObjective inst xStar ∨
    ((blpObjective inst xBest : ℝ) ≤ lpObjective inst xStar ∧
      schedulePreemptionCount inst xBest = 0)

lemma bnbCanPrune_def (inst : EqualLengthInstance)
    (xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    bnbCanPrune inst xBest xStar =
      ((blpObjective inst xBest : ℝ) < lpObjective inst xStar ∨
        ((blpObjective inst xBest : ℝ) ≤ lpObjective inst xStar ∧
          schedulePreemptionCount inst xBest = 0)) :=
  rfl

/-- **Section 4.4 Branching Partition (`main.tex` line 462)**: branching on any variable
`v = (j, k, t)` into $x_v = 0$ and $x_v = 1$ partitions `BLPFeasibleWith inst cs` into two
disjoint subproblems whose union is `BLPFeasibleWith inst cs`. -/
theorem branchOnVariable_partition (inst : EqualLengthInstance) (cs : List (BnBConstraint inst))
    (v : BLPVar inst) (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    let c0 : BnBConstraint inst := ⟨v, 0, Nat.zero_le 1⟩
    let c1 : BnBConstraint inst := ⟨v, 1, le_rfl⟩
    (BLPFeasibleWith inst cs x ↔
      BLPFeasibleWith inst (c0 :: cs) x ∨ BLPFeasibleWith inst (c1 :: cs) x) ∧
    ¬ (BLPFeasibleWith inst (c0 :: cs) x ∧ BLPFeasibleWith inst (c1 :: cs) x) := by
  intro c0 c1
  refine ⟨⟨fun hx ↦ ?_, ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · have hbound : x v.1 v.2.1 v.2.2 ≤ 1 := hx.1.2 v.1 v.2.1 v.2.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbound with hv0 | hv1
    · left
      refine ⟨hx.1, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hv0
      · exact hx.2 c hc'
    · right
      refine ⟨hx.1, fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hv1
      · exact hx.2 c hc'
  · rintro (h0 | h1)
    · exact ⟨h0.1, fun c hc ↦ h0.2 c (List.mem_cons_of_mem c0 hc)⟩
    · exact ⟨h1.1, fun c hc ↦ h1.2 c (List.mem_cons_of_mem c1 hc)⟩
  · have hv0 : x v.1 v.2.1 v.2.2 = 0 := h0.2 c0 List.mem_cons_self
    have hv1 : x v.1 v.2.1 v.2.2 = 1 := h1.2 c1 List.mem_cons_self
    omega

/-- **Section 4.4 Pruning Soundness (`main.tex` line 464)**: if a Branch-and-Bound node's LP
relaxation lower bound `lbNode` satisfies `(ub : ℝ) ≤ lbNode` for an incumbent `BLPFeasible`
solution of objective `ub`, no BLP solution in that node's subtree can strictly improve `ub`. -/
theorem bnbPruning_sound {inst : EqualLengthInstance} {cs : List (BnBConstraint inst)}
    {lbNode : ℝ} (hlb : ∀ x', LPFeasibleWith inst cs x' → lbNode ≤ lpObjective inst x')
    {ub : ℕ} (hprune : (ub : ℝ) ≤ lbNode)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasibleWith inst cs x) :
    ub ≤ blpObjective inst x := by
  have hlp : LPFeasibleWith inst cs (fun j k t ↦ (x j k t : ℝ)) :=
    ⟨hx.1.1, fun c hc ↦ Nat.cast_inj.mpr (hx.2 c hc)⟩
  have h1 := hlb _ hlp
  rw [lpObjective_cast_eq_blpObjective] at h1
  exact_mod_cast le_trans hprune h1

/-- **Tie-Preserving Pruning Soundness (`main.tex` lines 464, 491)**: whenever
`bnbCanPrune inst xBest xStar` holds for an LP-optimal node solution `xStar`, `xBest` is
lexicographically at least as good (`bnbLe`) as every BLP-feasible solution in the subtree. -/
theorem bnbPruning_sound_le {inst : EqualLengthInstance} {cs : List (BnBConstraint inst)}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hlb : ∀ x', LPFeasibleWith inst cs x' → lpObjective inst xStar ≤ lpObjective inst x')
    {xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hprune : bnbCanPrune inst xBest xStar)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasibleWith inst cs x) :
    bnbLe inst xBest x := by
  have hlp : LPFeasibleWith inst cs (fun j k t ↦ (x j k t : ℝ)) :=
    ⟨hx.1.1, fun c hc ↦ Nat.cast_inj.mpr (hx.2 c hc)⟩
  have h1 := hlb _ hlp
  rw [lpObjective_cast_eq_blpObjective] at h1
  rcases hprune with hlt | ⟨hle, hz⟩
  · left
    exact_mod_cast lt_of_lt_of_le hlt h1
  · have hle_obj : blpObjective inst xBest ≤ blpObjective inst x := by
      exact_mod_cast le_trans hle h1
    rcases lt_or_eq_of_le hle_obj with hlt_obj | heq_obj
    · exact Or.inl hlt_obj
    · exact Or.inr ⟨heq_obj, hz ▸ Nat.zero_le _⟩

private lemma continuous_coord (inst : EqualLengthInstance) (j : Fin inst.n) (k : Fin inst.p)
    (t : Fin inst.horizon) :
    Continuous (fun x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ ↦ x j k t) := by
  fun_prop

private lemma lpObjective_continuous (inst : EqualLengthInstance) :
    Continuous (lpObjective inst) := by
  have heq : lpObjective inst = fun x ↦
      ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
        (if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0) * x j k t :=
    funext (lpObjective_def inst)
  rw [heq]
  refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun k _ ↦
    continuous_finsetSum _ fun t _ ↦ ?_
  exact continuous_const.mul (continuous_coord inst j k t)

private lemma lpSet_isCompact (inst : EqualLengthInstance) (cs : List (BnBConstraint inst)) :
    IsCompact {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | LPFeasibleWith inst cs x} := by
  let box : Set (Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | LPFeasibleWith inst cs x} ⊆
      box := by
    intro x hx j _ k _ t _
    refine ⟨hx.1.2.2.2.1 j k t, ?_⟩
    have hle : x j k t ≤ ∑ t' : Fin inst.horizon, x j k t' :=
      Finset.single_le_sum (fun t' _ ↦ hx.1.2.2.2.1 j k t') (Finset.mem_univ t)
    linarith [hx.1.1 j k]
  have hclosed_lp :
      IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | LPFeasible inst x} := by
    have h1 : IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
        ∀ j k, ∑ t : Fin inst.horizon, x j k t = 1} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun j ↦ ?_
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ ?_
      exact isClosed_eq (continuous_finsetSum _ fun t _ ↦ continuous_coord inst j k t)
        continuous_const
    have h2 : IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
        ∀ t, ∑ j : Fin inst.n, ∑ k : Fin inst.p, x j k t = 1} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun t ↦ ?_
      exact isClosed_eq (continuous_finsetSum _ fun j _ ↦
        continuous_finsetSum _ fun k _ ↦ continuous_coord inst j k t) continuous_const
    have h3 : IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
        ∀ (j : Fin inst.n) (k : Fin inst.p) (hk : k.val + 1 < inst.p)
          (a : Fin inst.n) (b : Fin inst.p),
          ∑ t ∈ tSubset inst a b,
            (if h : t.val + 1 < inst.horizon then x j ⟨k.val + 1, hk⟩ ⟨t.val + 1, h⟩ else 0) ≤
          ∑ t ∈ tSubset inst a b, x j k t} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun j ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun k ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun hk ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun a ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun b ↦ ?_
      refine isClosed_le (continuous_finsetSum _ fun t _ ↦ ?_)
        (continuous_finsetSum _ fun t _ ↦ continuous_coord inst j k t)
      split_ifs with h
      · exact continuous_coord inst j ⟨k.val + 1, hk⟩ ⟨t.val + 1, h⟩
      · exact continuous_const
    have h4 : IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
        ∀ j k t, 0 ≤ x j k t} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun j ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun k ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun t ↦ ?_
      exact isClosed_le continuous_const (continuous_coord inst j k t)
    have h5 : IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
        ∀ j k t, 0 < x j k t → IsValidPartSlot inst j k t} := by
      rw [Set.ofPred_forall]; refine isClosed_iInter fun j ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun k ↦ ?_
      rw [Set.ofPred_forall]; refine isClosed_iInter fun t ↦ ?_
      by_cases hv : IsValidPartSlot inst j k t
      · have heq : {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
            0 < x j k t → IsValidPartSlot inst j k t} = Set.univ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact fun _ ↦ hv
        rw [heq]; exact isClosed_univ
      · have heq : {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
            0 < x j k t → IsValidPartSlot inst j k t} = {x | x j k t ≤ 0} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun h ↦ not_lt.mp fun hlt ↦ hv (h hlt), fun hle hlt ↦ absurd hlt (not_lt.mpr hle)⟩
        rw [heq]; exact isClosed_le (continuous_coord inst j k t) continuous_const
    have hset : {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | LPFeasible inst x} =
        {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
          ∀ j k, ∑ t : Fin inst.horizon, x j k t = 1} ∩
        ({x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
          ∀ t, ∑ j : Fin inst.n, ∑ k : Fin inst.p, x j k t = 1} ∩
        ({x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
          ∀ (j : Fin inst.n) (k : Fin inst.p) (hk : k.val + 1 < inst.p)
            (a : Fin inst.n) (b : Fin inst.p),
          ∑ t ∈ tSubset inst a b,
            (if h : t.val + 1 < inst.horizon then x j ⟨k.val + 1, hk⟩ ⟨t.val + 1, h⟩ else 0) ≤
          ∑ t ∈ tSubset inst a b, x j k t} ∩
        ({x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | ∀ j k t, 0 ≤ x j k t} ∩
          {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
            ∀ j k t, 0 < x j k t → IsValidPartSlot inst j k t}))) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, lpFeasible_iff]
    rw [hset]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hclosed_cs : IsClosed {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
      ∀ c ∈ cs, x c.var.1 c.var.2.1 c.var.2.2 = (c.val : ℝ)} := by
    have heq : {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
        ∀ c ∈ cs, x c.var.1 c.var.2.1 c.var.2.2 = (c.val : ℝ)} =
        ⋂ c ∈ cs, {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
          x c.var.1 c.var.2.1 c.var.2.2 = (c.val : ℝ)} := by
      ext x; simp
    rw [heq]
    refine isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq (continuous_coord inst c.var.1 c.var.2.1 c.var.2.2) continuous_const
  have hset_all :
      {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | LPFeasibleWith inst cs x} =
      {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ | LPFeasible inst x} ∩
        {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ |
          ∀ c ∈ cs, x c.var.1 c.var.2.1 c.var.2.2 = (c.val : ℝ)} := by
    ext x; simp [LPFeasibleWith]
  rw [hset_all]
  exact hbox.of_isClosed_subset (hclosed_lp.inter hclosed_cs) hsub

/-- **Node LP Relaxation Solver (`main.tex` lines 460–464)**: returns an optimal LP relaxation
solution `some xStar` minimizing `lpObjective inst` over the compact polytope
`LPFeasibleWith inst cs`, or `none` when the node LP is infeasible. -/
noncomputable def solveNodeLP (inst : EqualLengthInstance) (cs : List (BnBConstraint inst)) :
    Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :=
  @dite _ (∃ x, LPFeasibleWith inst cs x) (Classical.propDecidable _)
    (fun hne ↦
      have hex := (lpSet_isCompact inst cs).exists_isMinOn hne
        (lpObjective_continuous inst).continuousOn
      some hex.choose)
    (fun _ ↦ none)

/-- Specification of `solveNodeLP`: when `some xStar` is returned, `xStar` is LP-feasible at node
`cs` and achieves the minimum LP relaxation objective `lpObjective inst xStar`. -/
theorem solveNodeLP_spec {inst : EqualLengthInstance} {cs : List (BnBConstraint inst)}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (h : solveNodeLP inst cs = some xStar) :
    LPFeasibleWith inst cs xStar ∧
      ∀ x', LPFeasibleWith inst cs x' → lpObjective inst xStar ≤ lpObjective inst x' := by
  dsimp only [solveNodeLP] at h
  split_ifs at h with hne
  cases h
  have hspec := ((lpSet_isCompact inst cs).exists_isMinOn hne
    (lpObjective_continuous inst).continuousOn).choose_spec
  exact ⟨hspec.1, fun x' hx' ↦ hspec.2 hx'⟩

/-- `solveNodeLP inst cs = none` iff the node LP relaxation is infeasible. -/
theorem solveNodeLP_none_iff (inst : EqualLengthInstance) (cs : List (BnBConstraint inst)) :
    solveNodeLP inst cs = none ↔ ¬ ∃ x, LPFeasibleWith inst cs x := by
  dsimp only [solveNodeLP]
  split_ifs with hne <;> simp [hne]

/-- **Largest-Fractional Variable Selection (`main.tex` line 462)**: selects an unfixed variable
`(j, k, t)` with $0 < x^\star_{jkt} < 1$ maximizing $x^\star_{jkt}$, or `none` when `xStar` is
integral on `[0, 1]`. -/
noncomputable def selectBranchVar (inst : EqualLengthInstance)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : Option (BLPVar inst) :=
  let fracVars := Finset.univ.filter fun v : BLPVar inst ↦
    0 < xStar v.1 v.2.1 v.2.2 ∧ xStar v.1 v.2.1 v.2.2 < 1
  @dite _ fracVars.Nonempty (Classical.propDecidable _)
    (fun hne ↦
      some (Finset.exists_max_image fracVars (fun v ↦ xStar v.1 v.2.1 v.2.2) hne).choose)
    (fun _ ↦ none)

private lemma selectBranchVar_spec {inst : EqualLengthInstance}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ} {v : BLPVar inst}
    (hv : selectBranchVar inst xStar = some v) :
    0 < xStar v.1 v.2.1 v.2.2 ∧ xStar v.1 v.2.1 v.2.2 < 1 ∧
      ∀ w : BLPVar inst, 0 < xStar w.1 w.2.1 w.2.2 → xStar w.1 w.2.1 w.2.2 < 1 →
        xStar w.1 w.2.1 w.2.2 ≤ xStar v.1 v.2.1 v.2.2 := by
  dsimp only [selectBranchVar] at hv
  split_ifs at hv with hne
  cases hv
  have hspec :=
    (Finset.exists_max_image _ (fun w : BLPVar inst ↦ xStar w.1 w.2.1 w.2.2) hne).choose_spec
  have hmem := Finset.mem_filter.mp hspec.1
  exact ⟨hmem.2.1, hmem.2.2, fun w hw1 hw2 ↦
    hspec.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw1, hw2⟩)⟩

private lemma selectBranchVar_none_iff (inst : EqualLengthInstance)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    selectBranchVar inst xStar = none ↔
      ∀ j k t, ¬ (0 < xStar j k t ∧ xStar j k t < 1) := by
  dsimp only [selectBranchVar]
  split_ifs with hne
  · simp only [false_iff, not_forall, not_not]
    rcases hne with ⟨v, hv⟩
    exact ⟨v.1, v.2.1, v.2.2, (Finset.mem_filter.mp hv).2⟩
  · simp only [true_iff]
    intro j k t hfrac
    apply hne
    exact ⟨(j, k, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfrac⟩⟩

/-- Set of BLP variables already fixed by branching constraints `cs`. -/
def fixedBLPVars (inst : EqualLengthInstance) (cs : List (BnBConstraint inst)) :
    Finset (BLPVar inst) :=
  (cs.map BnBConstraint.var).toFinset

/-- Number of unfixed BLP decision variables at node `cs` (termination measure for
Branch-and-Bound). -/
def unfixedVarCount (inst : EqualLengthInstance) (cs : List (BnBConstraint inst)) : ℕ :=
  (Finset.univ \ fixedBLPVars inst cs).card

/-- Adding a branching constraint on any unfixed variable `v ∉ fixedBLPVars inst cs` strictly
decreases `unfixedVarCount`. -/
lemma unfixedVarCount_cons_lt_of_not_mem {inst : EqualLengthInstance}
    {cs : List (BnBConstraint inst)} {v : BLPVar inst} (hv : v ∉ fixedBLPVars inst cs)
    (b : ℕ) (hb : b ≤ 1) :
    unfixedVarCount inst (⟨v, b, hb⟩ :: cs) < unfixedVarCount inst cs := by
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, fixedBLPVars, List.map_cons,
      List.toFinset_cons, Finset.mem_insert, not_or] at hw ⊢
    exact hw.2
  · intro hsub
    have hv_in : v ∈ Finset.univ \ fixedBLPVars inst cs :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    have hv_in' := hsub hv_in
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, fixedBLPVars, List.map_cons,
      List.toFinset_cons, Finset.mem_insert, true_or, not_true_eq_false] at hv_in'

private lemma selectBranchVar_not_mem {inst : EqualLengthInstance}
    {cs : List (BnBConstraint inst)}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : LPFeasibleWith inst cs xStar) {v : BLPVar inst}
    (hv : selectBranchVar inst xStar = some v) :
    v ∉ fixedBLPVars inst cs := by
  have hv_frac := selectBranchVar_spec hv
  intro hmem
  rw [fixedBLPVars, List.mem_toFinset, List.mem_map] at hmem
  rcases hmem with ⟨c, hc_mem, rfl⟩
  have hval := hLP.2 c hc_mem
  have hcb := c.hval
  have h01 : c.val = 0 ∨ c.val = 1 := by omega
  rcases h01 with h0 | h1
  · rw [h0] at hval; norm_num at hval; linarith [hv_frac.1]
  · rw [h1] at hval; norm_num at hval; linarith [hv_frac.2.1]

/-- Branching on a fractional variable `v` strictly decreases `unfixedVarCount`. -/
lemma unfixedVarCount_cons_lt {inst : EqualLengthInstance}
    {cs : List (BnBConstraint inst)}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : LPFeasibleWith inst cs xStar) {v : BLPVar inst}
    (hv : selectBranchVar inst xStar = some v) (b : ℕ) (hb : b ≤ 1) :
    unfixedVarCount inst (⟨v, b, hb⟩ :: cs) < unfixedVarCount inst cs :=
  unfixedVarCount_cons_lt_of_not_mem (selectBranchVar_not_mem hLP hv) b hb

/-- Fallback variable selection for tie-preserving Branch-and-Bound (`main.tex` line 491): when
the node LP solution is integral (`selectBranchVar inst xStar = none`) yet a positive-preemption
incumbent matches the LP lower bound, selects an arbitrary unfixed BLP variable `(j, k, t)` to
search for equal-objective schedules with fewer preemptions, or `none` when all variables are fixed
in `cs`. -/
noncomputable def selectTieBranchVar (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) : Option (BLPVar inst) :=
  let unfixed := Finset.univ \ fixedBLPVars inst cs
  @dite _ unfixed.Nonempty (Classical.propDecidable _)
    (fun hne ↦ some hne.choose)
    (fun _ ↦ none)

private lemma selectTieBranchVar_not_mem {inst : EqualLengthInstance}
    {cs : List (BnBConstraint inst)} {v : BLPVar inst}
    (hv : selectTieBranchVar inst cs = some v) :
    v ∉ fixedBLPVars inst cs := by
  dsimp only [selectTieBranchVar] at hv
  split_ifs at hv with hne
  cases hv
  exact (Finset.mem_sdiff.mp hne.choose_spec).2

private lemma selectTieBranchVar_none_iff (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) :
    selectTieBranchVar inst cs = none ↔ ∀ v : BLPVar inst, v ∈ fixedBLPVars inst cs := by
  dsimp only [selectTieBranchVar]
  split_ifs with hne
  · simp only [false_iff, not_forall]
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, (Finset.mem_sdiff.mp hv).2⟩
  · simp only [true_iff]
    intro v
    by_contra hnot
    exact hne ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩⟩

/-- Branching on an unfixed tie-breaking variable `v` strictly decreases `unfixedVarCount`. -/
lemma unfixedVarCount_cons_lt_of_selectTie {inst : EqualLengthInstance}
    {cs : List (BnBConstraint inst)} {v : BLPVar inst}
    (hv : selectTieBranchVar inst cs = some v) (b : ℕ) (hb : b ≤ 1) :
    unfixedVarCount inst (⟨v, b, hb⟩ :: cs) < unfixedVarCount inst cs :=
  unfixedVarCount_cons_lt_of_not_mem (selectTieBranchVar_not_mem hv) b hb

/-- Updates the node incumbent `inc` with candidate Boolean vector `xCand` when `xCand` satisfies
`BLPFeasibleWith inst cs` and improves `bnbBetter`. -/
noncomputable def tryCandidate (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst))
    (xCand : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)) :
    Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :=
  @dite _ (BLPFeasibleWith inst cs xCand) (Classical.propDecidable _)
    (fun _ ↦
      match inc with
      | none => some xCand
      | some xBest =>
        if bnbBetter inst xCand xBest then some xCand else some xBest)
    (fun _ ↦ inc)

private lemma tryCandidate_isSome (inst : EqualLengthInstance) (cs : List (BnBConstraint inst))
    (xCand : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)
    (xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    (tryCandidate inst cs xCand (some xBest)).isSome := by
  dsimp only [tryCandidate]
  split_ifs <;> simp

private lemma tryCandidate_sound (inst : EqualLengthInstance) (cs : List (BnBConstraint inst))
    (xCand : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    (hinc : ∀ xBest, inc = some xBest → BLPFeasible inst xBest) :
    ∀ xOut, tryCandidate inst cs xCand inc = some xOut →
      BLPFeasible inst xOut ∧
      ∀ xPrev, inc = some xPrev → bnbLe inst xOut xPrev := by
  intro xOut hT
  dsimp only [tryCandidate] at hT
  split_ifs at hT with hfeas
  · cases hinc_eq : inc with
    | none =>
      rw [hinc_eq] at hT
      cases hT
      exact ⟨hfeas.1, fun _ hP ↦ by cases hP⟩
    | some xPrev =>
      rw [hinc_eq] at hT
      dsimp only at hT
      split_ifs at hT with hbet
      · cases hT
        refine ⟨hfeas.1, fun xP hP ↦ ?_⟩
        cases hP
        exact bnbLe_of_bnbBetter hbet
      · cases hT
        refine ⟨hinc xOut hinc_eq, fun xP hP ↦ ?_⟩
        cases hP
        exact bnbLe_refl inst xOut
  · exact ⟨hinc xOut hT, fun xPrev hP ↦ by rw [hT] at hP; cases hP; exact bnbLe_refl inst xOut⟩

private lemma tryCandidate_le_of_feasible (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst))
    {xCand : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hcand : BLPFeasibleWith inst cs xCand)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)) :
    ∃ xOut, tryCandidate inst cs xCand inc = some xOut ∧
      bnbLe inst xOut xCand := by
  dsimp only [tryCandidate]
  rw [dite_eq_left hcand]
  cases inc with
  | none => exact ⟨xCand, rfl, bnbLe_refl inst xCand⟩
  | some xBest =>
    dsimp only
    split_ifs with hbet
    · exact ⟨xCand, rfl, bnbLe_refl inst xCand⟩
    · exact ⟨xBest, rfl, bnbLe_of_not_bnbBetter (Bool.eq_false_iff.mpr hbet)⟩

/-- Converts a partial schedule `Fin inst.horizon → Option (Fin inst.n)` into a total schedule
by defaulting unscheduled slots to job `0`. -/
noncomputable def extractTotalSchedule (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n)) : Fin inst.horizon → Fin inst.n :=
  fun t ↦ (u t).getD ⟨0, inst.hn⟩

/-- **Node Heuristic Runner (`main.tex` lines 460–462)**: runs `Algorithm 1` and `Algorithm 2`
(normalized via Corollary 2.2 `normalizeStructuredSchedule` when integral jobs introduce
non-`p`-multiple gaps) on the node LP solution `xStar` (plus `WSRPT` at the root node and direct
integer rounding when `xStar` is integral), updating the incumbent under `bnbBetter`. -/
noncomputable def runNodeHeuristics (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)) :
    Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :=
  let inc0 := tryCandidate inst cs (roundIntegralLP inst xStar) inc
  let alg1Cand := scheduleToBLP inst
    (normalizeStructuredSchedule inst (extractTotalSchedule inst (algorithm1Schedule inst xStar)))
  let inc1 := tryCandidate inst cs alg1Cand inc0
  let alg2Cand := scheduleToBLP inst
    (normalizeStructuredSchedule inst (extractTotalSchedule inst (algorithm2Schedule inst xStar)))
  let inc2 := tryCandidate inst cs alg2Cand inc1
  if isRoot then
    tryCandidate inst cs
      (scheduleToBLP inst (extractTotalSchedule inst (wsrptSchedule inst))) inc2
  else
    inc2

private lemma runNodeHeuristics_isSome (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    (runNodeHeuristics inst cs isRoot xStar (some xBest)).isSome := by
  dsimp only [runNodeHeuristics]
  obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp
    (tryCandidate_isSome inst cs (roundIntegralLP inst xStar) xBest)
  rw [hx0]
  obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp
    (tryCandidate_isSome inst cs (scheduleToBLP inst (normalizeStructuredSchedule inst
      (extractTotalSchedule inst (algorithm1Schedule inst xStar)))) x0)
  rw [hx1]
  obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.mp
    (tryCandidate_isSome inst cs (scheduleToBLP inst (normalizeStructuredSchedule inst
      (extractTotalSchedule inst (algorithm2Schedule inst xStar)))) x1)
  rw [hx2]
  cases isRoot
  · simp
  · exact tryCandidate_isSome inst cs
      (scheduleToBLP inst (extractTotalSchedule inst (wsrptSchedule inst))) x2

private lemma runNodeHeuristics_sound (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    (hinc : ∀ xBest, inc = some xBest → BLPFeasible inst xBest) :
    ∀ xOut, runNodeHeuristics inst cs isRoot xStar inc = some xOut →
      BLPFeasible inst xOut ∧
      ∀ xPrev, inc = some xPrev → bnbLe inst xOut xPrev := by
  dsimp only [runNodeHeuristics]
  let alg1Cand := scheduleToBLP inst
    (normalizeStructuredSchedule inst (extractTotalSchedule inst (algorithm1Schedule inst xStar)))
  let alg2Cand := scheduleToBLP inst
    (normalizeStructuredSchedule inst (extractTotalSchedule inst (algorithm2Schedule inst xStar)))
  have hs0 := tryCandidate_sound inst cs (roundIntegralLP inst xStar) inc hinc
  have hs1 := tryCandidate_sound inst cs alg1Cand _ (fun x h ↦ (hs0 x h).1)
  have hs2 := tryCandidate_sound inst cs alg2Cand _ (fun x h ↦ (hs1 x h).1)
  intro xOut hR
  cases isRoot
  · obtain ⟨hf2, hle2⟩ := hs2 xOut hR
    refine ⟨hf2, fun xPrev hP ↦ ?_⟩
    obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp
      (tryCandidate_isSome inst cs (roundIntegralLP inst xStar) xPrev)
    rw [← hP] at hx0
    obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp (tryCandidate_isSome inst cs alg1Cand x0)
    rw [← hx0] at hx1
    exact bnbLe_trans (hle2 x1 hx1)
      (bnbLe_trans ((hs1 x1 hx1).2 x0 hx0) ((hs0 x0 hx0).2 xPrev hP))
  · have hs3 := tryCandidate_sound inst cs
      (scheduleToBLP inst (extractTotalSchedule inst (wsrptSchedule inst)))
      _ (fun x h ↦ (hs2 x h).1)
    obtain ⟨hf3, hle3⟩ := hs3 xOut hR
    refine ⟨hf3, fun xPrev hP ↦ ?_⟩
    obtain ⟨x0, hx0⟩ := Option.isSome_iff_exists.mp
      (tryCandidate_isSome inst cs (roundIntegralLP inst xStar) xPrev)
    rw [← hP] at hx0
    obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp (tryCandidate_isSome inst cs alg1Cand x0)
    rw [← hx0] at hx1
    obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.mp (tryCandidate_isSome inst cs alg2Cand x1)
    rw [← hx1] at hx2
    exact bnbLe_trans (hle3 x2 hx2)
      (bnbLe_trans ((hs2 x2 hx2).2 x1 hx1)
        (bnbLe_trans ((hs1 x1 hx1).2 x0 hx0) ((hs0 x0 hx0).2 xPrev hP)))

private lemma roundIntegralLP_cast_eq_of_integral (inst : EqualLengthInstance)
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : LPFeasible inst xStar) (hint : selectBranchVar inst xStar = none) :
    ∀ j k t, ((roundIntegralLP inst xStar j k t : ℕ) : ℝ) = xStar j k t := by
  have hno_frac := (selectBranchVar_none_iff inst xStar).mp hint
  intro j k t
  have h0 := hLP.2.2.2.1 j k t
  have h1 : xStar j k t ≤ 1 := by
    have hle : xStar j k t ≤ ∑ t' : Fin inst.horizon, xStar j k t' :=
      Finset.single_le_sum (fun t' _ ↦ hLP.2.2.2.1 j k t') (Finset.mem_univ t)
    linarith [hLP.1 j k]
  have h01 : xStar j k t = 0 ∨ xStar j k t = 1 := by
    by_cases hpos : 0 < xStar j k t
    · by_cases hlt : xStar j k t < 1
      · exact absurd ⟨hpos, hlt⟩ (hno_frac j k t)
      · exact Or.inr (le_antisymm h1 (not_lt.mp hlt))
    · exact Or.inl (le_antisymm (not_lt.mp hpos) h0)
  rw [roundIntegralLP_apply]
  rcases h01 with hz | ho
  · simp [hz]
  · simp [ho]

private lemma roundIntegralLP_feasible_of_integral {inst : EqualLengthInstance}
    {cs : List (BnBConstraint inst)}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : LPFeasibleWith inst cs xStar) (hint : selectBranchVar inst xStar = none) :
    BLPFeasibleWith inst cs (roundIntegralLP inst xStar) ∧
      (blpObjective inst (roundIntegralLP inst xStar) : ℝ) = lpObjective inst xStar := by
  have hcast_eq := roundIntegralLP_cast_eq_of_integral inst hLP.1 hint
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j k; simp only [hcast_eq]; exact hLP.1.1 j k
    · intro t; simp only [hcast_eq]; exact hLP.1.2.1 t
    · intro j k hk a b; simp only [hcast_eq]; exact hLP.1.2.2.1 j k hk a b
    · intro j k t; exact Nat.cast_nonneg _
    · intro j k t hpos; dsimp only at hpos; rw [hcast_eq] at hpos; exact hLP.1.2.2.2.2 j k t hpos
  · intro j k t
    rw [roundIntegralLP_apply]
    split_ifs <;> decide
  · intro c hc
    have h1 : ((roundIntegralLP inst xStar c.var.1 c.var.2.1 c.var.2.2 : ℕ) : ℝ) =
        (c.val : ℝ) := by
      rw [hcast_eq]; exact hLP.2 c hc
    exact Nat.cast_inj.mp h1
  · rw [← lpObjective_cast_eq_blpObjective, lpObjective_def, lpObjective_def]
    simp only [hcast_eq]

private lemma runNodeHeuristics_integral_prunes (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : LPFeasibleWith inst cs xStar)
    (hint : selectBranchVar inst xStar = none)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    (hinc : ∀ xBest, inc = some xBest → BLPFeasible inst xBest) :
    ∃ xBest, runNodeHeuristics inst cs isRoot xStar inc = some xBest ∧
      bnbLe inst xBest (roundIntegralLP inst xStar) ∧
      (blpObjective inst xBest : ℝ) ≤ lpObjective inst xStar := by
  obtain ⟨hblp_int, hobj_int⟩ := roundIntegralLP_feasible_of_integral hLP hint
  obtain ⟨x0, hx0, hle0⟩ := tryCandidate_le_of_feasible inst cs hblp_int inc
  have hx0_feas : BLPFeasible inst x0 :=
    (tryCandidate_sound inst cs (roundIntegralLP inst xStar) inc hinc x0 hx0).1
  dsimp only [runNodeHeuristics]
  rw [hx0]
  let alg1Cand := scheduleToBLP inst
    (normalizeStructuredSchedule inst (extractTotalSchedule inst (algorithm1Schedule inst xStar)))
  let alg2Cand := scheduleToBLP inst
    (normalizeStructuredSchedule inst (extractTotalSchedule inst (algorithm2Schedule inst xStar)))
  obtain ⟨x1, hx1⟩ := Option.isSome_iff_exists.mp (tryCandidate_isSome inst cs alg1Cand x0)
  rw [hx1]
  obtain ⟨x2, hx2⟩ := Option.isSome_iff_exists.mp (tryCandidate_isSome inst cs alg2Cand x1)
  rw [hx2]
  have hx1_sound :=
    tryCandidate_sound inst cs alg1Cand (some x0) (fun _ h ↦ by cases h; exact hx0_feas) x1 hx1
  have hx2_sound :=
    tryCandidate_sound inst cs alg2Cand (some x1) (fun _ h ↦ by cases h; exact hx1_sound.1) x2 hx2
  have hs1 : bnbLe inst x1 x0 := hx1_sound.2 x0 rfl
  have hs2 : bnbLe inst x2 x1 := hx2_sound.2 x1 rfl
  cases isRoot
  · have hle_all : bnbLe inst x2 (roundIntegralLP inst xStar) :=
      bnbLe_trans hs2 (bnbLe_trans hs1 hle0)
    have hobj_le : blpObjective inst x2 ≤ blpObjective inst (roundIntegralLP inst xStar) :=
      ((bnbLe_iff _ _ _).mp hle_all).1
    refine ⟨x2, rfl, hle_all, ?_⟩
    rw [← hobj_int]
    exact Nat.cast_le.mpr hobj_le
  · obtain ⟨x3, hx3⟩ := Option.isSome_iff_exists.mp
      (tryCandidate_isSome inst cs
        (scheduleToBLP inst (extractTotalSchedule inst (wsrptSchedule inst))) x2)
    have hs3 : bnbLe inst x3 x2 :=
      (tryCandidate_sound inst cs
        (scheduleToBLP inst (extractTotalSchedule inst (wsrptSchedule inst)))
        (some x2) (fun _ h ↦ by cases h; exact hx2_sound.1) x3 hx3).2 x2 rfl
    have hle_all : bnbLe inst x3 (roundIntegralLP inst xStar) :=
      bnbLe_trans hs3 (bnbLe_trans hs2 (bnbLe_trans hs1 hle0))
    have hobj_le : blpObjective inst x3 ≤ blpObjective inst (roundIntegralLP inst xStar) :=
      ((bnbLe_iff _ _ _).mp hle_all).1
    refine ⟨x3, hx3, hle_all, ?_⟩
    rw [← hobj_int]
    exact Nat.cast_le.mpr hobj_le

/-- **Section 4.4 Branch-and-Bound Tree Search (`main.tex` lines 460–465, 491)**:
at each node `cs`:
1. solves the node LP relaxation `solveNodeLP inst cs`;
2. runs the node heuristics (`WSRPT` at root, normalized `Algorithm 1` and `Algorithm 2` at every
   node), updating the incumbent by lexicographically minimizing `(blpObjective, preemptionCount)`;
3. prunes the node whenever the LP is infeasible or `bnbCanPrune inst xBest xStar` holds
   (strictly smaller BLP objective than `lpObjective(xStar)`, or matching `lpObjective(xStar)`
   with `0` preemptions);
4. otherwise branches on the largest fractional variable $x^\star_{jkt}$ (`selectBranchVar`), or
   when `xStar` is integral while a positive-preemption incumbent ties the LP bound, branches on
   an unfixed variable (`selectTieBranchVar`) to explore tied optima with fewer preemptions. -/
noncomputable def bnbTreeSearch (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)) :
    Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :=
  match hLP : solveNodeLP inst cs with
  | none => inc
  | some xStar =>
    let inc' := runNodeHeuristics inst cs isRoot xStar inc
    match inc' with
    | some xBest =>
      @dite _ (bnbCanPrune inst xBest xStar) (Classical.propDecidable _)
        (fun _ ↦ some xBest)
        (fun _ ↦
          match hVar : selectBranchVar inst xStar with
          | some v =>
            have _ := unfixedVarCount_cons_lt (solveNodeLP_spec hLP).1 hVar 0 (Nat.zero_le 1)
            have _ := unfixedVarCount_cons_lt (solveNodeLP_spec hLP).1 hVar 1 le_rfl
            let inc₂ := bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false (some xBest)
            bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false inc₂
          | none =>
            match hTie : selectTieBranchVar inst cs with
            | none => some xBest
            | some v =>
              have _ := unfixedVarCount_cons_lt_of_selectTie hTie 0 (Nat.zero_le 1)
              have _ := unfixedVarCount_cons_lt_of_selectTie hTie 1 le_rfl
              let inc₂ := bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false (some xBest)
              bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false inc₂)
    | none =>
      match hVar : selectBranchVar inst xStar with
      | none => none
      | some v =>
        have _ := unfixedVarCount_cons_lt (solveNodeLP_spec hLP).1 hVar 0 (Nat.zero_le 1)
        have _ := unfixedVarCount_cons_lt (solveNodeLP_spec hLP).1 hVar 1 le_rfl
        let inc₂ := bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false none
        bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false inc₂
termination_by unfixedVarCount inst cs

private lemma bnbTreeSearch_none (inst : EqualLengthInstance) (cs : List (BnBConstraint inst))
    (isRoot : Bool) (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    (hLP : solveNodeLP inst cs = none) :
    bnbTreeSearch inst cs isRoot inc = inc := by
  rw [bnbTreeSearch]
  split
  · rfl
  · rename_i xStar hLP'
    rw [hLP] at hLP'
    cases hLP'

private lemma bnbTreeSearch_some_some_prune (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : solveNodeLP inst cs = some xStar)
    {xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hH : runNodeHeuristics inst cs isRoot xStar inc = some xBest)
    (hprune : bnbCanPrune inst xBest xStar) :
    bnbTreeSearch inst cs isRoot inc = some xBest := by
  rw [bnbTreeSearch]
  split
  · rename_i hLP'; rw [hLP] at hLP'; cases hLP'
  · rename_i xStar' hLP'
    have heq : xStar' = xStar := Option.some.inj (hLP'.symm.trans hLP)
    subst heq
    dsimp only
    rw [hH]
    dsimp only
    exact dite_eq_left hprune

private lemma bnbTreeSearch_some_some_branch (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : solveNodeLP inst cs = some xStar)
    {xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hH : runNodeHeuristics inst cs isRoot xStar inc = some xBest)
    (hnoprune : ¬ bnbCanPrune inst xBest xStar)
    {v : BLPVar inst} (hVar : selectBranchVar inst xStar = some v) :
    bnbTreeSearch inst cs isRoot inc =
      bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false
        (bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false (some xBest)) := by
  rw [bnbTreeSearch]
  split
  · rename_i hLP'; rw [hLP] at hLP'; cases hLP'
  · rename_i xStar' hLP'
    have heq : xStar' = xStar := Option.some.inj (hLP'.symm.trans hLP)
    subst heq
    dsimp only
    rw [hH]
    dsimp only
    rw [dite_eq_right hnoprune]
    split
    · rename_i v' hVar'
      have hv : v' = v := Option.some.inj (hVar'.symm.trans hVar)
      subst hv
      rfl
    · rename_i hVar'; rw [hVar] at hVar'; cases hVar'

private lemma bnbTreeSearch_some_some_tie_leaf (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : solveNodeLP inst cs = some xStar)
    {xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hH : runNodeHeuristics inst cs isRoot xStar inc = some xBest)
    (hnoprune : ¬ bnbCanPrune inst xBest xStar)
    (hVar : selectBranchVar inst xStar = none)
    (hTie : selectTieBranchVar inst cs = none) :
    bnbTreeSearch inst cs isRoot inc = some xBest := by
  rw [bnbTreeSearch]
  split
  · rename_i hLP'; rw [hLP] at hLP'; cases hLP'
  · rename_i xStar' hLP'
    have heq : xStar' = xStar := Option.some.inj (hLP'.symm.trans hLP)
    subst heq
    dsimp only
    rw [hH]
    dsimp only
    rw [dite_eq_right hnoprune]
    split
    · rename_i v hVar'; rw [hVar] at hVar'; cases hVar'
    · split
      · rfl
      · rename_i v hTie'; rw [hTie] at hTie'; cases hTie'

private lemma bnbTreeSearch_some_some_tie_branch (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : solveNodeLP inst cs = some xStar)
    {xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hH : runNodeHeuristics inst cs isRoot xStar inc = some xBest)
    (hnoprune : ¬ bnbCanPrune inst xBest xStar)
    (hVar : selectBranchVar inst xStar = none)
    {v : BLPVar inst} (hTie : selectTieBranchVar inst cs = some v) :
    bnbTreeSearch inst cs isRoot inc =
      bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false
        (bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false (some xBest)) := by
  rw [bnbTreeSearch]
  split
  · rename_i hLP'; rw [hLP] at hLP'; cases hLP'
  · rename_i xStar' hLP'
    have heq : xStar' = xStar := Option.some.inj (hLP'.symm.trans hLP)
    subst heq
    dsimp only
    rw [hH]
    dsimp only
    rw [dite_eq_right hnoprune]
    split
    · rename_i v' hVar'; rw [hVar] at hVar'; cases hVar'
    · split
      · rename_i hTie'; rw [hTie] at hTie'; cases hTie'
      · rename_i v' hTie'
        have hv : v' = v := Option.some.inj (hTie'.symm.trans hTie)
        subst hv
        rfl

private lemma bnbTreeSearch_some_none_leaf (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : solveNodeLP inst cs = some xStar)
    (hH : runNodeHeuristics inst cs isRoot xStar inc = none)
    (hVar : selectBranchVar inst xStar = none) :
    bnbTreeSearch inst cs isRoot inc = none := by
  rw [bnbTreeSearch]
  split
  · rename_i hLP'; rw [hLP] at hLP'; cases hLP'
  · rename_i xStar' hLP'
    have heq : xStar' = xStar := Option.some.inj (hLP'.symm.trans hLP)
    subst heq
    dsimp only
    rw [hH]
    dsimp only
    split
    · rfl
    · rename_i v hVar'; rw [hVar] at hVar'; cases hVar'

private lemma bnbTreeSearch_some_none_branch (inst : EqualLengthInstance)
    (cs : List (BnBConstraint inst)) (isRoot : Bool)
    (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ))
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hLP : solveNodeLP inst cs = some xStar)
    (hH : runNodeHeuristics inst cs isRoot xStar inc = none)
    {v : BLPVar inst} (hVar : selectBranchVar inst xStar = some v) :
    bnbTreeSearch inst cs isRoot inc =
      bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false
        (bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false none) := by
  rw [bnbTreeSearch]
  split
  · rename_i hLP'; rw [hLP] at hLP'; cases hLP'
  · rename_i xStar' hLP'
    have heq : xStar' = xStar := Option.some.inj (hLP'.symm.trans hLP)
    subst heq
    dsimp only
    rw [hH]
    dsimp only
    split
    · rename_i hVar'; rw [hVar] at hVar'; cases hVar'
    · rename_i v' hVar'
      have hv : v' = v := Option.some.inj (hVar'.symm.trans hVar)
      subst hv
      rfl

private lemma bnbTreeSearch_isSome_of_isSome (inst : EqualLengthInstance) :
    ∀ (m : ℕ) (cs : List (BnBConstraint inst)), unfixedVarCount inst cs = m →
      ∀ (isRoot : Bool) (xBest : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ),
        (bnbTreeSearch inst cs isRoot (some xBest)).isSome := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cs hm isRoot xBest
    cases hLP : solveNodeLP inst cs with
    | none => rw [bnbTreeSearch_none inst cs isRoot (some xBest) hLP]; simp
    | some xStar =>
      obtain ⟨x₁, hx₁⟩ := Option.isSome_iff_exists.mp
        (runNodeHeuristics_isSome inst cs isRoot xStar xBest)
      by_cases hprune : bnbCanPrune inst x₁ xStar
      · rw [bnbTreeSearch_some_some_prune inst cs isRoot (some xBest) hLP hx₁ hprune]; simp
      · cases hVar : selectBranchVar inst xStar with
        | some v =>
          rw [bnbTreeSearch_some_some_branch inst cs isRoot (some xBest) hLP hx₁ hprune hVar]
          have hlt0 := unfixedVarCount_cons_lt (solveNodeLP_spec hLP).1 hVar 0 (Nat.zero_le 1)
          have hlt1 := unfixedVarCount_cons_lt (solveNodeLP_spec hLP).1 hVar 1 le_rfl
          rw [hm] at hlt0 hlt1
          obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp
            (ih _ hlt0 (⟨v, 0, Nat.zero_le 1⟩ :: cs) rfl false x₁)
          rw [hx₂]
          exact ih _ hlt1 (⟨v, 1, le_rfl⟩ :: cs) rfl false x₂
        | none =>
          cases hTie : selectTieBranchVar inst cs with
          | none =>
            rw [bnbTreeSearch_some_some_tie_leaf inst cs isRoot (some xBest) hLP hx₁ hprune hVar
              hTie]
            simp
          | some v =>
            rw [bnbTreeSearch_some_some_tie_branch inst cs isRoot (some xBest) hLP hx₁ hprune
              hVar hTie]
            have hlt0 := unfixedVarCount_cons_lt_of_selectTie hTie 0 (Nat.zero_le 1)
            have hlt1 := unfixedVarCount_cons_lt_of_selectTie hTie 1 le_rfl
            rw [hm] at hlt0 hlt1
            obtain ⟨x₂, hx₂⟩ := Option.isSome_iff_exists.mp
              (ih _ hlt0 (⟨v, 0, Nat.zero_le 1⟩ :: cs) rfl false x₁)
            rw [hx₂]
            exact ih _ hlt1 (⟨v, 1, le_rfl⟩ :: cs) rfl false x₂

/-- **Section 4.4 Branch-and-Bound Tree Soundness and Completeness (`main.tex` lines 460–465,
491)**: `bnbTreeSearch` always terminates and:
1. any returned solution `xOpt` is `BLPFeasible inst xOpt` and lexicographically dominates or
   matches any prior incumbent `inc` (`bnbLe inst xOpt xBest`); and
2. for every `BLPFeasibleWith inst cs x` in the node's subproblem, `bnbTreeSearch` returns
   `some xOpt` with `bnbLe inst xOpt x` (minimal `blpObjective` and minimal
   `schedulePreemptionCount` among ties). -/
theorem bnbTreeSearch_sound_and_complete (inst : EqualLengthInstance) :
    ∀ (m : ℕ) (cs : List (BnBConstraint inst)), unfixedVarCount inst cs = m →
      ∀ (isRoot : Bool) (inc : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)),
        (∀ xBest, inc = some xBest → BLPFeasible inst xBest) →
        (∀ xOpt, bnbTreeSearch inst cs isRoot inc = some xOpt →
          BLPFeasible inst xOpt ∧
          ∀ xBest, inc = some xBest → bnbLe inst xOpt xBest) ∧
        (∀ x, BLPFeasibleWith inst cs x →
          ∃ xOpt, bnbTreeSearch inst cs isRoot inc = some xOpt ∧
            bnbLe inst xOpt x) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro cs hm isRoot inc hinc
    cases hLP : solveNodeLP inst cs with
    | none =>
      rw [bnbTreeSearch_none inst cs isRoot inc hLP]
      refine ⟨fun xOpt hopt ↦ ⟨hinc xOpt hopt, fun xB hxB ↦ ?_⟩, fun x hx ↦ ?_⟩
      · rw [hopt] at hxB; cases hxB; exact bnbLe_refl inst xOpt
      · exfalso
        have hno := (solveNodeLP_none_iff inst cs).mp hLP
        exact hno ⟨fun j k t ↦ (x j k t : ℝ), hx.1.1, fun c hc ↦ Nat.cast_inj.mpr (hx.2 c hc)⟩
    | some xStar =>
      obtain ⟨hLP_feas, hLP_min⟩ := solveNodeLP_spec hLP
      have hheur_sound := runNodeHeuristics_sound inst cs isRoot xStar inc hinc
      have hbranch : ∀ (v : BLPVar inst), v ∉ fixedBLPVars inst cs →
          ∀ (incA : Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ)),
            (∀ xBest, incA = some xBest → BLPFeasible inst xBest) →
            (∀ xOpt,
              bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false
                (bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false incA) = some xOpt →
              BLPFeasible inst xOpt ∧
              ∀ xBest, incA = some xBest → bnbLe inst xOpt xBest) ∧
            (∀ x, BLPFeasibleWith inst cs x →
              ∃ xOpt,
                bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false
                  (bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false incA) = some xOpt ∧
                bnbLe inst xOpt x) := by
        intro v hv incA hincA
        have hlt0 := unfixedVarCount_cons_lt_of_not_mem hv 0 (Nat.zero_le 1)
        have hlt1 := unfixedVarCount_cons_lt_of_not_mem hv 1 le_rfl
        rw [hm] at hlt0 hlt1
        obtain ⟨ih0_s, ih0_c⟩ := ih _ hlt0 (⟨v, 0, Nat.zero_le 1⟩ :: cs) rfl false incA hincA
        set incB := bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false incA
        have hincB : ∀ xBest, incB = some xBest → BLPFeasible inst xBest :=
          fun xBest hB ↦ (ih0_s xBest hB).1
        obtain ⟨ih1_s, ih1_c⟩ := ih _ hlt1 (⟨v, 1, le_rfl⟩ :: cs) rfl false incB hincB
        refine ⟨fun xOpt hopt ↦ ?_, fun x hx ↦ ?_⟩
        · obtain ⟨hfeasOpt, hleB⟩ := ih1_s xOpt hopt
          refine ⟨hfeasOpt, fun xBest hA ↦ ?_⟩
          cases hB : incB with
          | none =>
            have hsome := bnbTreeSearch_isSome_of_isSome inst _
              (⟨v, 0, Nat.zero_le 1⟩ :: cs) rfl false xBest
            have hB' :
                bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false (some xBest) = none := by
              rw [← hA]; exact hB
            exact absurd hB' (Option.ne_none_iff_isSome.mpr hsome)
          | some xMid =>
            exact bnbLe_trans (hleB xMid hB) ((ih0_s xMid hB).2 xBest hA)
        · rcases ((branchOnVariable_partition inst cs v x).1.mp hx) with hx0 | hx1
          · obtain ⟨xMid, hB, hle0⟩ := ih0_c x hx0
            have hsome := bnbTreeSearch_isSome_of_isSome inst _
              (⟨v, 1, le_rfl⟩ :: cs) rfl false xMid
            obtain ⟨xOpt, hfinal⟩ := Option.isSome_iff_exists.mp hsome
            have hfinal' :
                bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false
                  (bnbTreeSearch inst (⟨v, 0, Nat.zero_le 1⟩ :: cs) false incA) = some xOpt := by
              change bnbTreeSearch inst (⟨v, 1, le_rfl⟩ :: cs) false incB = some xOpt
              rw [hB]; exact hfinal
            exact ⟨xOpt, hfinal', bnbLe_trans ((ih1_s xOpt hfinal').2 xMid hB) hle0⟩
          · exact ih1_c x hx1
      cases h1 : runNodeHeuristics inst cs isRoot xStar inc with
      | none =>
        have hinc_none : inc = none := by
          cases hinc_eq : inc with
          | none => rfl
          | some xPrev =>
            exfalso
            have hs := runNodeHeuristics_isSome inst cs isRoot xStar xPrev
            rw [← hinc_eq, h1] at hs; simp at hs
        cases hVar : selectBranchVar inst xStar with
        | none =>
          rw [bnbTreeSearch_some_none_leaf inst cs isRoot inc hLP h1 hVar]
          refine ⟨fun _ hopt ↦ (by cases hopt), fun x _ ↦ ?_⟩
          exfalso
          obtain ⟨xB, hxB, _⟩ :=
            runNodeHeuristics_integral_prunes inst cs isRoot hLP_feas hVar inc hinc
          rw [h1] at hxB; cases hxB
        | some v =>
          rw [bnbTreeSearch_some_none_branch inst cs isRoot inc hLP h1 hVar]
          have hv := selectBranchVar_not_mem hLP_feas hVar
          refine ⟨fun xOpt hopt ↦ ?_, fun x hx ↦ ?_⟩
          · obtain ⟨hf, _⟩ := (hbranch v hv none (fun _ h ↦ by cases h)).1 xOpt hopt
            exact ⟨hf, fun _ hP ↦ by rw [hinc_none] at hP; cases hP⟩
          · exact (hbranch v hv none (fun _ h ↦ by cases h)).2 x hx
      | some xBest =>
        by_cases hprune : bnbCanPrune inst xBest xStar
        · rw [bnbTreeSearch_some_some_prune inst cs isRoot inc hLP h1 hprune]
          refine ⟨fun xOpt hopt ↦ ?_, fun x hx ↦ ?_⟩
          · cases hopt
            exact ⟨(hheur_sound xBest h1).1, (hheur_sound xBest h1).2⟩
          · refine ⟨xBest, rfl, ?_⟩
            exact bnbPruning_sound_le hLP_min hprune hx
        · cases hVar : selectBranchVar inst xStar with
          | some v =>
            rw [bnbTreeSearch_some_some_branch inst cs isRoot inc hLP h1 hprune hVar]
            have hv := selectBranchVar_not_mem hLP_feas hVar
            refine ⟨fun xOpt hopt ↦ ?_, fun x hx ↦ ?_⟩
            · obtain ⟨hf, hle⟩ :=
                (hbranch v hv (some xBest) (fun xB hB ↦ (hheur_sound xB (h1.trans hB)).1)).1
                  xOpt hopt
              exact ⟨hf, fun xPrev hP ↦
                bnbLe_trans (hle xBest rfl) ((hheur_sound xBest h1).2 xPrev hP)⟩
            · exact (hbranch v hv (some xBest) (fun xB hB ↦ (hheur_sound xB (h1.trans hB)).1)).2
                x hx
          | none =>
            cases hTie : selectTieBranchVar inst cs with
            | none =>
              rw [bnbTreeSearch_some_some_tie_leaf inst cs isRoot inc hLP h1 hprune hVar hTie]
              refine ⟨fun xOpt hopt ↦ ?_, fun x hx ↦ ?_⟩
              · cases hopt
                exact ⟨(hheur_sound xBest h1).1, (hheur_sound xBest h1).2⟩
              · obtain ⟨xB, hxB, hleB, _⟩ :=
                  runNodeHeuristics_integral_prunes inst cs isRoot hLP_feas hVar inc hinc
                rw [h1] at hxB; cases hxB
                have hx_eq : x = roundIntegralLP inst xStar := by
                  funext j k t
                  have hmem := (selectTieBranchVar_none_iff inst cs).mp hTie (j, k, t)
                  rw [fixedBLPVars, List.mem_toFinset, List.mem_map] at hmem
                  rcases hmem with ⟨c, hc_mem, hc_var⟩
                  have hcx := hx.2 c hc_mem
                  have hcLP := hLP_feas.2 c hc_mem
                  have hcast := roundIntegralLP_cast_eq_of_integral inst hLP_feas.1 hVar j k t
                  rw [hc_var] at hcx hcLP
                  have heq_r : ((roundIntegralLP inst xStar j k t : ℕ) : ℝ) = (x j k t : ℝ) := by
                    rw [hcast, hcLP, hcx]
                  exact (Nat.cast_inj.mp heq_r).symm
                exact ⟨xBest, rfl, hx_eq ▸ hleB⟩
            | some v =>
              rw [bnbTreeSearch_some_some_tie_branch inst cs isRoot inc hLP h1 hprune hVar hTie]
              have hv := selectTieBranchVar_not_mem hTie
              refine ⟨fun xOpt hopt ↦ ?_, fun x hx ↦ ?_⟩
              · obtain ⟨hf, hle⟩ :=
                  (hbranch v hv (some xBest) (fun xB hB ↦ (hheur_sound xB (h1.trans hB)).1)).1
                    xOpt hopt
                exact ⟨hf, fun xPrev hP ↦
                  bnbLe_trans (hle xBest rfl) ((hheur_sound xBest h1).2 xPrev hP)⟩
              · exact (hbranch v hv (some xBest) (fun xB hB ↦
                  (hheur_sound xB (h1.trans hB)).1)).2 x hx

/-- **Top-Level Exact Branch-and-Bound Algorithm (`main.tex` lines 460–465, 491)**:
solves the root LP relaxation, evaluates `WSRPT`, normalized `Algorithm 1`, and normalized
`Algorithm 2` heuristics at the root, branches dynamically on the largest fractional variable
$x_{jkt}$ (and on remaining unfixed variables when tied optimal preemptions remain) while
executing normalized `Algorithm 1` and `Algorithm 2` at nodes and pruning with tie-preserving LP
bounds, breaking equal-objective ties by fewest preemptions. -/
noncomputable def bnbSolve (inst : EqualLengthInstance) :
    Option (Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :=
  bnbTreeSearch inst [] true none

/-- **Top-Level Exact Branch-and-Bound Theorem (`main.tex` lines 460–465, 491)**: `bnbSolve inst`
always terminates under standard Lean axioms and returns a `BLPFeasible` solution achieving both
the global minimum `blpObjective` and, among all optimal `BLPFeasible` schedules, the minimum
`schedulePreemptionCount` whenever at least one `BLPFeasible` solution exists. -/
theorem bnbSolve_exact (inst : EqualLengthInstance) :
    (∀ xOpt, bnbSolve inst = some xOpt → BLPFeasible inst xOpt) ∧
    (∀ x, BLPFeasible inst x →
      ∃ xOpt, bnbSolve inst = some xOpt ∧
        blpObjective inst xOpt ≤ blpObjective inst x ∧
        (blpObjective inst xOpt = blpObjective inst x →
          schedulePreemptionCount inst xOpt ≤ schedulePreemptionCount inst x)) := by
  obtain ⟨hs, hc⟩ := bnbTreeSearch_sound_and_complete inst _ [] rfl true none
    (fun _ h ↦ by cases h)
  refine ⟨fun xOpt hopt ↦ (hs xOpt hopt).1, fun x hx ↦ ?_⟩
  obtain ⟨xOpt, hopt, hle⟩ := hc x ⟨hx, fun _ h ↦ by cases h⟩
  exact ⟨xOpt, hopt, (bnbLe_iff inst xOpt x).mp hle⟩

end

end Papers.arxiv_2012_08152
