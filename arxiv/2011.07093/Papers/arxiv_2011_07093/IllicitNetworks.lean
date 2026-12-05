module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Kosmas, Thomas C. Sharkey, John E.
   Mitchell, Kayse Lee Maass, Lauren Martin, "Interdicting Restructuring Networks with
   Applications in Illicit Trafficking", arXiv:2011.07093v4 (2022-12-02),
   https://arxiv.org/abs/2011.07093. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07093.Defs
public import Papers.arxiv_2011_07093.Bilevel
public import Papers.arxiv_2011_07093.PartialInfo
public import TauCeti.Combinatorics.Network.VertexSplitting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Illicit Network Modeling: Vertex Splitting, Two-Mode Restructuring, and Duals

Formalizes Section 3 (illicit drug-trafficking network modeling with node interdictions and
bidirectional restructuring), uncapacitated source/sink vertex splitting (`main.tex:125-134`),
two-mode linearized dual formulations (13)–(15) (`main.tex:326-411`), and the Section 5 Eq. (27)
full-plan feasibility indicator (`main.tex:610-628`) from Kosmas, Sharkey, Mitchell, Maass, and
Martin (`arXiv:2011.07093v4`, updated 2022-12-02), under standard Lean axioms.

## Main declarations

- `SplitRestHom`, `SplitCombinedHom`, `ParticipantNetwork`,
  `ParticipantNetwork.toRestructuringNetwork`,
  `ParticipantNetwork.maxFlowVal_toRestructuringNetwork_indep_terminalCap`: vertex-split carrier
  with uncapacitated source `(P.source, true)` and sink `(P.sink, false)`.
- `nodeInterdictionPlan`, `interdictedChildSum`, `interdictedParentSum`, `inDeg`, `outDeg`,
  `IsFeasibleNodeInterdiction`, `illicitInterdictionSet`: Section 3.1 attacker constraints (2)–(4).
- `TwoModePlan`, `noTwoModeRestructuring`, `combinedRestPlan`, `projectTwoMode`,
  `IsFeasibleTwoModePlan`, `twoModeFeasibleSet`, `allTwoModePool`, `illicitRestructuringSet`,
  `isMonotonicRestructuring_illicitRestructuringSet`: Section 3.2 defender constraints (5)–(12)
  and monotonicity (Definition 1).
- `ParticipantNetwork.IsTwoModeDualFeasible`, `splitDualObj`,
  `maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible`,
  `exists_isTwoModeDualFeasible_eq_maxFlowVal`, `twoModeTlfOptVal_eq_bilevelOptVal`,
  `twoModeTlfFEOptVal_eq_bilevelOptVal`: two-mode dual formulations (13)–(15) and Theorem 2.
- `fullPlanFeasibleConstraint`, `min_fullPlanFeasible_iff`, `twoModeFullPlanFeasibleConstraint`,
  `min_twoModeFullPlanFeasible_iff`: Section 5 Eq. (27) full-plan feasibility indicator `f^k`.

## Source correspondence

- Section 2.1 uncapacitated terminals (`main.tex:125-134`): `ParticipantNetwork`,
  `toRestructuringNetwork`, `maxFlowVal_toRestructuringNetwork_indep_terminalCap`.
- Section 3.1 attacker constraints (2)–(4) (`main.tex:210-226`): `IsFeasibleNodeInterdiction`,
  `illicitInterdictionSet`.
- Section 3.2 defender constraints (5)–(12) (`main.tex:227-309`): `IsFeasibleTwoModePlan`,
  `illicitRestructuringSet`, `isMonotonicRestructuring_illicitRestructuringSet`.
- Section 4 two-mode duals (13)–(15) & Theorem 2 (`main.tex:326-411`): `IsTwoModeDualFeasible`,
  `twoModeTlfOptVal_eq_bilevelOptVal`, `twoModeTlfFEOptVal_eq_bilevelOptVal`.
- Section 5 Eq. (27) (`main.tex:610-628`): `twoModeFullPlanFeasibleConstraint`,
  `min_twoModeFullPlanFeasible_iff`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset TauCeti

universe u v w

/-! ### Vertex-splitting conversion with uncapacitated terminals (`main.tex:125-134`) -/

/-- Restructurable arcs on `V₀ × Bool`: each `e : ER₀ i j` connects `(i, true)` to `(j, false)`. -/
abbrev SplitRestHom {V₀ : Type u} (ER₀ : V₀ → V₀ → Type w) : V₀ × Bool → V₀ × Bool → Type w
  | (i, true), (j, false) => ER₀ i j
  | (_, false), _ | (_, true), (_, true) => PEmpty

/-- Combined original and restructurable arcs on the vertex-split network `V₀ × Bool`. -/
abbrev SplitCombinedHom {V₀ : Type u} (E₀ : V₀ → V₀ → Type v) (ER₀ : V₀ → V₀ → Type w) :=
  CombinedHom (SplitHom E₀) (SplitRestHom ER₀)

/-- Finite hom-types on `SplitRestHom ER₀` inherited from `ER₀`. -/
instance SplitRestHom.instFintype {V₀ : Type u} {ER₀ : V₀ → V₀ → Type w}
    [∀ i j, Fintype (ER₀ i j)] : ∀ x y, Fintype (SplitRestHom ER₀ x y)
  | (i, true), (j, false) => inferInstanceAs (Fintype (ER₀ i j))
  | (_, false), _ | (_, true), (_, true) => inferInstanceAs (Fintype PEmpty)

namespace SplitRestHom

variable {V₀ : Type u} {ER₀ : V₀ → V₀ → Type w}

/-- View `e : ER₀ i j` as an arc from `(i, true)` to `(j, false)` in `SplitRestHom ER₀`. -/
abbrev arc {i j : V₀} (e : ER₀ i j) : SplitRestHom ER₀ (i, true) (j, false) := e

/-- Lift an assignment on `ER₀` to `SplitRestHom ER₀`. -/
@[expose] def assignment {K : Type*} (f : Assignment ER₀ K) : Assignment (SplitRestHom ER₀) K
  | (_, true), (_, false), e => f e
  | (_, false), _, e | (_, true), (_, true), e => e.elim

@[simp] theorem assignment_arc {K : Type*} (f : Assignment ER₀ K) {i j : V₀} (e : ER₀ i j) :
    assignment f (arc e) = f e := by rfl

@[simp] theorem assignment_noRestructuring :
    assignment (noRestructuring : RestructuringPlan ER₀) = noRestructuring := by
  funext ⟨_, a⟩ ⟨_, b⟩ e
  cases a <;> cases b <;> [exact e.elim; exact e.elim; simp [assignment]; exact e.elim]

end SplitRestHom

/-- A participant network prior to vertex splitting, with nonnegative capacities on nodes and arcs.
In `toRestructuringNetwork`, `source` and `sink` are uncapacitated (`main.tex:134`): flow leaves
`(source, true)` and enters `(sink, false)` directly without traversing `SplitHom.split source`
or `SplitHom.split sink`. -/
@[ext] structure ParticipantNetwork (V₀ : Type u) (E₀ : V₀ → V₀ → Type v)
    (ER₀ : V₀ → V₀ → Type w) where
  /-- Flow capacity through each intermediate participant node `i ∈ N \ {s, t}`. -/
  nodeCap : V₀ → ℝ
  /-- Capacities on original connections `E₀`. -/
  origArcCap : Assignment E₀ ℝ
  /-- Capacities on restructurable connections `ER₀`. -/
  restArcCap : Assignment ER₀ ℝ
  /-- Nonnegativity of participant node capacities. -/
  nodeCap_nonneg : ∀ i, 0 ≤ nodeCap i
  /-- Nonnegative `E₀` capacities. -/
  origArcCap_nonneg : ∀ ⦃i j⦄ (e : E₀ i j), 0 ≤ origArcCap e
  /-- Nonnegative `ER₀` capacities. -/
  restArcCap_nonneg : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ restArcCap e
  /-- The source participant. -/
  source : V₀
  /-- The sink participant. -/
  sink : V₀
  /-- Source and sink are distinct. -/
  source_ne_sink : source ≠ sink

namespace ParticipantNetwork

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  (P : ParticipantNetwork V₀ E₀ ER₀)

/-- Canonical `RestructuringNetwork` on `V₀ × Bool` with uncapacitated terminals
`source = (P.source, true)` and `sink = (P.sink, false)` (`main.tex:125-134`), so every
intermediate participant `i ∉ {s, t}` passes through `SplitHom.split i : (i, false) → (i, true)`
of capacity `P.nodeCap i * (1 - y_i)` while `s` and `t` are uncapacitated. -/
@[expose] def toRestructuringNetwork :
    RestructuringNetwork (V₀ × Bool) (SplitHom E₀) (SplitRestHom ER₀) where
  origCap := SplitHom.assignment P.origArcCap P.nodeCap
  restCap := SplitRestHom.assignment P.restArcCap
  origCap_nonneg _ _ e := (SplitHom.assignment_zero (Q := E₀) (K := ℝ) ▸
    SplitHom.assignment_le_assignment_iff.2 ⟨fun _ _ a ↦ P.origArcCap_nonneg a, P.nodeCap_nonneg⟩)
    _ _ e
  restCap_nonneg x y e := match x, y, e with
    | (_, true), (_, false), e => P.restArcCap_nonneg e
    | (_, false), _, e | (_, true), (_, true), e => e.elim
  source := (P.source, true)
  sink := (P.sink, false)
  source_ne_sink h := P.source_ne_sink (congrArg Prod.fst h)

@[simp] theorem toRestructuringNetwork_origCap_original {i j : V₀} (e : E₀ i j) :
    P.toRestructuringNetwork.origCap (.original e) = P.origArcCap e := by
  simp [toRestructuringNetwork]

@[simp] theorem toRestructuringNetwork_origCap_split (i : V₀) :
    P.toRestructuringNetwork.origCap (.split i) = P.nodeCap i := by
  simp [toRestructuringNetwork]

@[simp] theorem toRestructuringNetwork_restCap_arc {i j : V₀} (e : ER₀ i j) :
    P.toRestructuringNetwork.restCap (SplitRestHom.arc e) = P.restArcCap e := by rfl

@[simp] theorem toRestructuringNetwork_source :
    P.toRestructuringNetwork.source = (P.source, true) := by rfl

@[simp] theorem toRestructuringNetwork_sink :
    P.toRestructuringNetwork.sink = (P.sink, false) := by rfl

/-- Uncapacitated terminals (`main.tex:134`): `P.toRestructuringNetwork.maxFlowVal` is completely
independent of `nodeCap` and interdiction decisions at `source` and `sink`, because neither
`SplitHom.split source` nor `SplitHom.split sink` can ever cross a `(source, true)`-to-
`(sink, false)` cut. -/
theorem maxFlowVal_toRestructuringNetwork_indep_terminalCap [Fintype V₀] [DecidableEq V₀]
    [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]
    (P₁ P₂ : ParticipantNetwork V₀ E₀ ER₀) (hsrc : P₁.source = P₂.source)
    (hsink : P₁.sink = P₂.sink) (horig : P₁.origArcCap = P₂.origArcCap)
    (hrest : P₁.restArcCap = P₂.restArcCap)
    (hnode : ∀ i, i ≠ P₁.source → i ≠ P₁.sink → P₁.nodeCap i = P₂.nodeCap i)
    (y₁ y₂ : InterdictionPlan (SplitHom E₀))
    (hyOrig : ∀ ⦃i j⦄ (e : E₀ i j), y₁ (.original e) = y₂ (.original e))
    (hySplit : ∀ i, i ≠ P₁.source → i ≠ P₁.sink → y₁ (.split i) = y₂ (.split i))
    (z : RestructuringPlan (SplitRestHom ER₀)) :
    P₁.toRestructuringNetwork.maxFlowVal y₁ z = P₂.toRestructuringNetwork.maxFlowVal y₂ z := by
  have hcutEq : ∀ S : Finset (V₀ × Bool), (P₁.source, true) ∈ S → (P₁.sink, false) ∉ S →
      arrowSum (P₁.toRestructuringNetwork.effectiveCap y₁ z) S Sᶜ =
        arrowSum (P₂.toRestructuringNetwork.effectiveCap y₂ z) S Sᶜ := by
    intro S hs ht
    rw [P₁.toRestructuringNetwork.arrowSum_effectiveCap,
      P₂.toRestructuringNetwork.arrowSum_effectiveCap]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ sum_congr rfl fun a _ ↦ ?_
      match u, v, a with
      | (i, true), (j, false), a =>
        obtain ⟨e, rfl⟩ := SplitHom.exists_original a
        simp [horig, hyOrig e]
      | (i, false), (j, true), a =>
        have hij : i = j := a.2
        subst hij
        rw [SplitHom.eq_split a]
        have his : i ≠ P₁.source := fun h ↦ (mem_compl.1 hv) (h ▸ hs)
        have hit : i ≠ P₁.sink := fun h ↦ ht (h ▸ hu)
        simp [hnode i his hit, hySplit i his hit]
      | (_, false), (_, false), a | (_, true), (_, true), a => exact a.elim
    · refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun r _ ↦ ?_
      match u, v, r with
      | (_, true), (_, false), r => simp [hrest]
      | (_, false), _, r | (_, true), (_, true), r => exact r.elim
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hs, ht, hS⟩ := P₂.toRestructuringNetwork.exists_minCut_eq_maxFlowVal y₂ z
    have hs₁ : P₁.toRestructuringNetwork.source ∈ S := by simpa [hsrc] using hs
    have ht₁ : P₁.toRestructuringNetwork.sink ∉ S := by simpa [hsink] using ht
    exact (P₁.toRestructuringNetwork.maxFlowVal_le_cut y₁ z hs₁ ht₁).trans_eq
      ((hcutEq S hs₁ ht₁).trans hS.symm)
  · obtain ⟨S, hs, ht, hS⟩ := P₁.toRestructuringNetwork.exists_minCut_eq_maxFlowVal y₁ z
    have hs₂ : P₂.toRestructuringNetwork.source ∈ S := by simpa [← hsrc] using hs
    have ht₂ : P₂.toRestructuringNetwork.sink ∉ S := by simpa [← hsink] using ht
    exact (P₂.toRestructuringNetwork.maxFlowVal_le_cut y₂ z hs₂ ht₂).trans_eq
      ((hcutEq S hs ht).symm.trans hS.symm)

end ParticipantNetwork

/-! ### Node-interdiction lifting and Section 3.1 attacker feasible set `Y` (`main.tex:210-226`) -/

section NodeInterdiction

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v}

/-- Lift a participant-node interdiction decision `yNode` to `SplitHom E₀`. -/
@[expose] def nodeInterdictionPlan (yNode : V₀ → Bool) : InterdictionPlan (SplitHom E₀) :=
  SplitHom.assignment noInterdiction yNode

@[simp] theorem nodeInterdictionPlan_split (yNode : V₀ → Bool) (i : V₀) :
    nodeInterdictionPlan (E₀ := E₀) yNode (.split i) = yNode i := by simp [nodeInterdictionPlan]

@[simp] theorem nodeInterdictionPlan_original (yNode : V₀ → Bool) {i j : V₀} (e : E₀ i j) :
    nodeInterdictionPlan yNode (.original e) = false := by simp [nodeInterdictionPlan]

@[simp] theorem nodeInterdictionPlan_false :
    nodeInterdictionPlan (E₀ := E₀) (fun _ : V₀ ↦ false) = noInterdiction :=
  SplitHom.assignment_ext (by ext _ _ _; simp [nodeInterdictionPlan]) fun _ ↦ by simp

/-- Lifting participant-node interdiction plans to `SplitHom E₀` is injective. -/
theorem nodeInterdictionPlan_injective :
    Function.Injective (nodeInterdictionPlan (V₀ := V₀) (E₀ := E₀)) := fun _ _ h ↦
  funext fun i ↦ by simpa using congrArg (fun y ↦ y (.split i)) h

end NodeInterdiction

section AttackerSet

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} [Fintype V₀] [∀ i j, Fintype (E₀ i j)]

/-- Number of original arcs entering node `j`: `|{h ∈ N : (h, j) ∈ A}|` (counting parallel arcs).
-/
@[expose] def inDeg (E₀ : V₀ → V₀ → Type v) [∀ i j, Fintype (E₀ i j)] (j : V₀) : ℝ :=
  ∑ h : V₀, ∑ _ : E₀ h j, (1 : ℝ)

/-- Number of original arcs leaving node `i`: `|{h ∈ N : (i, h) ∈ A}|` (counting parallel arcs). -/
@[expose] def outDeg (E₀ : V₀ → V₀ → Type v) [∀ i j, Fintype (E₀ i j)] (i : V₀) : ℝ :=
  ∑ h : V₀, ∑ _ : E₀ i h, (1 : ℝ)

/-- Sum of interdicted child indicators `∑_{h:(i,h) ∈ A} y_h`. -/
@[expose] def interdictedChildSum (y : InterdictionPlan (SplitHom E₀)) (i : V₀) : ℝ :=
  ∑ h : V₀, ∑ _ : E₀ i h, indicator (y (.split h))

/-- Sum of interdicted parent indicators `∑_{h:(h,j) ∈ A} y_h`. -/
@[expose] def interdictedParentSum (y : InterdictionPlan (SplitHom E₀)) (j : V₀) : ℝ :=
  ∑ h : V₀, ∑ _ : E₀ h j, indicator (y (.split h))

theorem interdictedChildSum_nonneg (y : InterdictionPlan (SplitHom E₀)) (i : V₀) :
    0 ≤ interdictedChildSum y i :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _

theorem interdictedParentSum_nonneg (y : InterdictionPlan (SplitHom E₀)) (j : V₀) :
    0 ≤ interdictedParentSum y j :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _

theorem interdictedChildSum_le_outDeg (y : InterdictionPlan (SplitHom E₀)) (i : V₀) :
    interdictedChildSum y i ≤ outDeg E₀ i :=
  sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ indicator_le_one _

theorem interdictedParentSum_le_inDeg (y : InterdictionPlan (SplitHom E₀)) (j : V₀) :
    interdictedParentSum y j ≤ inDeg E₀ j :=
  sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ indicator_le_one _

theorem inDeg_nonneg (j : V₀) : 0 ≤ inDeg E₀ j :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ zero_le_one

theorem outDeg_nonneg (i : V₀) : 0 ≤ outDeg E₀ i :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ zero_le_one

@[simp] theorem interdictedChildSum_nodeInterdictionPlan (yNode : V₀ → Bool) (i : V₀) :
    interdictedChildSum (nodeInterdictionPlan (E₀ := E₀) yNode) i =
      ∑ h, ∑ _ : E₀ i h, indicator (yNode h) := by simp [interdictedChildSum]

@[simp] theorem interdictedParentSum_nodeInterdictionPlan (yNode : V₀ → Bool) (j : V₀) :
    interdictedParentSum (nodeInterdictionPlan (E₀ := E₀) yNode) j =
      ∑ h, ∑ _ : E₀ h j, indicator (yNode h) := by simp [interdictedParentSum]

/-- Integer count of interdicted children of node `i`. -/
@[expose] def interdictedChildNat (y : InterdictionPlan (SplitHom E₀)) (i : V₀) : ℕ :=
  ∑ h : V₀, ∑ _ : E₀ i h, if y (.split h) = true then 1 else 0

/-- Integer count of interdicted parents of node `j`. -/
@[expose] def interdictedParentNat (y : InterdictionPlan (SplitHom E₀)) (j : V₀) : ℕ :=
  ∑ h : V₀, ∑ _ : E₀ h j, if y (.split h) = true then 1 else 0

theorem natCast_interdictedChildNat (y : InterdictionPlan (SplitHom E₀)) (i : V₀) :
    (interdictedChildNat y i : ℝ) = interdictedChildSum y i := by
  simp only [interdictedChildNat, interdictedChildSum, Nat.cast_sum]
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun _ _ ↦ ?_
  cases y (.split h) <;> simp

theorem natCast_interdictedParentNat (y : InterdictionPlan (SplitHom E₀)) (j : V₀) :
    (interdictedParentNat y j : ℝ) = interdictedParentSum y j := by
  simp only [interdictedParentNat, interdictedParentSum, Nat.cast_sum]
  refine sum_congr rfl fun h _ ↦ sum_congr rfl fun _ _ ↦ ?_
  cases y (.split h) <;> simp

/-- Feasibility of `yNode` under Section 3.1 budget (2), climbing-the-ladder (3), and leadership
(4) constraints (`main.tex:212-224`). -/
@[expose] def IsFeasibleNodeInterdiction (E₀ : V₀ → V₀ → Type v) [∀ i j, Fintype (E₀ i j)]
    (cost : V₀ → ℝ) (budget : ℝ) (τ : V₀ → ℕ) (T : Finset V₀) (gLead : ℕ)
    (yNode : V₀ → Bool) : Prop :=
  (∑ i, cost i * indicator (yNode i) ≤ budget) ∧
    (∀ i, (τ i : ℝ) * indicator (yNode i) ≤ ∑ j, ∑ _ : E₀ i j, indicator (yNode j)) ∧
    ((gLead : ℝ) ≤ ∑ i ∈ T, indicator (yNode i))

/-- Attacker feasible set `Y` on `SplitHom E₀` induced by `IsFeasibleNodeInterdiction`. -/
@[expose] def illicitInterdictionSet (E₀ : V₀ → V₀ → Type v) [∀ i j, Fintype (E₀ i j)]
    (cost : V₀ → ℝ) (budget : ℝ) (τ : V₀ → ℕ) (T : Finset V₀) (gLead : ℕ) :
    Set (InterdictionPlan (SplitHom E₀)) :=
  {y | ∃ yN, IsFeasibleNodeInterdiction E₀ cost budget τ T gLead yN ∧ y = nodeInterdictionPlan yN}

@[simp] theorem nodeInterdictionPlan_mem_illicitInterdictionSet_iff (cost : V₀ → ℝ) (budget : ℝ)
    (τ : V₀ → ℕ) (T : Finset V₀) (gLead : ℕ) (yNode : V₀ → Bool) :
    nodeInterdictionPlan yNode ∈ illicitInterdictionSet E₀ cost budget τ T gLead ↔
      IsFeasibleNodeInterdiction E₀ cost budget τ T gLead yNode :=
  ⟨fun ⟨_, hy', heq⟩ ↦ nodeInterdictionPlan_injective heq ▸ hy', fun hy ↦ ⟨yNode, hy, rfl⟩⟩

/-- When `0 ≤ budget` and `gLead = 0`, `noInterdiction` belongs to `illicitInterdictionSet`. -/
theorem noInterdiction_mem_illicitInterdictionSet (cost : V₀ → ℝ) {budget : ℝ} (hb : 0 ≤ budget)
    (τ : V₀ → ℕ) (T : Finset V₀) :
    noInterdiction ∈ illicitInterdictionSet E₀ cost budget τ T 0 :=
  ⟨fun _ ↦ false, by simp [IsFeasibleNodeInterdiction, hb], nodeInterdictionPlan_false.symm⟩

end AttackerSet

/-! ### Section 3.2 bidirectional defender restructuring set `Z(y)` (`main.tex:227-309`) -/

section DefenderSet

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}

/-- A two-mode defender restructuring plan `z = (z^{in}, z^{out})`. -/
abbrev TwoModePlan (ER₀ : V₀ → V₀ → Type w) := RestructuringPlan ER₀ × RestructuringPlan ER₀

/-- The trivial two-mode restructuring plan `(noRestructuring, noRestructuring)`. -/
@[expose] def noTwoModeRestructuring : TwoModePlan ER₀ := (noRestructuring, noRestructuring)

/-- Combined restructuring plan `zIn || zOut` induced by bidirectional decisions `(zIn, zOut)`. -/
@[expose] def combinedRestPlan (zIn zOut : RestructuringPlan ER₀) : RestructuringPlan ER₀ :=
  fun _ _ e ↦ zIn e || zOut e

/-- Componentwise projection of a two-mode plan `z` onto two-mode indicators `w`. -/
@[expose] def projectTwoMode (z w : TwoModePlan ER₀) : TwoModePlan ER₀ :=
  (projectPlan z.1 w.1, projectPlan z.2 w.2)

@[simp] theorem combinedRestPlan_apply (zIn zOut : RestructuringPlan ER₀) {i j : V₀}
    (e : ER₀ i j) : combinedRestPlan zIn zOut e = (zIn e || zOut e) := by rfl

@[simp] theorem combinedRestPlan_noRestructuring :
    combinedRestPlan (ER₀ := ER₀) noRestructuring noRestructuring = noRestructuring := by
  funext _ _ _; simp

@[simp] theorem noTwoModeRestructuring_fst :
    (noTwoModeRestructuring (ER₀ := ER₀)).1 = noRestructuring := by rfl

@[simp] theorem noTwoModeRestructuring_snd :
    (noTwoModeRestructuring (ER₀ := ER₀)).2 = noRestructuring := by rfl

@[simp] theorem projectTwoMode_fst (z w : TwoModePlan ER₀) :
    (projectTwoMode z w).1 = projectPlan z.1 w.1 := by rfl

@[simp] theorem projectTwoMode_snd (z w : TwoModePlan ER₀) :
    (projectTwoMode z w).2 = projectPlan z.2 w.2 := by rfl

/-- Under `indicator (zIn e) + indicator (zOut e) ≤ 1`, `indicator (combinedRestPlan zIn zOut e)`
equals `indicator (zIn e) + indicator (zOut e)`. -/
theorem indicator_combinedRestPlan_eq_add {zIn zOut : RestructuringPlan ER₀} {i j : V₀}
    {e : ER₀ i j} (hexcl : indicator (zIn e) + indicator (zOut e) ≤ 1) :
    indicator (combinedRestPlan zIn zOut e) = indicator (zIn e) + indicator (zOut e) := by
  cases h1 : zIn e <;> cases h2 : zOut e <;> simp [h1, h2] at hexcl ⊢; linarith

/-- Standing terminal-restructuring exclusion (`main.tex:83, 372`): `z^{in}` does not target
`source` or `sink`, and `z^{out}` does not originate at `source` or `sink` (while `z^{in}_{sj}` for
supplier promotion with `j ∉ {s, t}` remains permitted). -/
@[expose] def NoTerminalRestructuring (source sink : V₀) (z : TwoModePlan ER₀) : Prop :=
  ∀ ⦃i j⦄ (e : ER₀ i j),
    (z.1 e = true → j ≠ source ∧ j ≠ sink) ∧ (z.2 e = true → i ≠ source ∧ i ≠ sink)

theorem noTerminalRestructuring_noTwoModeRestructuring (source sink : V₀) :
    NoTerminalRestructuring (ER₀ := ER₀) source sink noTwoModeRestructuring := by
  intro i j e; simp [noTwoModeRestructuring]

theorem NoTerminalRestructuring.mono {source sink : V₀} {z z' : TwoModePlan ER₀}
    (h : NoTerminalRestructuring source sink z) (h1 : z'.1 ≤ z.1) (h2 : z'.2 ≤ z.2) :
    NoTerminalRestructuring source sink z' := fun i j e ↦
  ⟨fun hz ↦ (h e).1 (Bool.eq_true_of_true_le (hz ▸ h1 i j e)),
   fun hz ↦ (h e).2 (Bool.eq_true_of_true_le (hz ▸ h2 i j e))⟩

variable [Fintype V₀] [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]
  {outLim inLim qParam : V₀ → ℝ} {resCost : Assignment ER₀ ℝ} {resBudget : ℝ}
  {promoSet crossOrgSet : Finset V₀}

/-- Feasibility of bidirectional defender restructuring decisions `(zIn, zOut)` for `y` under
Section 3.2 constraints (5)–(12) (`main.tex:235-309`). -/
@[expose] def IsFeasibleTwoModePlan (outLim inLim qParam : V₀ → ℝ) (resCost : Assignment ER₀ ℝ)
    (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (y : InterdictionPlan (SplitHom E₀)) (zIn zOut : RestructuringPlan ER₀) : Prop :=
  (∀ i, ∑ j, ∑ e : ER₀ i j, indicator (zOut e) ≤ outLim i) ∧
    (∀ j, ∑ i, ∑ e : ER₀ i j, indicator (zIn e) ≤ inLim j) ∧
    (∀ i, ∑ j, ∑ e : ER₀ i j, indicator (zOut e) ≤ qParam i * interdictedChildSum y i) ∧
    (∀ j, ∑ i, ∑ e : ER₀ i j, indicator (zIn e) ≤ qParam j * interdictedParentSum y j) ∧
    (∀ ⦃i j⦄ (e : ER₀ i j), indicator (zIn e) + indicator (zOut e) ≤ 1) ∧
    (∑ i, ∑ j, ∑ e : ER₀ i j, resCost e * indicator (combinedRestPlan zIn zOut e) ≤ resBudget) ∧
    (∀ p ∈ promoSet, ∀ i (e : ER₀ i p), zOut e = false) ∧
    (∀ c ∈ crossOrgSet, ∀ i (e : ER₀ i c), zOut e = false)

/-- Componentwise sub-pairs `(zIn', zOut') ≤ (zIn, zOut)` preserve `IsFeasibleTwoModePlan`. -/
theorem IsFeasibleTwoModePlan.mono {y : InterdictionPlan (SplitHom E₀)}
    {zIn zOut zIn' zOut' : RestructuringPlan ER₀}
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hf : IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y zIn zOut)
    (hIn : zIn' ≤ zIn) (hOut : zOut' ≤ zOut) :
    IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y zIn' zOut' := by
  obtain ⟨hL, hE, hC, hP, hD, hB, hPr, hCr⟩ := hf
  have hcomb : combinedRestPlan zIn' zOut' ≤ combinedRestPlan zIn zOut := fun i j e ↦ by
    have := hIn i j e; have := hOut i j e
    cases h1 : zIn' e <;> cases h2 : zOut' e <;> cases h3 : zIn e <;> cases h4 : zOut e <;> simp_all
  have hSO (i : V₀) : (∑ j, ∑ e : ER₀ i j, indicator (zOut' e)) ≤ ∑ j, ∑ e, indicator (zOut e) :=
    sum_le_sum fun j _ ↦ sum_le_sum fun e _ ↦ indicator_mono (hOut i j e)
  have hSI (j : V₀) : (∑ i, ∑ e : ER₀ i j, indicator (zIn' e)) ≤ ∑ i, ∑ e, indicator (zIn e) :=
    sum_le_sum fun i _ ↦ sum_le_sum fun e _ ↦ indicator_mono (hIn i j e)
  have hF {b} (h : b ≤ false) : b = false := by cases b <;> [rfl; nomatch Bool.eq_true_of_true_le h]
  exact ⟨fun i ↦ (hSO i).trans (hL i), fun j ↦ (hSI j).trans (hE j), fun i ↦ (hSO i).trans (hC i),
    fun j ↦ (hSI j).trans (hP j), fun i j e ↦ (add_le_add (indicator_mono (hIn i j e))
    (indicator_mono (hOut i j e))).trans (hD e), (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (indicator_mono (hcomb i j e)) (hCost e)).trans
    hB, fun p h i e ↦ hF (hPr p h i e ▸ hOut i p e), fun c h i e ↦ hF (hCr c h i e ▸ hOut i c e)⟩

/-- Two-mode feasible restructuring set `Z₂(y)` of pairs `(z^{in}, z^{out})`. -/
@[expose] def twoModeFeasibleSet (outLim inLim qParam : V₀ → ℝ) (resCost : Assignment ER₀ ℝ)
    (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (y : InterdictionPlan (SplitHom E₀)) : Set (TwoModePlan ER₀) :=
  {z | IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet y z.1 z.2}

/-- Full pool `⋃_{y ∈ Y} Z₂(y)` of all two-mode restructuring plans feasible for some `y ∈ Y`. -/
@[expose] def allTwoModePool (outLim inLim qParam : V₀ → ℝ) (resCost : Assignment ER₀ ℝ)
    (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) : Set (TwoModePlan ER₀) :=
  ⋃ y ∈ Y, twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet y

@[simp] theorem mem_allTwoModePool_iff {Y : Set (InterdictionPlan (SplitHom E₀))}
    {z : TwoModePlan ER₀} :
    z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y ↔
      ∃ y ∈ Y, IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
        y z.1 z.2 := by
  simp [allTwoModePool, twoModeFeasibleSet]

/-- Defender feasible restructuring set `Z(y)` on `SplitRestHom ER₀` induced by `(zIn, zOut)`. -/
@[expose] def illicitRestructuringSet (outLim inLim qParam : V₀ → ℝ) (resCost : Assignment ER₀ ℝ)
    (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀) (y : InterdictionPlan (SplitHom E₀)) :
    Set (RestructuringPlan (SplitRestHom ER₀)) :=
  {z | ∃ zI zO, IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
    y zI zO ∧ z = SplitRestHom.assignment (combinedRestPlan zI zO)}

/-- Under nonnegative limits, multipliers, and budget, `noTwoModeRestructuring` is feasible for all
`y`. -/
theorem isFeasibleTwoModePlan_noTwoMode (resCost : Assignment ER₀ ℝ)
    (promoSet crossOrgSet : Finset V₀) (hout : ∀ i, 0 ≤ outLim i) (hin : ∀ j, 0 ≤ inLim j)
    (hq : ∀ i, 0 ≤ qParam i) (hr : 0 ≤ resBudget) (y : InterdictionPlan (SplitHom E₀)) :
    IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet y
      noRestructuring noRestructuring :=
  ⟨fun i ↦ by simp [hout i], fun j ↦ by simp [hin j],
    fun i ↦ by simpa using mul_nonneg (hq i) (interdictedChildSum_nonneg y i),
    fun j ↦ by simpa using mul_nonneg (hq j) (interdictedParentSum_nonneg y j),
    fun _ _ _ ↦ by norm_num, by simp [hr], fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩

/-- Under nonnegative limits, multipliers, and budget, `noRestructuring ∈ Z(y)` for all `y`. -/
theorem noRestructuring_mem_illicitRestructuringSet (resCost : Assignment ER₀ ℝ)
    (promoSet crossOrgSet : Finset V₀) (hout : ∀ i, 0 ≤ outLim i) (hin : ∀ j, 0 ≤ inLim j)
    (hq : ∀ i, 0 ≤ qParam i) (hr : 0 ≤ resBudget) (y : InterdictionPlan (SplitHom E₀)) :
    noRestructuring ∈
      illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet y :=
  ⟨noRestructuring, noRestructuring,
    isFeasibleTwoModePlan_noTwoMode resCost promoSet crossOrgSet hout hin hq hr y, by simp⟩

/-- For nonnegative `resCost`, `illicitRestructuringSet` satisfies Definition 1
(`IsMonotonicRestructuring`, `main.tex:317-321`). -/
theorem isMonotonicRestructuring_illicitRestructuringSet (outLim inLim qParam : V₀ → ℝ)
    (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) (Y : Set (InterdictionPlan (SplitHom E₀))) :
    IsMonotonicRestructuring Y
      (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) := by
  rw [isMonotonicRestructuring_def]; rintro y _ _ ⟨zIn, zOut, hfeas, rfl⟩ z' hz'
  let z₀' : RestructuringPlan ER₀ := fun i j e ↦ @z' (i, true) (j, false) e
  refine ⟨projectPlan zIn z₀', projectPlan zOut z₀', hfeas.mono hCost
    (fun _ _ _ ↦ Bool.and_le_left _ _) (fun _ _ _ ↦ Bool.and_le_left _ _),
    funext fun x ↦ funext fun y ↦ funext fun e ↦ ?_⟩
  match x, y, e with
  | (_, false), _, e | (_, true), (_, true), e => exact e.elim
  | (i, true), (j, false), e =>
    have hle : z₀' e ≤ combinedRestPlan zIn zOut e := hz' (i, true) (j, false) e
    simp only [SplitRestHom.assignment_arc, combinedRestPlan_apply, projectPlan_apply] at hle ⊢
    change z₀' e = (zIn e && z₀' e || zOut e && z₀' e)
    cases h1 : zIn e <;> cases h2 : zOut e <;> cases h3 : z₀' e <;> simp only [h1, h2, h3] at hle ⊢
    all_goals first | decide | exact absurd (Bool.eq_true_of_true_le hle) Bool.false_ne_true

end DefenderSet

/-! ### Two-mode linearized duals and Theorem 2 on `ParticipantNetwork` (`main.tex:326-411`) -/

namespace ParticipantNetwork

section TwoModeDual

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  (P : ParticipantNetwork V₀ E₀ ER₀)

/-- Two-mode partial-information dual feasibility matching Eqs. (22)–(23) (`main.tex:476-482`) on
the vertex-split network with uncapacitated terminals `π (P.source, true) = 1` and
`π (P.sink, false) = 0`. Here `π (i, false)` represents `π_i^+` and `π (i, true)` represents
`π_i^-`. -/
@[expose] def IsTwoModeDualFeasible (y : InterdictionPlan (SplitHom E₀))
    (zIn zOut wIn wOut : RestructuringPlan ER₀) (π : V₀ × Bool → ℝ)
    (θ : Assignment (SplitCombinedHom E₀ ER₀) ℝ) : Prop :=
  π (P.source, true) = 1 ∧ π (P.sink, false) = 0 ∧
    (∀ ⦃u v⦄ (a : SplitHom E₀ u v), -indicator (y a) ≤ π v - π u + θ (Sum.inl a)) ∧
    (∀ ⦃i j⦄ (e : ER₀ i j),
      indicator (zOut e) + indicator (wOut e) - 2 ≤
        π (j, false) - π (i, true) + θ (Sum.inr (SplitRestHom.arc e))) ∧
    (∀ ⦃i j⦄ (e : ER₀ i j),
      indicator (zIn e) + indicator (wIn e) - 2 ≤
        π (j, false) - π (i, true) + θ (Sum.inr (SplitRestHom.arc e))) ∧
    0 ≤ θ

/-- Two-mode linearized dual feasibility matching Eq. (14) (`main.tex:357-368`) without projection
indicators (`wIn = wOut = true`). -/
@[expose] def IsTwoModeTlfDualFeasible (y : InterdictionPlan (SplitHom E₀))
    (zIn zOut : RestructuringPlan ER₀) (π : V₀ × Bool → ℝ)
    (θ : Assignment (SplitCombinedHom E₀ ER₀) ℝ) : Prop :=
  π (P.source, true) = 1 ∧ π (P.sink, false) = 0 ∧
    (∀ ⦃u v⦄ (a : SplitHom E₀ u v), -indicator (y a) ≤ π v - π u + θ (Sum.inl a)) ∧
    (∀ ⦃i j⦄ (e : ER₀ i j),
      indicator (zOut e) - 1 ≤ π (j, false) - π (i, true) + θ (Sum.inr (SplitRestHom.arc e))) ∧
    (∀ ⦃i j⦄ (e : ER₀ i j),
      indicator (zIn e) - 1 ≤ π (j, false) - π (i, true) + θ (Sum.inr (SplitRestHom.arc e))) ∧
    0 ≤ θ

theorem isTwoModeTlfDualFeasible_iff_dualAllTrue (y : InterdictionPlan (SplitHom E₀))
    (zIn zOut : RestructuringPlan ER₀) (π : V₀ × Bool → ℝ)
    (θ : Assignment (SplitCombinedHom E₀ ER₀) ℝ) :
    P.IsTwoModeTlfDualFeasible y zIn zOut π θ ↔
      P.IsTwoModeDualFeasible y zIn zOut (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) π θ := by
  simp only [IsTwoModeTlfDualFeasible, IsTwoModeDualFeasible, indicator_true]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact forall₃_congr fun _ _ _ ↦ by constructor <;> intro h <;> linarith
  · exact forall₃_congr fun _ _ _ ↦ by constructor <;> intro h <;> linarith

variable [Fintype V₀] [DecidableEq V₀] [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]

/-- Linearized dual objective value on `P.toRestructuringNetwork`. -/
@[expose] def splitDualObj (θ : Assignment (SplitCombinedHom E₀ ER₀) ℝ) : ℝ :=
  (∑ u, ∑ v, ∑ a : SplitHom E₀ u v, P.toRestructuringNetwork.origCap a * θ (Sum.inl a)) +
    (∑ u, ∑ v, ∑ r : SplitRestHom ER₀ u v, P.toRestructuringNetwork.restCap r * θ (Sum.inr r))

private theorem splitFlow_val_eq_sum_potential (y : InterdictionPlan (SplitHom E₀))
    (z : RestructuringPlan (SplitRestHom ER₀))
    (f : Flow (P.toRestructuringNetwork.effectiveCap y z)
      P.toRestructuringNetwork.source P.toRestructuringNetwork.sink)
    (π : V₀ × Bool → ℝ) (hs : π (P.source, true) = 1) (ht : π (P.sink, false) = 0) :
    f.val = ∑ u, ∑ v, ∑ e : SplitCombinedHom E₀ ER₀ u v, f.toFun e * (π u - π v) := by
  let Q := SplitCombinedHom E₀ ER₀
  have h : (∑ u, ∑ v, ∑ e : Q u v, f.toFun e * (π u - π v)) = ∑ u, -excessAt f.toFun u * π u := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_comm (f := fun u v ↦ (∑ e : Q u v, f.toFun e) * π v)]
    simp only [← Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [excessAt_def]; ring
  rw [h, Fintype.sum_eq_add P.toRestructuringNetwork.source P.toRestructuringNetwork.sink
    P.toRestructuringNetwork.source_ne_sink fun u hu ↦ by simp [f.conserve u hu.1 hu.2],
    f.excessAt_source, ← f.val_def]
  change f.val = - -f.val * π (P.source, true) + -f.val * π (P.sink, false)
  rw [hs, ht]; ring

private theorem flow_term_le {fv dp cap th : ℝ} (act : Bool) (hf0 : 0 ≤ fv) (hc0 : 0 ≤ cap)
    (ht0 : 0 ≤ th) (h0 : act = false → fv ≤ 0) (h1 : act = true → fv ≤ cap ∧ dp ≤ th) :
    fv * dp ≤ cap * th := by
  cases act
  · rw [le_antisymm (h0 rfl) hf0, zero_mul]; exact mul_nonneg hc0 ht0
  · exact (mul_le_mul_of_nonneg_left (h1 rfl).2 hf0).trans
      (mul_le_mul_of_nonneg_right (h1 rfl).1 ht0)

/-- Weak LP duality for `IsTwoModeDualFeasible` with respect to the projected combined plan. -/
theorem maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible {y : InterdictionPlan (SplitHom E₀)}
    {zIn zOut wIn wOut : RestructuringPlan ER₀} {π : V₀ × Bool → ℝ}
    {θ : Assignment (SplitCombinedHom E₀ ER₀) ℝ}
    (hdual : P.IsTwoModeDualFeasible y zIn zOut wIn wOut π θ) :
    P.toRestructuringNetwork.maxFlowVal y (SplitRestHom.assignment (combinedRestPlan
      (projectPlan zIn wIn) (projectPlan zOut wOut))) ≤ P.splitDualObj θ := by
  let zP := SplitRestHom.assignment
    (combinedRestPlan (projectPlan zIn wIn) (projectPlan zOut wOut))
  obtain ⟨f, -, hfv⟩ := P.toRestructuringNetwork.exists_isMaximum_flow y zP
  obtain ⟨hs, ht, hA, hOut, hIn, hθ⟩ := hdual
  rw [← hfv, P.splitFlow_val_eq_sum_potential y zP f π hs ht, splitDualObj]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  refine add_le_add (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ sum_le_sum fun a _ ↦ ?_)
    (sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ sum_le_sum fun r _ ↦ ?_)
  · have hfu := f.le_upper (Sum.inl a)
    exact flow_term_le (!y a) (f.nonneg _) (P.toRestructuringNetwork.origCap_nonneg a) (hθ _ _ _)
      (fun h ↦ by simp at h; simpa [h] using hfu) fun h ↦ ⟨by simp at h; simpa [h] using hfu,
        by simp at h; linarith [hA a, show indicator (y a) = 0 by simp [h]]⟩
  · match u, v, r with
    | (_, false), _, r | (_, true), (_, true), r => exact r.elim
    | (i, true), (j, false), r =>
      let r' := SplitRestHom.arc (ER₀ := ER₀) r; have hfu := f.le_upper (Sum.inr r')
      exact flow_term_le (zP r') (f.nonneg _) (P.restArcCap_nonneg r) (hθ _ _ _)
        (fun hz ↦ by simpa [hz] using hfu) fun hz ↦ ⟨by simpa [hz] using hfu, by
          rcases (by simpa [zP, r'] using hz : (_ ∧ _) ∨ _) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            [have := hIn r; have := hOut r] <;> simp [h1, h2] at this <;> linarith⟩

private theorem sum_mul_ite_compl {Q : V₀ × Bool → V₀ × Bool → Type*} [∀ u v, Fintype (Q u v)]
    (cap act : Assignment Q ℝ) (S : Finset (V₀ × Bool)) :
    (∑ u, ∑ v, ∑ e : Q u v, cap e * (if u ∈ S ∧ v ∉ S then act e else 0)) =
      ∑ u ∈ S, ∑ v ∈ Sᶜ, ∑ e : Q u v, cap e * act e := by
  have h := arrowSum_eq_sum_ite (fun u v (e : Q u v) ↦ cap e * act e) S Sᶜ
  rw [arrowSum_def] at h; rw [h]
  exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun _ _ ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]

/-- Minimum-cut attainment for `IsTwoModeDualFeasible` on the projected combined plan. -/
theorem exists_isTwoModeDualFeasible_eq_maxFlowVal (y : InterdictionPlan (SplitHom E₀))
    (zIn zOut wIn wOut : RestructuringPlan ER₀) :
    ∃ π θ, P.IsTwoModeDualFeasible y zIn zOut wIn wOut π θ ∧
      P.splitDualObj θ = P.toRestructuringNetwork.maxFlowVal y (SplitRestHom.assignment
        (combinedRestPlan (projectPlan zIn wIn) (projectPlan zOut wOut))) := by
  let zP := SplitRestHom.assignment
    (combinedRestPlan (projectPlan zIn wIn) (projectPlan zOut wOut))
  obtain ⟨S, hs, ht, hS⟩ := P.toRestructuringNetwork.exists_minCut_eq_maxFlowVal y zP
  refine ⟨cutPotential S, activeCutArcIndicator y zP S, ⟨cutPotential_of_mem hs,
    cutPotential_of_notMem ht, fun u v a ↦ ?_, fun i j e ↦ ?_, fun i j e ↦ ?_, fun _ _ e ↦
    activeCutArcIndicator_nonneg y zP S e⟩, ?_⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> cases hy : y a <;> simp [hu, hv, hy]
  · by_cases hi : (i, true) ∈ S <;> by_cases hj : (j, false) ∈ S <;>
      cases hzo : zOut e <;> cases hwo : wOut e <;> simp [zP, hi, hj, hzo, hwo] <;>
      linarith [indicator_nonneg (zIn e && wIn e)]
  · by_cases hi : (i, true) ∈ S <;> by_cases hj : (j, false) ∈ S <;>
      cases hzi : zIn e <;> cases hwi : wIn e <;> simp [zP, hi, hj, hzi, hwi] <;>
      linarith [indicator_nonneg (zOut e && wOut e)]
  · rw [hS, splitDualObj, P.toRestructuringNetwork.arrowSum_effectiveCap y zP S Sᶜ]
    simp only [activeCutArcIndicator_inl, activeCutArcIndicator_inr, sum_mul_ite_compl (Q :=
      SplitHom E₀), sum_mul_ite_compl (Q := SplitRestHom ER₀)]

/-- Inner optimal value of the two-mode linearized dual Eq. (14) (`main.tex:357-368`). -/
noncomputable def twoModeTlfInnerVal (y : InterdictionPlan (SplitHom E₀))
    (zIn zOut : RestructuringPlan ER₀) : ℝ :=
  sInf {v | ∃ π θ, P.IsTwoModeTlfDualFeasible y zIn zOut π θ ∧ P.splitDualObj θ = v}

theorem twoModeTlfInnerVal_eq_maxFlowVal (y : InterdictionPlan (SplitHom E₀))
    (zIn zOut : RestructuringPlan ER₀) :
    P.twoModeTlfInnerVal y zIn zOut =
      P.toRestructuringNetwork.maxFlowVal y
        (SplitRestHom.assignment (combinedRestPlan zIn zOut)) := by
  have hproj : combinedRestPlan (projectPlan zIn (fun _ _ _ ↦ true))
      (projectPlan zOut (fun _ _ _ ↦ true)) = combinedRestPlan zIn zOut := by
    funext i j e; simp
  obtain ⟨π₀, θ₀, hfeas₀, hval₀⟩ :=
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal y zIn zOut (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
  rw [hproj] at hval₀
  have hfeas₀' : P.IsTwoModeTlfDualFeasible y zIn zOut π₀ θ₀ :=
    (P.isTwoModeTlfDualFeasible_iff_dualAllTrue y zIn zOut π₀ θ₀).2 hfeas₀
  have hlb : ∀ v ∈ {v | ∃ π θ, P.IsTwoModeTlfDualFeasible y zIn zOut π θ ∧ P.splitDualObj θ = v},
      P.toRestructuringNetwork.maxFlowVal y
        (SplitRestHom.assignment (combinedRestPlan zIn zOut)) ≤ v := by
    rintro v ⟨π, θ, hfeas, rfl⟩
    have hle := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible
      ((P.isTwoModeTlfDualFeasible_iff_dualAllTrue y zIn zOut π θ).1 hfeas)
    rwa [hproj] at hle
  exact le_antisymm (csInf_le ⟨_, hlb⟩ ⟨π₀, θ₀, hfeas₀', hval₀⟩)
    (le_csInf ⟨_, π₀, θ₀, hfeas₀', hval₀⟩ hlb)

/-- Two-mode linearized trilevel optimum Eq. (14) (`main.tex:357-368`) over `Y` and `Z₂`. -/
noncomputable def twoModeTlfOptVal (Y : Set (InterdictionPlan (SplitHom E₀)))
    (Z₂ : InterdictionPlan (SplitHom E₀) → Set (TwoModePlan ER₀)) : ℝ :=
  sInf ((fun y ↦ sSup ((fun z : TwoModePlan ER₀ ↦ P.twoModeTlfInnerVal y z.1 z.2) '' Z₂ y)) '' Y)

/-- Two-mode Theorem 2 (`main.tex:376-390`): the two-mode linearized trilevel dual Eq. (14) equals
`bilevelOptVal` on `P.toRestructuringNetwork`. -/
theorem twoModeTlfOptVal_eq_bilevelOptVal (outLim inLim qParam : V₀ → ℝ)
    (resCost : Assignment ER₀ ℝ) (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) :
    P.twoModeTlfOptVal Y
        (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) =
      P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) := by
  rw [twoModeTlfOptVal, RestructuringNetwork.bilevelOptVal_def]
  congr 1; ext v; simp only [Set.mem_image]
  have hImg : ∀ y, ((fun z : TwoModePlan ER₀ ↦ P.twoModeTlfInnerVal y z.1 z.2) ''
        twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet y) =
      (P.toRestructuringNetwork.maxFlowVal y ''
        illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet y) := by
    intro y; ext r; simp only [Set.mem_image, twoModeFeasibleSet, illicitRestructuringSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨zI, zO⟩, hf, rfl⟩
      exact ⟨_, ⟨zI, zO, hf, rfl⟩, (P.twoModeTlfInnerVal_eq_maxFlowVal y zI zO).symm⟩
    · rintro ⟨_, ⟨zI, zO, hf, rfl⟩, rfl⟩
      exact ⟨(zI, zO), hf, P.twoModeTlfInnerVal_eq_maxFlowVal y zI zO⟩
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [RestructuringNetwork.optResponseVal_def, hImg y]⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, by rw [RestructuringNetwork.optResponseVal_def, hImg y]⟩

/-- Feasibility in the two-mode full-enumeration formulation Eq. (15) (`main.tex:397-411`). -/
@[expose] def IsTwoModeTlfFEFeasible (Y : Set (InterdictionPlan (SplitHom E₀)))
    (Z₂ : InterdictionPlan (SplitHom E₀) → Set (TwoModePlan ER₀))
    (y : InterdictionPlan (SplitHom E₀)) (π : TwoModePlan ER₀ → V₀ × Bool → ℝ)
    (θ : TwoModePlan ER₀ → Assignment (SplitCombinedHom E₀ ER₀) ℝ) (η : ℝ) : Prop :=
  y ∈ Y ∧ ∀ z ∈ Z₂ y, P.splitDualObj (θ z) ≤ η ∧ P.IsTwoModeTlfDualFeasible y z.1 z.2 (π z) (θ z)

/-- Optimal value of the two-mode full-enumeration formulation Eq. (15) (`main.tex:397-411`). -/
noncomputable def twoModeTlfFEOptVal (Y : Set (InterdictionPlan (SplitHom E₀)))
    (Z₂ : InterdictionPlan (SplitHom E₀) → Set (TwoModePlan ER₀)) : ℝ :=
  sInf {η | ∃ y π θ, P.IsTwoModeTlfFEFeasible Y Z₂ y π θ η}

/-- Exact equivalence between the two-mode full-enumeration model Eq. (15) and `bilevelOptVal`. -/
theorem twoModeTlfFEOptVal_eq_bilevelOptVal {outLim inLim qParam : V₀ → ℝ}
    {resCost : Assignment ER₀ ℝ} {resBudget : ℝ} {promoSet crossOrgSet : Finset V₀}
    {Y : Set (InterdictionPlan (SplitHom E₀))} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget
      promoSet crossOrgSet y).Nonempty) :
    P.twoModeTlfFEOptVal Y
        (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) =
      P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) := by
  let Z₂ := twoModeFeasibleSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet
  let N := P.toRestructuringNetwork
  obtain ⟨yStar, hyStar, -, hyEq⟩ := N.exists_isMinOn_bilevelOpt (Z := Z) hY
  have hproj : ∀ z : TwoModePlan ER₀,
      combinedRestPlan (projectPlan z.1 (fun _ _ _ ↦ true))
        (projectPlan z.2 (fun _ _ _ ↦ true)) = combinedRestPlan z.1 z.2 := fun z ↦ by
    funext i j e; simp
  choose πStar θStar hStar using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal yStar z.1 z.2
      (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
  have hfeStar : P.IsTwoModeTlfFEFeasible Y Z₂ yStar πStar θStar (N.bilevelOptVal Y Z) := by
    refine ⟨hyStar, fun z hz ↦ ⟨?_, (P.isTwoModeTlfDualFeasible_iff_dualAllTrue _ _ _ _ _).2
      (hStar z).1⟩⟩
    rw [(hStar z).2, hproj z, ← hyEq]
    exact N.maxFlowVal_le_optResponseVal ⟨z.1, z.2, hz, rfl⟩
  have hlb : ∀ η ∈ {η | ∃ y π θ, P.IsTwoModeTlfFEFeasible Y Z₂ y π θ η},
      N.bilevelOptVal Y Z ≤ η := by
    rintro η ⟨y, π, θ, hy, hall⟩
    have hZy : (Z y).Nonempty := by
      obtain ⟨z₀, hz₀⟩ := hZ y hy; exact ⟨_, z₀.1, z₀.2, hz₀, rfl⟩
    refine (N.bilevelOptVal_le hy).trans (N.optResponseVal_le hZy ?_)
    rintro _ ⟨zI, zO, hf, rfl⟩
    obtain ⟨hη, hdual⟩ := hall (zI, zO) hf
    have hle := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible
      ((P.isTwoModeTlfDualFeasible_iff_dualAllTrue _ _ _ _ _).1 hdual)
    rw [hproj (zI, zO)] at hle
    exact hle.trans hη
  exact le_antisymm (csInf_le ⟨_, hlb⟩ ⟨yStar, πStar, θStar, hfeStar⟩)
    (le_csInf ⟨_, yStar, πStar, θStar, hfeStar⟩ hlb)

end TwoModeDual

end ParticipantNetwork

/-! ### Section 5 Eq. (27) full-plan binary feasibility indicator `f^k` (`main.tex:610-628`) -/

section FullPlanIndicator

variable {V : Type u} {AR : V → V → Type w} [Fintype V] [∀ u v, Fintype (AR u v)]

private theorem single_le_double_sum_ind {α : Type*} [Fintype α] {β : α → Type*}
    [∀ a, Fintype (β a)] {f : ∀ a, β a → ℝ} (hf : ∀ a b, 0 ≤ f a b) (a₀ : α) (b₀ : β a₀) :
    f a₀ b₀ ≤ ∑ a, ∑ b, f a b :=
  (Finset.single_le_sum (fun b _ ↦ hf a₀ b) (mem_univ b₀)).trans
    (Finset.single_le_sum (f := fun a ↦ ∑ b, f a b)
      (fun a _ ↦ sum_nonneg fun b _ ↦ hf a b) (mem_univ a₀))

/-- Single-mode linear inequality enforcing the binary full-plan feasibility indicator `f`. -/
@[expose] def fullPlanFeasibleConstraint (z w : RestructuringPlan AR) (f : Bool) : Prop :=
  (∑ u, ∑ v, ∑ e : AR u v, if z e = true then indicator (w e) else 0) -
    (∑ u, ∑ v, ∑ e : AR u v, if z e = true then (1 : ℝ) else 0) + 1 ≤ indicator f

private theorem fullPlan_diff_eq (z w : RestructuringPlan AR) :
    (∑ u, ∑ v, ∑ e : AR u v, if z e = true then indicator (w e) else 0) -
      (∑ u, ∑ v, ∑ e : AR u v, if z e = true then (1 : ℝ) else 0) =
      -∑ u, ∑ v, ∑ e : AR u v, indicator (z e && !w e) := by
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun e _ ↦ by
    cases z e <;> cases w e <;> simp

/-- `f = false` satisfies `fullPlanFeasibleConstraint z w` iff `z` activates an arc where `w` is
`false`, and `f = true` is uniquely forced iff `z ≤ w`. -/
theorem min_fullPlanFeasible_iff (z w : RestructuringPlan AR) :
    (fullPlanFeasibleConstraint z w false ↔ ∃ u v : V, ∃ e : AR u v, z e = true ∧ w e = false) ∧
      ((∀ f : Bool, fullPlanFeasibleConstraint z w f → f = true) ↔ z ≤ w) := by
  have hfalse : fullPlanFeasibleConstraint z w false ↔
      ∃ u v : V, ∃ e : AR u v, z e = true ∧ w e = false := by
    rw [fullPlanFeasibleConstraint, fullPlan_diff_eq, indicator_false]
    refine ⟨fun hle ↦ ?_, fun ⟨u₀, v₀, e₀, hz₀, hw₀⟩ ↦ ?_⟩
    · by_contra hall; push Not at hall
      rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        cases hz : z e <;> cases hw : w e <;> simp_all [hall u v e]] at hle; linarith
    · have h1 : (1 : ℝ) ≤ ∑ u, ∑ v, ∑ e : AR u v, indicator (z e && !w e) := by
        simpa [hz₀, hw₀] using
          (Finset.single_le_sum (fun e _ ↦ indicator_nonneg (z e && !w e)) (mem_univ e₀)).trans
            (single_le_double_sum_ind (β := fun _ ↦ V)
              (f := fun u v ↦ ∑ e : AR u v, indicator (z e && !w e))
              (fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _) u₀ v₀)
      linarith
  refine ⟨hfalse, fun h u v e ↦ ?_, fun hle f hf ↦ ?_⟩
  · cases hze : z e; · exact Bool.false_le _
    cases hwe : w e <;> [exact Bool.noConfusion (h false (hfalse.2 ⟨u, v, e, hze, hwe⟩)); rfl]
  · cases f <;> [skip; rfl]; obtain ⟨u, v, e, hze, hwe⟩ := hfalse.1 hf
    exact absurd (Bool.eq_true_of_true_le (hze ▸ hle u v e)) (by simp [hwe])

/-- Exact two-mode Section 5 Eq. (27) (`main.tex:622-625`) linear inequality enforcing the binary
full-plan feasibility indicator `f^k` of `(z^{in,k}, z^{out,k})` under `(w^{in,k}, w^{out,k})`. -/
@[expose] def twoModeFullPlanFeasibleConstraint (zIn zOut wIn wOut : RestructuringPlan AR)
    (f : Bool) : Prop :=
  ((∑ u, ∑ v, ∑ e : AR u v, if zOut e = true then indicator (wOut e) else 0) -
    (∑ u, ∑ v, ∑ e : AR u v, if zOut e = true then (1 : ℝ) else 0)) +
  ((∑ u, ∑ v, ∑ e : AR u v, if zIn e = true then indicator (wIn e) else 0) -
    (∑ u, ∑ v, ∑ e : AR u v, if zIn e = true then (1 : ℝ) else 0)) + 1 ≤ indicator f

/-- Exact characterization of Section 5 Eq. (27) (`main.tex:622-627`): `f = false` is feasible iff
some active arc of `zOut` or `zIn` is ineligible under `wOut` or `wIn`, and `f = true` is uniquely
forced iff `zIn ≤ wIn ∧ zOut ≤ wOut`. -/
theorem min_twoModeFullPlanFeasible_iff (zIn zOut wIn wOut : RestructuringPlan AR) :
    (twoModeFullPlanFeasibleConstraint zIn zOut wIn wOut false ↔
      (∃ u v : V, ∃ e : AR u v, zOut e = true ∧ wOut e = false) ∨
      (∃ u v : V, ∃ e : AR u v, zIn e = true ∧ wIn e = false)) ∧
    ((∀ f : Bool, twoModeFullPlanFeasibleConstraint zIn zOut wIn wOut f → f = true) ↔
      zIn ≤ wIn ∧ zOut ≤ wOut) := by
  have hsumNonneg (z w : RestructuringPlan AR) :
      0 ≤ ∑ u, ∑ v, ∑ e : AR u v, indicator (z e && !w e) :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _
  have hfalse : twoModeFullPlanFeasibleConstraint zIn zOut wIn wOut false ↔
      (∃ u v : V, ∃ e : AR u v, zOut e = true ∧ wOut e = false) ∨
      (∃ u v : V, ∃ e : AR u v, zIn e = true ∧ wIn e = false) := by
    rw [twoModeFullPlanFeasibleConstraint, fullPlan_diff_eq zOut wOut, fullPlan_diff_eq zIn wIn,
      indicator_false]
    constructor
    · intro hle
      by_contra hall; push Not at hall
      have h1 : (∑ u, ∑ v, ∑ e : AR u v, indicator (zOut e && !wOut e)) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by
          cases hz : zOut e <;> cases hw : wOut e <;> simp_all [hall.1 u v e]
      have h2 : (∑ u, ∑ v, ∑ e : AR u v, indicator (zIn e && !wIn e)) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun e _ ↦ by
          cases hz : zIn e <;> cases hw : wIn e <;> simp_all [hall.2 u v e]
      linarith
    · rintro (⟨u₀, v₀, e₀, hz₀, hw₀⟩ | ⟨u₀, v₀, e₀, hz₀, hw₀⟩)
      · have h1 : (1 : ℝ) ≤ ∑ u, ∑ v, ∑ e : AR u v, indicator (zOut e && !wOut e) := by
          simpa [hz₀, hw₀] using
            (Finset.single_le_sum (fun e _ ↦ indicator_nonneg (zOut e && !wOut e))
              (mem_univ e₀)).trans (single_le_double_sum_ind (β := fun _ ↦ V)
                (f := fun u v ↦ ∑ e : AR u v, indicator (zOut e && !wOut e))
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _) u₀ v₀)
        linarith [hsumNonneg zIn wIn]
      · have h2 : (1 : ℝ) ≤ ∑ u, ∑ v, ∑ e : AR u v, indicator (zIn e && !wIn e) := by
          simpa [hz₀, hw₀] using
            (Finset.single_le_sum (fun e _ ↦ indicator_nonneg (zIn e && !wIn e))
              (mem_univ e₀)).trans (single_le_double_sum_ind (β := fun _ ↦ V)
                (f := fun u v ↦ ∑ e : AR u v, indicator (zIn e && !wIn e))
                (fun _ _ ↦ sum_nonneg fun _ _ ↦ indicator_nonneg _) u₀ v₀)
        linarith [hsumNonneg zOut wOut]
  refine ⟨hfalse, fun h ↦ ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩, fun ⟨hIn, hOut⟩ f hf ↦ ?_⟩
  · cases hze : zIn e; · exact Bool.false_le _
    cases hwe : wIn e <;>
      [exact Bool.noConfusion (h false (hfalse.2 (Or.inr ⟨u, v, e, hze, hwe⟩))); rfl]
  · cases hze : zOut e; · exact Bool.false_le _
    cases hwe : wOut e <;>
      [exact Bool.noConfusion (h false (hfalse.2 (Or.inl ⟨u, v, e, hze, hwe⟩))); rfl]
  · cases f <;> [skip; rfl]
    rcases hfalse.1 hf with ⟨u, v, e, hze, hwe⟩ | ⟨u, v, e, hze, hwe⟩
    · exact absurd (Bool.eq_true_of_true_le (hze ▸ hOut u v e)) (by simp [hwe])
    · exact absurd (Bool.eq_true_of_true_le (hze ▸ hIn u v e)) (by simp [hwe])

end FullPlanIndicator

end Papers.arxiv_2011_07093
