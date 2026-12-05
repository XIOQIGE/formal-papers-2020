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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.AugmentingPath
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
import TauCeti.Combinatorics.Network.MinimumCut.Residual
import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Restructuring Networks and Effective Maximum Flow

This module defines the foundational network and flow objects for the maximum flow network
interdiction problem with restructuring (MFNIP-R) from Kosmas, Sharkey, Mitchell, Maass, and
Martin (`arXiv:2011.07093v4`, updated 2022-12-02). A restructuring network consists of a vertex
type `V`, original arcs `A`, restructurable arcs `AR`, nonnegative real capacities on both arc
families, and distinct source and sink vertices.

The attacker chooses a binary interdiction plan `y : InterdictionPlan A` setting interdicted
original arc capacities to zero, the defender chooses a binary restructuring plan
`z : RestructuringPlan AR` activating selected restructurable arcs, and a maximum flow is routed
from `source` to `sink` in the resulting effective network.

## Main declarations

- `Papers.arxiv_2011_07093.RestructuringNetwork`: directed network with original arcs,
  restructurable arcs, nonnegative capacities, and distinct source and sink.
- `Papers.arxiv_2011_07093.CombinedHom`, `InterdictionPlan`, `RestructuringPlan`,
  `noInterdiction`, `noRestructuring`, `singleArcPlan`, `indicator`: combined arc family and
  binary decision plans.
- `Papers.arxiv_2011_07093.RestructuringNetwork.effectiveCap`, `interdictedCap`,
  `toEffectiveNetwork`: post-interdiction and post-restructuring arc capacities.
- `Papers.arxiv_2011_07093.RestructuringNetwork.maxFlowVal`: maximum source-to-sink flow value
  under plans `(y, z)`, with max-flow/min-cut duality, monotonicity, and lifting/restriction APIs
  between original-arc flows and combined-arc flows.

## Source correspondence

- Section 2.1 problem description (`main.tex:83-134`): `RestructuringNetwork`, `CombinedHom`,
  `InterdictionPlan`, `RestructuringPlan`, `effectiveCap`, `maxFlowVal`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset

universe u v w

/-! ### Core network and plan definitions -/

/-- A directed network with original arcs `A`, restructurable arcs `AR`, nonnegative capacities on
both families, and distinct source and sink vertices. -/
@[ext]
structure RestructuringNetwork (V : Type u) (A : V → V → Type v) (AR : V → V → Type w) where
  /-- Capacities on the original arcs `A`. -/
  origCap : TauCeti.Assignment A ℝ
  /-- Capacities on the restructurable arcs `AR`. -/
  restCap : TauCeti.Assignment AR ℝ
  /-- Every original arc has nonnegative capacity. -/
  origCap_nonneg : ∀ ⦃u v⦄ (e : A u v), 0 ≤ origCap e
  /-- Every restructurable arc has nonnegative capacity. -/
  restCap_nonneg : ∀ ⦃u v⦄ (e : AR u v), 0 ≤ restCap e
  /-- The source vertex. -/
  source : V
  /-- The sink vertex. -/
  sink : V
  /-- The source and sink vertices are distinct. -/
  source_ne_sink : source ≠ sink

/-- The combined arc family `A ∪ A^R`, represented as a disjoint sum of original and
restructurable arcs between each pair of vertices. -/
abbrev CombinedHom {V : Type u} (A : V → V → Type v) (AR : V → V → Type w) (u v : V) :
    Type (max v w) :=
  A u v ⊕ AR u v

/-- An interdiction plan assigns a Boolean decision to each original arc, where `true` indicates
that the arc is interdicted. -/
abbrev InterdictionPlan {V : Type u} (A : V → V → Type v) : Type (max u v) :=
  TauCeti.Assignment A Bool

/-- A restructuring plan assigns a Boolean decision to each restructurable arc, where `true`
indicates that the arc is restructured into the network. -/
abbrev RestructuringPlan {V : Type u} (AR : V → V → Type w) : Type (max u w) :=
  TauCeti.Assignment AR Bool

section Plans

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

/-- The trivial interdiction plan that interdicts no original arcs. -/
def noInterdiction : InterdictionPlan A :=
  fun _ _ _ ↦ false

/-- The trivial restructuring plan that restructures no arcs. -/
def noRestructuring : RestructuringPlan AR :=
  fun _ _ _ ↦ false

theorem noInterdiction_def : (noInterdiction : InterdictionPlan A) = fun _ _ _ ↦ false := by
  rfl

theorem noRestructuring_def : (noRestructuring : RestructuringPlan AR) = fun _ _ _ ↦ false := by
  rfl

@[simp]
theorem noInterdiction_apply {x y : V} (e : A x y) :
    (noInterdiction : InterdictionPlan A) e = false := by
  rfl

@[simp]
theorem noRestructuring_apply {x y : V} (e : AR x y) :
    (noRestructuring : RestructuringPlan AR) e = false := by
  rfl

theorem noInterdiction_le (y : InterdictionPlan A) : noInterdiction ≤ y :=
  fun _ _ _ ↦ Bool.false_le _

theorem noRestructuring_le (z : RestructuringPlan AR) : noRestructuring ≤ z :=
  fun _ _ _ ↦ Bool.false_le _

/-- The restructuring plan that activates solely a single restructurable arc `e₀` and leaves all
other restructurable arcs inactive. -/
noncomputable def singleArcPlan {x₀ y₀ : V} (e₀ : AR x₀ y₀) : RestructuringPlan AR :=
  fun x y e ↦
    @decide ((⟨x, y, e⟩ : Σ u v, AR u v) = ⟨x₀, y₀, e₀⟩) (Classical.propDecidable _)

@[simp]
theorem singleArcPlan_self {x₀ y₀ : V} (e₀ : AR x₀ y₀) :
    singleArcPlan e₀ e₀ = true := by
  simp [singleArcPlan]

theorem singleArcPlan_of_ne {x₀ y₀ x y : V} (e₀ : AR x₀ y₀) {e : AR x y}
    (hne : (⟨x, y, e⟩ : Σ u v, AR u v) ≠ ⟨x₀, y₀, e₀⟩) :
    singleArcPlan e₀ e = false := by
  simp [singleArcPlan, hne]

@[simp]
theorem singleArcPlan_eq_true_iff {x₀ y₀ x y : V} (e₀ : AR x₀ y₀) {e : AR x y} :
    singleArcPlan e₀ e = true ↔ (⟨x, y, e⟩ : Σ u v, AR u v) = ⟨x₀, y₀, e₀⟩ := by
  simp [singleArcPlan]

theorem singleArcPlan_eq_false_iff {x₀ y₀ x y : V} (e₀ : AR x₀ y₀) {e : AR x y} :
    singleArcPlan e₀ e = false ↔ (⟨x, y, e⟩ : Σ u v, AR u v) ≠ ⟨x₀, y₀, e₀⟩ := by
  simp [singleArcPlan]

end Plans

/-! ### Boolean-to-real indicator -/

/-- The `{0, 1}` real indicator of a Boolean decision: `1` for `true` and `0` for `false`. -/
def indicator (b : Bool) : ℝ :=
  if b then 1 else 0

theorem indicator_def (b : Bool) : indicator b = if b then 1 else 0 := by
  rfl

@[simp] theorem indicator_false : indicator false = 0 := by simp [indicator_def]

@[simp] theorem indicator_true : indicator true = 1 := by simp [indicator_def]

@[simp]
theorem indicator_eq_zero_iff {b : Bool} : indicator b = 0 ↔ b = false := by
  cases b <;> simp

@[simp]
theorem indicator_eq_one_iff {b : Bool} : indicator b = 1 ↔ b = true := by
  cases b <;> simp

theorem indicator_nonneg (b : Bool) : 0 ≤ indicator b := by cases b <;> simp

theorem indicator_le_one (b : Bool) : indicator b ≤ 1 := by cases b <;> simp

theorem indicator_le_iff {a b : Bool} : indicator a ≤ indicator b ↔ a ≤ b := by
  cases a <;> cases b <;> norm_num

theorem indicator_mono : Monotone indicator :=
  fun _ _ hab ↦ indicator_le_iff.2 hab

theorem one_sub_indicator_nonneg (b : Bool) : 0 ≤ 1 - indicator b := by cases b <;> simp

theorem one_sub_indicator_le_one (b : Bool) : 1 - indicator b ≤ 1 := by cases b <;> simp

theorem one_sub_indicator_false : 1 - indicator false = 1 := by simp

theorem one_sub_indicator_true : 1 - indicator true = 0 := by simp

theorem indicator_and_eq_mul (a b : Bool) : indicator (a && b) = indicator a * indicator b := by
  cases a <;> cases b <;> simp

theorem indicator_and_eq_max (a b : Bool) :
    indicator (a && b) = max 0 (indicator a + indicator b - 1) := by
  cases a <;> cases b <;> norm_num

theorem indicator_or_eq (a b : Bool) :
    indicator (a || b) = indicator a + indicator b - indicator a * indicator b := by
  cases a <;> cases b <;> norm_num

/-! ### Effective and interdicted capacities -/

namespace RestructuringNetwork

section EffectiveCap

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable (N : RestructuringNetwork V A AR)

/-- The post-interdiction capacity assignment on the original arcs `A` before any restructuring:
arc `e` has capacity `u(e) (1 - y(e))`. -/
def interdictedCap (y : InterdictionPlan A) : TauCeti.Assignment A ℝ :=
  fun _ _ e ↦ N.origCap e * (1 - indicator (y e))

theorem interdictedCap_def (y : InterdictionPlan A) :
    N.interdictedCap y = fun _ _ e ↦ N.origCap e * (1 - indicator (y e)) := by
  rfl

@[simp, grind =]
theorem interdictedCap_apply (y : InterdictionPlan A) {x x' : V} (e : A x x') :
    N.interdictedCap y e = N.origCap e * (1 - indicator (y e)) := by
  rfl

@[simp]
theorem interdictedCap_noInterdiction : N.interdictedCap noInterdiction = N.origCap := by
  ext x x' e
  simp

theorem interdictedCap_nonneg (y : InterdictionPlan A) : 0 ≤ N.interdictedCap y :=
  fun _ _ e ↦ mul_nonneg (N.origCap_nonneg e) (one_sub_indicator_nonneg (y e))

theorem interdictedCap_le_origCap (y : InterdictionPlan A) : N.interdictedCap y ≤ N.origCap :=
  fun _ _ e ↦ mul_le_of_le_one_right (N.origCap_nonneg e) (one_sub_indicator_le_one (y e))

/-- The effective arc capacity assignment on `CombinedHom A AR` after applying interdiction plan
`y` and restructuring plan `z`: original arc `e` has capacity `u(e) (1 - y(e))` and restructurable
arc `e` has capacity `u(e) z(e)`. -/
def effectiveCap (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    TauCeti.Assignment (CombinedHom A AR) ℝ :=
  fun _ _ e ↦ Sum.elim
    (fun a ↦ N.origCap a * (1 - indicator (y a)))
    (fun r ↦ N.restCap r * indicator (z r)) e

theorem effectiveCap_def (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.effectiveCap y z = fun _ _ e ↦ Sum.elim
      (fun a ↦ N.origCap a * (1 - indicator (y a)))
      (fun r ↦ N.restCap r * indicator (z r)) e := by
  rfl

@[simp, grind =]
theorem effectiveCap_inl (y : InterdictionPlan A) (z : RestructuringPlan AR) {x x' : V}
    (e : A x x') :
    N.effectiveCap y z (Sum.inl e) = N.origCap e * (1 - indicator (y e)) := by
  rfl

@[simp, grind =]
theorem effectiveCap_inr (y : InterdictionPlan A) (z : RestructuringPlan AR) {x x' : V}
    (e : AR x x') :
    N.effectiveCap y z (Sum.inr e) = N.restCap e * indicator (z e) := by
  rfl

theorem effectiveCap_nonneg (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    0 ≤ N.effectiveCap y z := by
  intro x x' e
  cases e with
  | inl a =>
    rw [effectiveCap_inl]
    exact mul_nonneg (N.origCap_nonneg a) (one_sub_indicator_nonneg (y a))
  | inr r =>
    rw [effectiveCap_inr]
    exact mul_nonneg (N.restCap_nonneg r) (indicator_nonneg (z r))

/-- The canonical `TauCeti.Network` associated with `(y, z)` via `effectiveCap`. -/
def toEffectiveNetwork (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    TauCeti.Network ℝ V :=
  TauCeti.Network.ofCapacity (CombinedHom A AR) (N.effectiveCap y z)
    (fun {_ _} e ↦ N.effectiveCap_nonneg y z _ _ e)

theorem effectiveCap_mono_restructuring (y : InterdictionPlan A)
    {z₁ z₂ : RestructuringPlan AR} (hz : z₁ ≤ z₂) :
    N.effectiveCap y z₁ ≤ N.effectiveCap y z₂ := by
  intro x x' e
  cases e with
  | inl a => simp
  | inr r =>
    simp only [effectiveCap_inr]
    exact mul_le_mul_of_nonneg_left (indicator_mono (hz x x' r)) (N.restCap_nonneg r)

theorem effectiveCap_anti_interdiction {y₁ y₂ : InterdictionPlan A} (hy : y₁ ≤ y₂)
    (z : RestructuringPlan AR) :
    N.effectiveCap y₂ z ≤ N.effectiveCap y₁ z := by
  intro x x' e
  cases e with
  | inl a =>
    simp only [effectiveCap_inl]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (indicator_mono (hy x x' a)) 1) (N.origCap_nonneg a)
  | inr r => simp

/-- The arrow sum of effective capacities from `S` to `T` splits into the sum over original arcs
and the sum over restructurable arcs. -/
theorem arrowSum_effectiveCap [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
    (y : InterdictionPlan A) (z : RestructuringPlan AR) (S T : Finset V) :
    TauCeti.arrowSum (N.effectiveCap y z) S T =
      (∑ x ∈ S, ∑ x' ∈ T, ∑ e : A x x', N.origCap e * (1 - indicator (y e))) +
        (∑ x ∈ S, ∑ x' ∈ T, ∑ e : AR x x', N.restCap e * indicator (z e)) := by
  simp only [TauCeti.arrowSum_def, Fintype.sum_sum_type, effectiveCap_inl, effectiveCap_inr,
    Finset.sum_add_distrib]

end EffectiveCap

/-! ### Maximum flow value and duality -/

section MaxFlow

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
variable (N : RestructuringNetwork V A AR)

/-- The maximum flow value from `N.source` to `N.sink` in the effective network determined by
interdiction plan `y` and restructuring plan `z`. -/
noncomputable def maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR) : ℝ :=
  (Classical.choose (TauCeti.Flow.exists_isMaximum (s := N.source) (t := N.sink)
    (N.effectiveCap_nonneg y z))).val

/-- There exists a maximum ordinary flow in the effective network for `(y, z)` whose value equals
`N.maxFlowVal y z`. -/
theorem exists_isMaximum_flow (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    ∃ f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink,
      f.IsMaximum ∧ f.val = N.maxFlowVal y z :=
  ⟨Classical.choose (TauCeti.Flow.exists_isMaximum (s := N.source) (t := N.sink)
      (N.effectiveCap_nonneg y z)),
    Classical.choose_spec (TauCeti.Flow.exists_isMaximum (s := N.source) (t := N.sink)
      (N.effectiveCap_nonneg y z)),
    rfl⟩

/-- Every feasible ordinary flow in the effective network has value at most `N.maxFlowVal y z`. -/
theorem flow_val_le_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink) :
    f.val ≤ N.maxFlowVal y z := by
  obtain ⟨g, hg, hgv⟩ := N.exists_isMaximum_flow y z
  rw [← hgv]
  exact TauCeti.Flow.isMaximum_iff.1 hg f

/-- Any maximum ordinary flow in the effective network has value `N.maxFlowVal y z`. -/
theorem maxFlowVal_eq_of_isMaximum (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink} (hf : f.IsMaximum) :
    N.maxFlowVal y z = f.val := by
  obtain ⟨g, hg, hgv⟩ := N.exists_isMaximum_flow y z
  rw [← hgv]
  exact le_antisymm (TauCeti.Flow.isMaximum_iff.1 hf g) (TauCeti.Flow.isMaximum_iff.1 hg f)

/-- A feasible flow in the effective network is maximum iff its value equals `N.maxFlowVal y z`. -/
theorem isMaximum_iff_val_eq_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink) :
    f.IsMaximum ↔ f.val = N.maxFlowVal y z := by
  constructor
  · exact fun hf ↦ (N.maxFlowVal_eq_of_isMaximum y z hf).symm
  · intro hval
    rw [TauCeti.Flow.isMaximum_iff]
    intro g
    rw [hval]
    exact N.flow_val_le_maxFlowVal y z g

/-- The maximum flow value is nonnegative. -/
theorem maxFlowVal_nonneg (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    0 ≤ N.maxFlowVal y z := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y z
  rw [← hfv]
  exact f.val_nonneg

/-- Weak duality: `N.maxFlowVal y z` is at most the capacity of any `source`-to-`sink` cut. -/
theorem maxFlowVal_le_cut [DecidableEq V] (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {S : Finset V} (hs : N.source ∈ S) (ht : N.sink ∉ S) :
    N.maxFlowVal y z ≤ TauCeti.arrowSum (N.effectiveCap y z) S Sᶜ := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y z
  rw [← hfv]
  exact f.val_le_arrowSum hs ht

/-- Strong duality (max-flow/min-cut): there exists a `source`-to-`sink` cut whose effective
capacity equals `N.maxFlowVal y z`. -/
theorem exists_minCut_eq_maxFlowVal [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) :
    ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧
      N.maxFlowVal y z = TauCeti.arrowSum (N.effectiveCap y z) S Sᶜ := by
  obtain ⟨f, hf, hfv⟩ := N.exists_isMaximum_flow y z
  obtain ⟨S, hs, ht, hS⟩ := hf.exists_val_eq_arrowSum N.source_ne_sink
  exact ⟨S, hs, ht, hfv.symm.trans hS⟩

/-- The maximum flow value equals the minimum cut value `pairMinimumValue` of the effective
cut-capacity function. -/
theorem maxFlowVal_eq_pairMinimumValue [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) :
    N.maxFlowVal y z =
      TauCeti.TerminalCut.pairMinimumValue
        (fun S : Finset V ↦ TauCeti.arrowSum (N.effectiveCap y z) S Sᶜ)
        N.source N.sink := by
  obtain ⟨f, hf, hfv⟩ := N.exists_isMaximum_flow y z
  have hmax : f.toBoundedFlow.IsMaximum := (TauCeti.Flow.isMaximum_toBoundedFlow f).2 hf
  have hval := hmax.val_eq_pairMinimumValue
  have hcut : TauCeti.cutBound (0 : TauCeti.Assignment (CombinedHom A AR) ℝ) (N.effectiveCap y z) =
      fun S : Finset V ↦ TauCeti.arrowSum (N.effectiveCap y z) S Sᶜ :=
    funext (TauCeti.cutBound_zero_left (N.effectiveCap y z))
  rw [← hfv, ← hcut]
  exact hval

/-- Adding more restructured arcs cannot decrease the maximum flow value. -/
theorem maxFlowVal_mono_restructuring (y : InterdictionPlan A)
    {z₁ z₂ : RestructuringPlan AR} (hz : z₁ ≤ z₂) :
    N.maxFlowVal y z₁ ≤ N.maxFlowVal y z₂ := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y z₁
  have hle : N.effectiveCap y z₁ ≤ N.effectiveCap y z₂ := N.effectiveCap_mono_restructuring y hz
  let f' : TauCeti.Flow (N.effectiveCap y z₂) N.source N.sink :=
    { toFun := f.toFun
      mem_Icc := ⟨f.mem_Icc.1, f.mem_Icc.2.trans hle⟩
      conserve := f.conserve
      excessAt_sink_nonneg := f.excessAt_sink_nonneg }
  have hval : f'.val = f.val := by
    rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
  rw [← hfv, ← hval]
  exact N.flow_val_le_maxFlowVal y z₂ f'

/-- Interdicting more original arcs cannot increase the maximum flow value. -/
theorem maxFlowVal_anti_interdiction {y₁ y₂ : InterdictionPlan A} (hy : y₁ ≤ y₂)
    (z : RestructuringPlan AR) :
    N.maxFlowVal y₂ z ≤ N.maxFlowVal y₁ z := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y₂ z
  have hle : N.effectiveCap y₂ z ≤ N.effectiveCap y₁ z := N.effectiveCap_anti_interdiction hy z
  let f' : TauCeti.Flow (N.effectiveCap y₁ z) N.source N.sink :=
    { toFun := f.toFun
      mem_Icc := ⟨f.mem_Icc.1, f.mem_Icc.2.trans hle⟩
      conserve := f.conserve
      excessAt_sink_nonneg := f.excessAt_sink_nonneg }
  have hval : f'.val = f.val := by
    rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
  rw [← hfv, ← hval]
  exact N.flow_val_le_maxFlowVal y₁ z f'

private theorem excessAt_liftOrigAssignment (g : TauCeti.Assignment A ℝ) (v : V) :
    TauCeti.excessAt
      (fun x x' (e : CombinedHom A AR x x') ↦ Sum.elim (fun a ↦ g a) (fun _ ↦ (0 : ℝ)) e) v =
      TauCeti.excessAt g v := by
  simp [TauCeti.excessAt_def, Fintype.sum_sum_type]

/-- Lift a flow on the post-interdiction original network `N.interdictedCap y` to a flow in the
effective network for `(y, z)`, sending zero flow on all restructurable arcs. -/
def liftInterdictedFlow (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.interdictedCap y) N.source N.sink) :
    TauCeti.Flow (N.effectiveCap y z) N.source N.sink where
  toFun _ _ e := Sum.elim (fun a ↦ f.toFun a) (fun _ ↦ 0) e
  mem_Icc := by
    refine ⟨fun _ _ e ↦ ?_, fun _ _ e ↦ ?_⟩
    · cases e with
      | inl a => exact f.nonneg a
      | inr r => exact le_rfl
    · cases e with
      | inl a => simpa [effectiveCap_inl, interdictedCap_apply] using f.le_upper a
      | inr r =>
        simpa [effectiveCap_inr] using mul_nonneg (N.restCap_nonneg r) (indicator_nonneg (z r))
  conserve v hvs hvt := by
    rw [excessAt_liftOrigAssignment]
    exact f.conserve v hvs hvt
  excessAt_sink_nonneg := by
    rw [excessAt_liftOrigAssignment]
    exact f.excessAt_sink_nonneg

@[simp]
theorem liftInterdictedFlow_toFun_inl (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.interdictedCap y) N.source N.sink) {x x' : V} (e : A x x') :
    (N.liftInterdictedFlow y z f).toFun (Sum.inl e) = f.toFun e := by
  rfl

@[simp]
theorem liftInterdictedFlow_toFun_inr (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.interdictedCap y) N.source N.sink) {x x' : V} (e : AR x x') :
    (N.liftInterdictedFlow y z f).toFun (Sum.inr e) = 0 := by
  rfl

@[simp]
theorem liftInterdictedFlow_val (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.interdictedCap y) N.source N.sink) :
    (N.liftInterdictedFlow y z f).val = f.val := by
  rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
  exact excessAt_liftOrigAssignment f.toFun N.sink

/-- Lift an ordinary flow on the original arcs `A` to a flow in the effective network with no
interdiction and any restructuring plan `z`, sending zero flow on all restructurable arcs. -/
def liftOrigFlow (z : RestructuringPlan AR)
    (f : TauCeti.Flow N.origCap N.source N.sink) :
    TauCeti.Flow (N.effectiveCap noInterdiction z) N.source N.sink where
  toFun _ _ e := Sum.elim (fun a ↦ f.toFun a) (fun _ ↦ 0) e
  mem_Icc := by
    refine ⟨fun _ _ e ↦ ?_, fun _ _ e ↦ ?_⟩
    · cases e with
      | inl a => exact f.nonneg a
      | inr r => exact le_rfl
    · cases e with
      | inl a => simpa [effectiveCap_inl] using f.le_upper a
      | inr r =>
        simpa [effectiveCap_inr] using mul_nonneg (N.restCap_nonneg r) (indicator_nonneg (z r))
  conserve v hvs hvt := by
    rw [excessAt_liftOrigAssignment]
    exact f.conserve v hvs hvt
  excessAt_sink_nonneg := by
    rw [excessAt_liftOrigAssignment]
    exact f.excessAt_sink_nonneg

@[simp]
theorem liftOrigFlow_toFun_inl (z : RestructuringPlan AR)
    (f : TauCeti.Flow N.origCap N.source N.sink) {x x' : V} (e : A x x') :
    (N.liftOrigFlow z f).toFun (Sum.inl e) = f.toFun e := by
  rfl

@[simp]
theorem liftOrigFlow_toFun_inr (z : RestructuringPlan AR)
    (f : TauCeti.Flow N.origCap N.source N.sink) {x x' : V} (e : AR x x') :
    (N.liftOrigFlow z f).toFun (Sum.inr e) = 0 := by
  rfl

@[simp]
theorem liftOrigFlow_val (z : RestructuringPlan AR)
    (f : TauCeti.Flow N.origCap N.source N.sink) :
    (N.liftOrigFlow z f).val = f.val := by
  rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
  exact excessAt_liftOrigAssignment f.toFun N.sink

private theorem excessAt_restrictOrigAssignment {g : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hg : ∀ ⦃x x'⦄ (e : AR x x'), g (Sum.inr e) = 0) (v : V) :
    TauCeti.excessAt (fun x x' (a : A x x') ↦ g (Sum.inl a)) v = TauCeti.excessAt g v := by
  simp [TauCeti.excessAt_def, Fintype.sum_sum_type, hg]

/-- Restrict a flow in the effective network with `noRestructuring` to a flow on the
post-interdiction original network `N.interdictedCap y`. -/
def restrictInterdictedFlow (y : InterdictionPlan A)
    (f : TauCeti.Flow (N.effectiveCap y noRestructuring) N.source N.sink) :
    TauCeti.Flow (N.interdictedCap y) N.source N.sink where
  toFun _ _ a := f.toFun (Sum.inl a)
  mem_Icc := ⟨fun _ _ a ↦ f.nonneg (Sum.inl a), fun _ _ a ↦ f.le_upper (Sum.inl a)⟩
  conserve v hvs hvt := by
    have hzero : ∀ ⦃x x'⦄ (r : AR x x'), f.toFun (Sum.inr r) = 0 := fun x x' r ↦ by
      have h1 : 0 ≤ f.toFun (Sum.inr r) := f.nonneg (Sum.inr r)
      have h2 : f.toFun (Sum.inr r) ≤ 0 := by
        simpa [effectiveCap_inr] using f.le_upper (Sum.inr r)
      exact le_antisymm h2 h1
    rw [excessAt_restrictOrigAssignment hzero]
    exact f.conserve v hvs hvt
  excessAt_sink_nonneg := by
    have hzero : ∀ ⦃x x'⦄ (r : AR x x'), f.toFun (Sum.inr r) = 0 := fun x x' r ↦ by
      have h1 : 0 ≤ f.toFun (Sum.inr r) := f.nonneg (Sum.inr r)
      have h2 : f.toFun (Sum.inr r) ≤ 0 := by
        simpa [effectiveCap_inr] using f.le_upper (Sum.inr r)
      exact le_antisymm h2 h1
    rw [excessAt_restrictOrigAssignment hzero]
    exact f.excessAt_sink_nonneg

@[simp]
theorem restrictInterdictedFlow_toFun (y : InterdictionPlan A)
    (f : TauCeti.Flow (N.effectiveCap y noRestructuring) N.source N.sink) {x x' : V} (e : A x x') :
    (N.restrictInterdictedFlow y f).toFun e = f.toFun (Sum.inl e) := by
  rfl

@[simp]
theorem restrictInterdictedFlow_val (y : InterdictionPlan A)
    (f : TauCeti.Flow (N.effectiveCap y noRestructuring) N.source N.sink) :
    (N.restrictInterdictedFlow y f).val = f.val := by
  have hzero : ∀ ⦃x x'⦄ (r : AR x x'), f.toFun (Sum.inr r) = 0 := fun x x' r ↦ by
    have h1 : 0 ≤ f.toFun (Sum.inr r) := f.nonneg (Sum.inr r)
    have h2 : f.toFun (Sum.inr r) ≤ 0 := by
      simpa [effectiveCap_inr] using f.le_upper (Sum.inr r)
    exact le_antisymm h2 h1
  rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
  exact excessAt_restrictOrigAssignment hzero N.sink

/-- With no restructuring, `N.maxFlowVal y noRestructuring` equals the value of any maximum flow
on the post-interdiction original network `N.interdictedCap y`. -/
theorem maxFlowVal_noRestructuring_eq (y : InterdictionPlan A)
    {f : TauCeti.Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    N.maxFlowVal y noRestructuring = f.val := by
  obtain ⟨g, -, hgv⟩ := N.exists_isMaximum_flow y noRestructuring
  refine le_antisymm ?_ ?_
  · rw [← hgv, ← N.restrictInterdictedFlow_val y g]
    exact TauCeti.Flow.isMaximum_iff.1 hf (N.restrictInterdictedFlow y g)
  · rw [← N.liftInterdictedFlow_val y noRestructuring f]
    exact N.flow_val_le_maxFlowVal y noRestructuring
      (N.liftInterdictedFlow y noRestructuring f)

/-- With no interdiction and no restructuring, `N.maxFlowVal` equals the value of any maximum
ordinary flow on the original network. -/
theorem maxFlowVal_noInterdiction_noRestructuring_eq
    {f : TauCeti.Flow N.origCap N.source N.sink} (hf : f.IsMaximum) :
    N.maxFlowVal noInterdiction noRestructuring = f.val := by
  obtain ⟨g, -, hgv⟩ := N.exists_isMaximum_flow noInterdiction noRestructuring
  refine le_antisymm ?_ ?_
  · let g₀ : TauCeti.Flow N.origCap N.source N.sink :=
      { toFun := (N.restrictInterdictedFlow noInterdiction g).toFun
        mem_Icc := ⟨(N.restrictInterdictedFlow noInterdiction g).mem_Icc.1,
          fun _ _ a ↦ by simpa using (N.restrictInterdictedFlow noInterdiction g).le_upper a⟩
        conserve := (N.restrictInterdictedFlow noInterdiction g).conserve
        excessAt_sink_nonneg := (N.restrictInterdictedFlow noInterdiction g).excessAt_sink_nonneg }
    have hg₀ : g₀.val = (N.restrictInterdictedFlow noInterdiction g).val := by
      rw [TauCeti.BoundedFlow.val_def, TauCeti.BoundedFlow.val_def]
    rw [← hgv, ← N.restrictInterdictedFlow_val noInterdiction g, ← hg₀]
    exact TauCeti.Flow.isMaximum_iff.1 hf g₀
  · rw [← N.liftOrigFlow_val noRestructuring f]
    exact N.flow_val_le_maxFlowVal noInterdiction noRestructuring
      (N.liftOrigFlow noRestructuring f)

end MaxFlow

end RestructuringNetwork

end Papers.arxiv_2011_07093
