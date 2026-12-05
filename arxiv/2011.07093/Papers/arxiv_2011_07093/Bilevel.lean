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
public import TauCeti.Combinatorics.Network.ReturnArrow
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Bilevel Formulation, Monotonicity, and Feasible Cut Solutions

This module formalizes the return-arrow circulation bilevel integer programming formulation,
defender optimal response subproblem, monotonic restructuring families, and feasible cut solutions
from Kosmas, Sharkey, Mitchell, Maass, and Martin (`arXiv:2011.07093v4`, updated 2022-12-02).

## Main declarations

- `Papers.arxiv_2011_07093.RestructuringNetwork.IsRawModel1Circulation`,
  `IsModel1Circulation`: return-arrow circulation constraints for the inner maximum flow problem,
  with supremum characterizations matching `maxFlowVal`.
- `Papers.arxiv_2011_07093.RestructuringNetwork.optResponseVal`, `bilevelOptVal`,
  `mfnipOptVal`: defender optimal response value, bilevel MFNIP-R optimal value (including
  equivalence with joint `(x, z)` maximization), and standard MFNIP optimal value.
- `Papers.arxiv_2011_07093.IsMonotonicRestructuring`: downward-closed restructuring families.
- `Papers.arxiv_2011_07093.cutPotential`, `cutArcIndicator`, `activeCutArcIndicator`,
  `RestructuringNetwork.IsFeasibleCutSolution`,
  `RestructuringNetwork.IsActiveFeasibleCutSolution`: dual cut-indicator solutions.

## Source correspondence

- Model (1) (`main.tex:123-134`): `IsRawModel1Circulation`, `IsModel1Circulation`,
  `sSup_rawModel1Circulation_eq_maxFlowVal`, `jointModel1_sSup_eq_optResponseVal`,
  `bilevelOptVal`, `mfnipOptVal`.
- Definition 1 (`main.tex:317-319`): `IsMonotonicRestructuring`.
- Definition 2 (`main.tex:341-349`): `cutPotential`, `cutArcIndicator`, `activeCutArcIndicator`,
  `IsFeasibleCutSolution`, `IsActiveFeasibleCutSolution`.
- Optimal response subproblem (24) (`main.tex:522-532`): `optResponseVal`,
  `exists_isMaxOn_optResponse`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset

universe u v w

namespace RestructuringNetwork

/-! ### Return-arrow circulation formulation -/

section Model1Circulation

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
variable (N : RestructuringNetwork V A AR)

/-- A return-arrow circulation assignment `x` satisfying the exact linear constraints of the
bilevel inner problem for plans `(y, z)`: flow conservation at every node, `0 ≤ x_e ≤ u_e(1 - y_e)`
on original arcs, and `0 ≤ x_e ≤ u_e z_e` on restructurable arcs. -/
def IsRawModel1Circulation (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ) : Prop :=
  TauCeti.IsCirculation x ∧
    (∀ ⦃u v⦄ (e : A u v),
      0 ≤ x (TauCeti.ReturnHom.original (Sum.inl e)) ∧
        x (TauCeti.ReturnHom.original (Sum.inl e)) ≤ N.origCap e * (1 - indicator (y e))) ∧
    (∀ ⦃u v⦄ (e : AR u v),
      0 ≤ x (TauCeti.ReturnHom.original (Sum.inr e)) ∧
        x (TauCeti.ReturnHom.original (Sum.inr e)) ≤ N.restCap e * indicator (z e))

theorem isRawModel1Circulation_def (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ) :
    N.IsRawModel1Circulation y z x ↔
      TauCeti.IsCirculation x ∧
        (∀ ⦃u v⦄ (e : A u v),
          0 ≤ x (TauCeti.ReturnHom.original (Sum.inl e)) ∧
            x (TauCeti.ReturnHom.original (Sum.inl e)) ≤ N.origCap e * (1 - indicator (y e))) ∧
        (∀ ⦃u v⦄ (e : AR u v),
          0 ≤ x (TauCeti.ReturnHom.original (Sum.inr e)) ∧
            x (TauCeti.ReturnHom.original (Sum.inr e)) ≤ N.restCap e * indicator (z e)) := by
  rfl

/-- A feasible flow assignment `x` in the return-arrow circulation formulation with nonnegative
return-arc flow `0 ≤ x_{ts}`. -/
def IsModel1Circulation (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ) : Prop :=
  N.IsRawModel1Circulation y z x ∧
    0 ≤ x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink)

theorem isModel1Circulation_def (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ) :
    N.IsModel1Circulation y z x ↔
      N.IsRawModel1Circulation y z x ∧
        0 ≤ x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) := by
  rfl

/-- Characterization of `IsRawModel1Circulation` in terms of `effectiveCap` and `ReturnHom`. -/
theorem isRawModel1Circulation_iff (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ) :
    N.IsRawModel1Circulation y z x ↔
      TauCeti.IsCirculation x ∧
        TauCeti.ReturnHom.restrict x ∈ Set.Icc 0 (N.effectiveCap y z) := by
  rw [isRawModel1Circulation_def]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hA, hAR⟩
    refine ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩
    · cases e with
      | inl a => simpa using (hA a).1
      | inr r => simpa using (hAR r).1
    · cases e with
      | inl a => simpa using (hA a).2
      | inr r => simpa using (hAR r).2
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun u v a ↦ ⟨?_, ?_⟩, fun u v r ↦ ⟨?_, ?_⟩⟩
    · simpa using hlo u v (Sum.inl a)
    · simpa using hhi u v (Sum.inl a)
    · simpa using hlo u v (Sum.inr r)
    · simpa using hhi u v (Sum.inr r)

/-- Characterization of `IsModel1Circulation` in terms of `effectiveCap` and `ReturnHom`. -/
theorem isModel1Circulation_iff (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ) :
    N.IsModel1Circulation y z x ↔
      TauCeti.IsCirculation x ∧
        TauCeti.ReturnHom.restrict x ∈ Set.Icc 0 (N.effectiveCap y z) ∧
        0 ≤ x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) := by
  rw [isModel1Circulation_def, isRawModel1Circulation_iff, and_assoc]

/-- The return-arc value of any raw circulation in `IsRawModel1Circulation` is at most
`N.maxFlowVal y z`. -/
theorem rawReturnFlow_val_le_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ}
    (hx : N.IsRawModel1Circulation y z x) :
    x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) ≤ N.maxFlowVal y z := by
  by_cases hback : 0 ≤ x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink)
  · obtain ⟨hcirc, hIcc⟩ := (N.isRawModel1Circulation_iff y z x).1 hx
    have hext :
        TauCeti.IsCirculation
          (TauCeti.ReturnHom.extend (s := N.source) (t := N.sink)
            (TauCeti.ReturnHom.restrict x)
            (x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink))) := by
      simpa [TauCeti.ReturnHom.extend_restrict] using hcirc
    obtain ⟨hcons, hsink⟩ :=
      (TauCeti.ReturnHom.isCirculation_extend_iff N.source_ne_sink _ _).1 hext
    let f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink :=
      { toFun := TauCeti.ReturnHom.restrict x
        mem_Icc := hIcc
        conserve := hcons
        excessAt_sink_nonneg := hsink.symm ▸ hback }
    have hfval : f.val = x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) := by
      rw [TauCeti.BoundedFlow.val_def]
      exact hsink
    rw [← hfval]
    exact N.flow_val_le_maxFlowVal y z f
  · exact (le_of_lt (lt_of_not_ge hback)).trans (N.maxFlowVal_nonneg y z)

/-- The return-arc value of any feasible return-arrow circulation is at most `N.maxFlowVal y z`. -/
theorem returnFlow_val_le_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ}
    (hx : N.IsModel1Circulation y z x) :
    x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) ≤ N.maxFlowVal y z :=
  N.rawReturnFlow_val_le_maxFlowVal y z hx.1

/-- There exists a feasible return-arrow circulation whose return-arc value attains
`N.maxFlowVal y z`. -/
theorem exists_isModel1Circulation_eq_maxFlowVal (y : InterdictionPlan A)
    (z : RestructuringPlan AR) :
    ∃ x : TauCeti.Assignment (TauCeti.ReturnHom (CombinedHom A AR) N.source N.sink) ℝ,
      N.IsModel1Circulation y z x ∧
        x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) = N.maxFlowVal y z := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y z
  let x := TauCeti.ReturnHom.extend (s := N.source) (t := N.sink) f.toFun f.val
  refine ⟨x, (N.isModel1Circulation_iff y z x).2 ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (TauCeti.ReturnHom.isCirculation_extend_iff N.source_ne_sink f.toFun f.val).2
      ⟨f.conserve, f.val_def.symm⟩
  · simpa [x] using f.mem_Icc
  · simpa [x] using f.val_nonneg
  · simpa [x] using hfv

/-- The supremum of `x_{ts}` over all circulations satisfying `IsRawModel1Circulation` equals
`N.maxFlowVal y z`. -/
theorem sSup_rawModel1Circulation_eq_maxFlowVal (y : InterdictionPlan A)
    (z : RestructuringPlan AR) :
    sSup {v : ℝ | ∃ x, N.IsRawModel1Circulation y z x ∧
      x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) = v} =
      N.maxFlowVal y z := by
  obtain ⟨x₀, hx₀, hx₀v⟩ := N.exists_isModel1Circulation_eq_maxFlowVal y z
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨N.maxFlowVal y z, x₀, hx₀.1, hx₀v⟩ fun v ⟨x, hx, hv⟩ ↦
      hv ▸ N.rawReturnFlow_val_le_maxFlowVal y z hx
  · exact le_csSup ⟨N.maxFlowVal y z, fun v ⟨x, hx, hv⟩ ↦
      hv ▸ N.rawReturnFlow_val_le_maxFlowVal y z hx⟩ ⟨x₀, hx₀.1, hx₀v⟩

/-- The supremum of the return-arc value over all feasible return-arrow circulations equals
`N.maxFlowVal y z`. -/
theorem sSup_model1Circulation_eq_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    sSup {v : ℝ | ∃ x, N.IsModel1Circulation y z x ∧
      x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) = v} =
      N.maxFlowVal y z := by
  obtain ⟨x₀, hx₀, hx₀v⟩ := N.exists_isModel1Circulation_eq_maxFlowVal y z
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨N.maxFlowVal y z, x₀, hx₀, hx₀v⟩ fun v ⟨x, hx, hv⟩ ↦
      hv ▸ N.returnFlow_val_le_maxFlowVal y z hx
  · exact le_csSup ⟨N.maxFlowVal y z, fun v ⟨x, hx, hv⟩ ↦
      hv ▸ N.returnFlow_val_le_maxFlowVal y z hx⟩ ⟨x₀, hx₀, hx₀v⟩

end Model1Circulation

/-! ### Optimal defender response and bilevel optimal value -/

section Bilevel

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
variable (N : RestructuringNetwork V A AR)

/-- The optimal defender response value for a fixed interdiction plan `y` over feasible
restructuring plans `Z y`. -/
noncomputable def optResponseVal (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (y : InterdictionPlan A) : ℝ :=
  sSup (N.maxFlowVal y '' Z y)

theorem optResponseVal_def (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (y : InterdictionPlan A) :
    N.optResponseVal Z y = sSup (N.maxFlowVal y '' Z y) := by
  rfl

/-- When `Z y` is nonempty, the optimal response supremum is attained by some `z ∈ Z y`. -/
theorem exists_isMaxOn_optResponse {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} (hZ : (Z y).Nonempty) :
    ∃ z ∈ Z y, IsMaxOn (N.maxFlowVal y) (Z y) z ∧ N.maxFlowVal y z = N.optResponseVal Z y := by
  obtain ⟨z, hz, hmax⟩ := Set.exists_max_image (Z y) (N.maxFlowVal y) (Set.toFinite (Z y)) hZ
  have hismax : IsMaxOn (N.maxFlowVal y) (Z y) z := fun z' hz' ↦ hmax z' hz'
  refine ⟨z, hz, hismax, ?_⟩
  rw [optResponseVal_def]
  exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt
    (hZ.image (N.maxFlowVal y))
    (by rintro _ ⟨z', hz', rfl⟩; exact hmax z' hz')
    (fun w hw ↦ ⟨N.maxFlowVal y z, ⟨z, hz, rfl⟩, hw⟩)).symm

/-- Every feasible restructuring plan `z ∈ Z y` yields flow at most `N.optResponseVal Z y`. -/
theorem maxFlowVal_le_optResponseVal {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} {z : RestructuringPlan AR} (hz : z ∈ Z y) :
    N.maxFlowVal y z ≤ N.optResponseVal Z y := by
  rw [optResponseVal_def]
  exact le_csSup ((Set.toFinite (Z y)).image (N.maxFlowVal y)).bddAbove ⟨z, hz, rfl⟩

/-- If every feasible restructuring plan in `Z y` gives flow at most `c` and `Z y` is nonempty,
then `N.optResponseVal Z y ≤ c`. -/
theorem optResponseVal_le {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} {c : ℝ} (hZ : (Z y).Nonempty)
    (hc : ∀ z ∈ Z y, N.maxFlowVal y z ≤ c) :
    N.optResponseVal Z y ≤ c := by
  rw [optResponseVal_def]
  exact csSup_le (hZ.image (N.maxFlowVal y)) (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz)

/-- For a nonempty restructuring set `Z y`, the optimal response value is nonnegative. -/
theorem optResponseVal_nonneg {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} (hZ : (Z y).Nonempty) :
    0 ≤ N.optResponseVal Z y := by
  obtain ⟨z, hz⟩ := hZ
  exact (N.maxFlowVal_nonneg y z).trans (N.maxFlowVal_le_optResponseVal hz)

/-- Any maximizer `z ∈ Z y` of `N.maxFlowVal y` attains `N.optResponseVal Z y`. -/
theorem optResponseVal_eq_of_isMaxOn {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} {z : RestructuringPlan AR} (hz : z ∈ Z y)
    (hmax : IsMaxOn (N.maxFlowVal y) (Z y) z) :
    N.optResponseVal Z y = N.maxFlowVal y z :=
  le_antisymm (N.optResponseVal_le ⟨z, hz⟩ fun _ hz' ↦ hmax hz')
    (N.maxFlowVal_le_optResponseVal hz)

/-- Joint maximization of `x_{ts}` over `(x, z)` with `z ∈ Z y` and `IsRawModel1Circulation y z x`
equals the sequential optimal response value `N.optResponseVal Z y`. -/
theorem jointModel1_sSup_eq_optResponseVal {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} (hZ : (Z y).Nonempty) :
    sSup {v : ℝ | ∃ z ∈ Z y, ∃ x, N.IsRawModel1Circulation y z x ∧
      x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) = v} =
      N.optResponseVal Z y := by
  obtain ⟨z₀, hz₀, -, hz₀eq⟩ := N.exists_isMaxOn_optResponse hZ
  obtain ⟨x₀, hx₀, hx₀v⟩ := N.exists_isModel1Circulation_eq_maxFlowVal y z₀
  have hmem₀ : N.optResponseVal Z y ∈
      {v : ℝ | ∃ z ∈ Z y, ∃ x, N.IsRawModel1Circulation y z x ∧
        x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) = v} :=
    ⟨z₀, hz₀, x₀, hx₀.1, hx₀v.trans hz₀eq⟩
  have hub : ∀ v ∈ {v : ℝ | ∃ z ∈ Z y, ∃ x, N.IsRawModel1Circulation y z x ∧
      x (TauCeti.ReturnHom.back (CombinedHom A AR) N.source N.sink) = v},
      v ≤ N.optResponseVal Z y := by
    rintro v ⟨z, hz, x, hx, rfl⟩
    exact (N.rawReturnFlow_val_le_maxFlowVal y z hx).trans (N.maxFlowVal_le_optResponseVal hz)
  exact le_antisymm (csSup_le ⟨_, hmem₀⟩ hub) (le_csSup ⟨_, hub⟩ hmem₀)

/-- The optimal bilevel objective value over feasible interdiction plans `Y` and restructuring
responses `Z`. -/
noncomputable def bilevelOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) : ℝ :=
  sInf (N.optResponseVal Z '' Y)

theorem bilevelOptVal_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.bilevelOptVal Y Z = sInf (N.optResponseVal Z '' Y) := by
  rfl

/-- When `Y` is nonempty, the bilevel infimum is attained by some `y ∈ Y`. -/
theorem exists_isMinOn_bilevelOpt {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty) :
    ∃ y ∈ Y, IsMinOn (N.optResponseVal Z) Y y ∧ N.optResponseVal Z y = N.bilevelOptVal Y Z := by
  obtain ⟨y, hy, hmin⟩ := Set.exists_min_image Y (N.optResponseVal Z) (Set.toFinite Y) hY
  have hismin : IsMinOn (N.optResponseVal Z) Y y := fun y' hy' ↦ hmin y' hy'
  refine ⟨y, hy, hismin, ?_⟩
  rw [bilevelOptVal_def]
  exact (csInf_eq_of_forall_ge_of_forall_gt_exists_lt
    (hY.image (N.optResponseVal Z))
    (by rintro _ ⟨y', hy', rfl⟩; exact hmin y' hy')
    (fun w hw ↦ ⟨N.optResponseVal Z y, ⟨y, hy, rfl⟩, hw⟩)).symm

/-- For every feasible interdiction plan `y ∈ Y`, the bilevel optimum is at most
`N.optResponseVal Z y`. -/
theorem bilevelOptVal_le {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} {y : InterdictionPlan A} (hy : y ∈ Y) :
    N.bilevelOptVal Y Z ≤ N.optResponseVal Z y := by
  rw [bilevelOptVal_def]
  exact csInf_le ((Set.toFinite Y).image (N.optResponseVal Z)).bddBelow ⟨y, hy, rfl⟩

/-- If `c` is a lower bound on `N.optResponseVal Z y` for all `y ∈ Y` and `Y` is nonempty, then
`c ≤ N.bilevelOptVal Y Z`. -/
theorem le_bilevelOptVal {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} {c : ℝ} (hY : Y.Nonempty)
    (hc : ∀ y ∈ Y, c ≤ N.optResponseVal Z y) :
    c ≤ N.bilevelOptVal Y Z := by
  rw [bilevelOptVal_def]
  exact le_csInf (hY.image (N.optResponseVal Z)) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)

/-- If `Y` is nonempty and every `y ∈ Y` has a nonempty restructuring set `Z y`, then the bilevel
optimal value is nonnegative. -/
theorem bilevelOptVal_nonneg {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    0 ≤ N.bilevelOptVal Y Z :=
  N.le_bilevelOptVal hY fun y hy ↦ N.optResponseVal_nonneg (hZ y hy)

/-- Any minimizer `y ∈ Y` of `N.optResponseVal Z` attains `N.bilevelOptVal Y Z`. -/
theorem bilevelOptVal_eq_of_isMinOn {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} {y : InterdictionPlan A} (hy : y ∈ Y)
    (hmin : IsMinOn (N.optResponseVal Z) Y y) :
    N.bilevelOptVal Y Z = N.optResponseVal Z y :=
  le_antisymm (N.bilevelOptVal_le hy) (N.le_bilevelOptVal ⟨y, hy⟩ fun _ hy' ↦ hmin hy')

/-- The standard maximum flow network interdiction problem (MFNIP) optimal value, obtained by
restricting restructuring decisions to `noRestructuring`. -/
noncomputable def mfnipOptVal (Y : Set (InterdictionPlan A)) : ℝ :=
  N.bilevelOptVal Y (fun _ ↦ {noRestructuring})

theorem mfnipOptVal_def (Y : Set (InterdictionPlan A)) :
    N.mfnipOptVal Y = N.bilevelOptVal Y (fun _ ↦ {noRestructuring}) := by
  rfl

/-- The standard MFNIP optimal value is the infimum of `N.maxFlowVal y noRestructuring` over
`y ∈ Y`. -/
theorem mfnipOptVal_eq_sInf (Y : Set (InterdictionPlan A)) :
    N.mfnipOptVal Y = sInf ((fun y ↦ N.maxFlowVal y noRestructuring) '' Y) := by
  rw [mfnipOptVal_def, bilevelOptVal_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩
  · simp [optResponseVal_def]
  · simp [optResponseVal_def]

/-- Whenever `noRestructuring` is feasible for every `y ∈ Y`, the standard MFNIP optimal value is
a lower bound on the bilevel MFNIP-R optimal value, which is in turn bounded above by the optimal
restructuring response to any feasible interdiction plan `y₀ ∈ Y` (such as an MFNIP optimizer). -/
theorem mfnipOptVal_le_bilevelOptVal_of_zero_mem {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty)
    (h0 : ∀ y ∈ Y, noRestructuring ∈ Z y) :
    N.mfnipOptVal Y ≤ N.bilevelOptVal Y Z := by
  apply N.le_bilevelOptVal hY
  intro y hy
  have h1 : N.mfnipOptVal Y ≤ N.maxFlowVal y noRestructuring := by
    have hle := N.bilevelOptVal_le (Z := fun _ ↦ {noRestructuring}) hy
    simpa [mfnipOptVal_def, optResponseVal_def] using hle
  exact h1.trans (N.maxFlowVal_le_optResponseVal (h0 y hy))

end Bilevel

end RestructuringNetwork

/-! ### Monotonicity of restructuring sets -/

section Monotonicity

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

/-- A family of feasible restructuring sets `Z` is *monotonic* over `Y` if for every `y ∈ Y` and
every `z ∈ Z y`, any partial restructuring plan `z' ≤ z` also belongs to `Z y`. -/
def IsMonotonicRestructuring (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) : Prop :=
  ∀ y ∈ Y, ∀ z ∈ Z y, ∀ z', z' ≤ z → z' ∈ Z y

theorem isMonotonicRestructuring_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    IsMonotonicRestructuring Y Z ↔
      ∀ y ∈ Y, ∀ z ∈ Z y, ∀ z', z' ≤ z → z' ∈ Z y := by
  rfl

@[simp]
theorem isMonotonicRestructuring_iff (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    IsMonotonicRestructuring Y Z ↔
      ∀ y ∈ Y, ∀ z ∈ Z y, ∀ z' : RestructuringPlan AR,
        (∀ ⦃u v⦄ (e : AR u v), z' e ≤ z e) → z' ∈ Z y := by
  rfl

/-- Under monotonic restructuring, whenever `Z y` is nonempty for `y ∈ Y`, the trivial plan
`noRestructuring` belongs to `Z y`. -/
theorem IsMonotonicRestructuring.noRestructuring_mem {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    (hM : IsMonotonicRestructuring Y Z) {y : InterdictionPlan A} (hy : y ∈ Y)
    (hZ : (Z y).Nonempty) :
    noRestructuring ∈ Z y := by
  obtain ⟨z, hz⟩ := hZ
  exact hM y hy z hz noRestructuring (noRestructuring_le z)

/-- Monotonicity expressed via real `{0, 1}` indicators (`0 ≤ indicator (z' e) ≤ indicator (z e)`).
-/
theorem isMonotonicRestructuring_iff_indicator (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    IsMonotonicRestructuring Y Z ↔
      ∀ y ∈ Y, ∀ z ∈ Z y, ∀ z' : RestructuringPlan AR,
        (∀ ⦃u v⦄ (e : AR u v), 0 ≤ indicator (z' e) ∧ indicator (z' e) ≤ indicator (z e)) →
          z' ∈ Z y := by
  rw [isMonotonicRestructuring_iff]
  constructor
  · intro h y hy z hz z' hle
    exact h y hy z hz z' fun u v e ↦ indicator_le_iff.1 (hle e).2
  · intro h y hy z hz z' hle
    exact h y hy z hz z' fun u v e ↦ ⟨indicator_nonneg _, indicator_mono (hle e)⟩

end Monotonicity

/-! ### Feasible cut solutions -/

section FeasibleCut

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

/-- The vertex potential `π_v ∈ {0, 1}` associated with a source-side vertex set `S`: `1` on `S`
and `0` outside `S`. -/
def cutPotential [DecidableEq V] (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

/-- The arc cut indicator `θ_{uv} ∈ {0, 1}` associated with a source-side vertex set `S`: `1` if
`u ∈ S` and `v ∉ S`, and `0` otherwise. -/
def cutArcIndicator [DecidableEq V] (S : Finset V) : TauCeti.Assignment (CombinedHom A AR) ℝ :=
  fun u v _ ↦ if u ∈ S ∧ v ∉ S then 1 else 0

/-- The active arc cut indicator `θ_{uv} ∈ {0, 1}` associated with plans `(y, z)` and a source-side
vertex set `S`: `1` iff the arc crosses from `S` to `Sᶜ` and is active (`y e = false` for original
arcs, `z e = true` for restructurable arcs). -/
def activeCutArcIndicator [DecidableEq V] (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (S : Finset V) : TauCeti.Assignment (CombinedHom A AR) ℝ :=
  fun u v e ↦
    if u ∈ S ∧ v ∉ S then
      Sum.elim (fun a ↦ 1 - indicator (y a)) (fun r ↦ indicator (z r)) e
    else 0

theorem cutPotential_def [DecidableEq V] (S : Finset V) (v : V) :
    cutPotential S v = if v ∈ S then 1 else 0 := by
  rfl

@[simp] theorem cutPotential_of_mem [DecidableEq V] {S : Finset V} {v : V} (hv : v ∈ S) :
    cutPotential S v = 1 := by simp [cutPotential_def, hv]

@[simp] theorem cutPotential_of_notMem [DecidableEq V] {S : Finset V} {v : V} (hv : v ∉ S) :
    cutPotential S v = 0 := by simp [cutPotential_def, hv]

theorem cutPotential_nonneg [DecidableEq V] (S : Finset V) (v : V) : 0 ≤ cutPotential S v := by
  by_cases hv : v ∈ S <;> simp [hv]

theorem cutPotential_le_one [DecidableEq V] (S : Finset V) (v : V) : cutPotential S v ≤ 1 := by
  by_cases hv : v ∈ S <;> simp [hv]

theorem cutArcIndicator_def [DecidableEq V] (S : Finset V) {u v : V} (e : CombinedHom A AR u v) :
    cutArcIndicator S e = if u ∈ S ∧ v ∉ S then 1 else 0 := by
  rfl

@[simp] theorem cutArcIndicator_of_mem_notMem [DecidableEq V] {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∉ S) (e : CombinedHom A AR u v) :
    cutArcIndicator S e = 1 := by simp [cutArcIndicator_def, hu, hv]

@[simp] theorem cutArcIndicator_of_not [DecidableEq V] {S : Finset V} {u v : V}
    (h : ¬(u ∈ S ∧ v ∉ S)) (e : CombinedHom A AR u v) :
    cutArcIndicator S e = 0 := by simp [cutArcIndicator_def, h]

theorem cutArcIndicator_nonneg [DecidableEq V] (S : Finset V) {u v : V}
    (e : CombinedHom A AR u v) :
    0 ≤ cutArcIndicator S e := by
  by_cases h : u ∈ S ∧ v ∉ S
  · simp [h.1, h.2]
  · simp [h]

theorem cutArcIndicator_le_one [DecidableEq V] (S : Finset V) {u v : V}
    (e : CombinedHom A AR u v) :
    cutArcIndicator S e ≤ 1 := by
  by_cases h : u ∈ S ∧ v ∉ S
  · simp [h.1, h.2]
  · simp [h]

theorem activeCutArcIndicator_def [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) {u v : V} (e : CombinedHom A AR u v) :
    activeCutArcIndicator y z S e =
      if u ∈ S ∧ v ∉ S then
        Sum.elim (fun a ↦ 1 - indicator (y a)) (fun r ↦ indicator (z r)) e
      else 0 := by
  rfl

@[simp]
theorem activeCutArcIndicator_inl [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) {u v : V} (e : A u v) :
    activeCutArcIndicator y z S (Sum.inl e) =
      if u ∈ S ∧ v ∉ S then 1 - indicator (y e) else 0 := by
  rfl

@[simp]
theorem activeCutArcIndicator_inr [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) {u v : V} (e : AR u v) :
    activeCutArcIndicator y z S (Sum.inr e) =
      if u ∈ S ∧ v ∉ S then indicator (z e) else 0 := by
  rfl

theorem activeCutArcIndicator_nonneg [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) {u v : V} (e : CombinedHom A AR u v) :
    0 ≤ activeCutArcIndicator y z S e := by
  cases e with
  | inl a =>
    rw [activeCutArcIndicator_inl]
    split_ifs
    · exact one_sub_indicator_nonneg (y a)
    · exact le_rfl
  | inr r =>
    rw [activeCutArcIndicator_inr]
    split_ifs
    · exact indicator_nonneg (z r)
    · exact le_rfl

theorem activeCutArcIndicator_le_cutArcIndicator [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) {u v : V} (e : CombinedHom A AR u v) :
    activeCutArcIndicator y z S e ≤ cutArcIndicator S e := by
  cases e with
  | inl a =>
    rw [activeCutArcIndicator_inl, cutArcIndicator_def]
    split_ifs
    · exact sub_le_self 1 (indicator_nonneg (y a))
    · exact le_rfl
  | inr r =>
    rw [activeCutArcIndicator_inr, cutArcIndicator_def]
    split_ifs
    · exact indicator_le_one (z r)
    · exact le_rfl

namespace RestructuringNetwork

variable (N : RestructuringNetwork V A AR)

/-- A pair `(π, θ)` is a *feasible cut solution* if there is a vertex set `S` separating
`N.source` from `N.sink` such that `π = cutPotential S` and `θ = cutArcIndicator S`. -/
def IsFeasibleCutSolution [DecidableEq V] (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : Prop :=
  ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧ π = cutPotential S ∧ θ = cutArcIndicator S

theorem isFeasibleCutSolution_def [DecidableEq V] (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsFeasibleCutSolution π θ ↔
      ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧ π = cutPotential S ∧ θ = cutArcIndicator S := by
  rfl

theorem isFeasibleCutSolution_iff [DecidableEq V] (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsFeasibleCutSolution π θ ↔
      ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧
        (∀ v, π v = if v ∈ S then 1 else 0) ∧
        (∀ ⦃u v⦄ (e : CombinedHom A AR u v), θ e = if u ∈ S ∧ v ∉ S then 1 else 0) := by
  rw [isFeasibleCutSolution_def]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ⟨fun h v ↦ by rw [h, cutPotential_def], fun h ↦ funext h⟩ ?_
  exact ⟨fun h _ _ e ↦ by rw [h, cutArcIndicator_def], fun h ↦ funext fun _ ↦ funext fun _ ↦
    funext fun e ↦ h e⟩

/-- A pair `(π, θ)` is an *active feasible cut solution* for `(y, z)` if there is a vertex set `S`
separating `N.source` from `N.sink` such that `π = cutPotential S` and
`θ = activeCutArcIndicator y z S`. -/
def IsActiveFeasibleCutSolution [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : Prop :=
  ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧
    π = cutPotential S ∧ θ = activeCutArcIndicator y z S

theorem isActiveFeasibleCutSolution_def [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsActiveFeasibleCutSolution y z π θ ↔
      ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧
        π = cutPotential S ∧ θ = activeCutArcIndicator y z S := by
  rfl

theorem isActiveFeasibleCutSolution_iff [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsActiveFeasibleCutSolution y z π θ ↔
      ∃ S : Finset V, N.source ∈ S ∧ N.sink ∉ S ∧
        (∀ v, π v = if v ∈ S then 1 else 0) ∧
        (∀ ⦃u v⦄ (e : A u v),
          θ (Sum.inl e) = if u ∈ S ∧ v ∉ S then 1 - indicator (y e) else 0) ∧
        (∀ ⦃u v⦄ (e : AR u v),
          θ (Sum.inr e) = if u ∈ S ∧ v ∉ S then indicator (z e) else 0) := by
  rw [isActiveFeasibleCutSolution_def]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ?_ ?_
  · exact ⟨fun h v ↦ by rw [h, cutPotential_def], fun h ↦ funext fun v ↦ h v⟩
  · constructor
    · intro h
      refine ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩
      · rw [h, activeCutArcIndicator_inl]
      · rw [h, activeCutArcIndicator_inr]
    · rintro ⟨hA, hAR⟩
      funext u v e
      cases e with
      | inl a => exact hA a
      | inr r => exact hAR r

end RestructuringNetwork

end FeasibleCut

end Papers.arxiv_2011_07093
