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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dual-Based Trilevel and Full-Enumeration Formulations

This module formalizes the dual-based trilevel reformulations, Theorem 2 (equivalence of the
nonlinearized and linearized duals), and the full-enumeration formulation from Section 4 of
Kosmas, Sharkey, Mitchell, Maass, and Martin (`arXiv:2011.07093v4`, `main.tex:323-411`). Dualizing
the inner maximum flow linear program yields a trilevel min-max-min formulation, and exploiting
binary interdiction and restructuring plans eliminates bilinear capacity-cut products without
McCormick auxiliaries while preserving optimal values.

## Main declarations

- `Papers.arxiv_2011_07093.RestructuringNetwork.IsTlforigDualFeasible`,
  `IsShiftInvariantDualFeasible`, `tlforigDualObj`, `tlforigInnerVal`, `shiftInvariantInnerVal`,
  `tlforigOptVal`: initial trilevel dual formulation (13) and shift-invariant LP dual, with
  weak/strong duality and feasible-cut attainment matching `maxFlowVal` and `bilevelOptVal`.
- `Papers.arxiv_2011_07093.RestructuringNetwork.IsTlfDualFeasible`, `tlfDualObj`, `tlfInnerVal`,
  `tlfOptVal`: linearized trilevel dual formulation (14), cut conversions (`convertCutToActive`,
  `convertActiveToCut`), and Theorem 2 (`tlforigOptVal_eq_tlfOptVal`).
- `Papers.arxiv_2011_07093.RestructuringNetwork.IsTlfFEFeasible`, `tlfFEOptVal`,
  `tlfFEOptVal_eq_tlfOptVal`, `tlfFEOptVal_eq_bilevelOptVal`, `exists_opt_tlfFE`:
  full-enumeration formulation (15), attainment, and equivalence.

## Source correspondence

- Formulation (13) and shift invariance (`main.tex:326-352`): `IsTlforigDualFeasible`,
  `isTlforigDualFeasible_iff`, `IsShiftInvariantDualFeasible`, `tlforigDualObj`, `tlforigInnerVal`,
  `shiftInvariantInnerVal`, `tlforigOptVal`, `tlforigInnerVal_eq_maxFlowVal`,
  `shiftInvariantInnerVal_eq_maxFlowVal`, `tlforigOptVal_eq_bilevelOptVal`.
- Formulation (14) and Theorem 2 (`main.tex:356-390`): `IsTlfDualFeasible`,
  `isTlfDualFeasible_iff`, `tlfDualObj`, `tlfInnerVal`, `tlfOptVal`, `convertCutToActive`,
  `convertActiveToCut`, `IsFeasibleCutSolution.convert_to_tlf`,
  `IsActiveFeasibleCutSolution.convert_to_tlforig`, `tlfInnerVal_eq_maxFlowVal`,
  `tlforigInnerVal_eq_tlfInnerVal`, `tlforigOptVal_eq_tlfOptVal`, `tlfOptVal_eq_bilevelOptVal`.
- Formulation (15) (`main.tex:397-411`): `IsTlfFEFeasible`, `tlfFEOptVal`,
  `sInf_tlfEnumeration_eq_optResponseVal`, `exists_opt_tlfFE`, `tlfFEOptVal_eq_tlfOptVal`,
  `tlfFEOptVal_eq_bilevelOptVal`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset

universe u v w

private theorem csInf_eq_of_mem_of_le {S : Set ℝ} {c : ℝ} (hmem : c ∈ S)
    (hlb : ∀ v ∈ S, c ≤ v) : sInf S = c :=
  le_antisymm (csInf_le ⟨c, hlb⟩ hmem) (le_csInf ⟨c, hmem⟩ hlb)

/-! ### Cut-solution conversion maps -/

section CutConversions

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

private theorem cutPotential_sub_nonneg_of_not [DecidableEq V] {S : Finset V} {i j : V}
    (h : ¬(i ∈ S ∧ j ∉ S)) : 0 ≤ cutPotential S j - cutPotential S i := by
  by_cases hi : i ∈ S
  · have hj : j ∈ S := by by_contra hj; exact h ⟨hi, hj⟩
    simp [hi, hj]
  · simp [hi, cutPotential_nonneg]

/-- Forward cut-variable conversion scaling original-arc dual variables by `1 - indicator (y e)`
and restructurable-arc dual variables by `indicator (z e)`. -/
def convertCutToActive (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : TauCeti.Assignment (CombinedHom A AR) ℝ :=
  fun _ _ e ↦ Sum.elim
    (fun a ↦ (1 - indicator (y a)) * θ (Sum.inl a)) (fun r ↦ indicator (z r) * θ (Sum.inr r)) e

theorem convertCutToActive_def (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : convertCutToActive y z θ = fun _ _ e ↦
      Sum.elim (fun a ↦ (1 - indicator (y a)) * θ (Sum.inl a))
        (fun r ↦ indicator (z r) * θ (Sum.inr r)) e := by rfl

@[simp] theorem convertCutToActive_inl (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) {i j : V} (e : A i j) :
    convertCutToActive y z θ (Sum.inl e) = (1 - indicator (y e)) * θ (Sum.inl e) := by rfl

@[simp] theorem convertCutToActive_inr (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) {i j : V} (e : AR i j) :
    convertCutToActive y z θ (Sum.inr e) = indicator (z e) * θ (Sum.inr e) := by rfl

/-- Applying `convertCutToActive y z` to `cutArcIndicator S` produces `activeCutArcIndicator y z S`.
-/
theorem convertCutToActive_cutArcIndicator [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) :
    convertCutToActive y z (cutArcIndicator S) = activeCutArcIndicator y z S := by
  funext i j e
  cases e with
  | inl a =>
    rw [convertCutToActive_inl, cutArcIndicator_def, activeCutArcIndicator_inl]; split_ifs <;> ring
  | inr r =>
    rw [convertCutToActive_inr, cutArcIndicator_def, activeCutArcIndicator_inr]; split_ifs <;> ring

/-- Reverse cut-variable conversion restoring `θ e = 1` on inactive arcs crossing from higher to
lower vertex potential via `max (θ e) (π i - π j)`. -/
def convertActiveToCut (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    TauCeti.Assignment (CombinedHom A AR) ℝ := fun i j e ↦ max (θ e) (π i - π j)

theorem convertActiveToCut_def (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    convertActiveToCut π θ = fun i j e ↦ max (θ e) (π i - π j) := by rfl

@[simp] theorem convertActiveToCut_apply (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ)
    {i j : V} (e : CombinedHom A AR i j) :
    convertActiveToCut π θ e = max (θ e) (π i - π j) := by rfl

/-- Applying `convertActiveToCut` to `(cutPotential S, activeCutArcIndicator y z S)` recovers
`cutArcIndicator S`. -/
theorem convertActiveToCut_activeCutArcIndicator [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) :
    convertActiveToCut (cutPotential S) (activeCutArcIndicator y z S) = cutArcIndicator S := by
  funext i j e; rw [convertActiveToCut_apply]
  by_cases h : i ∈ S ∧ j ∉ S
  · have hle : activeCutArcIndicator y z S e ≤ 1 :=
      (activeCutArcIndicator_le_cutArcIndicator y z S e).trans_eq
        (cutArcIndicator_of_mem_notMem h.1 h.2 e)
    rw [cutPotential_of_mem h.1, cutPotential_of_notMem h.2, sub_zero,
      cutArcIndicator_of_mem_notMem h.1 h.2, max_eq_right hle]
  · have hpot : cutPotential S i - cutPotential S j ≤ 0 := by
      linarith [cutPotential_sub_nonneg_of_not h]
    have hact : activeCutArcIndicator y z S e = 0 := by
      cases e <;> simp [activeCutArcIndicator_inl, activeCutArcIndicator_inr, h]
    rw [hact, cutArcIndicator_of_not h, max_eq_left hpot]

end CutConversions

namespace RestructuringNetwork

/-! ### Trilevel dual formulation `\eqref{tlforig}` and shift-invariant LP dual -/

section TlforigDual

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

private theorem sum_mul_sub_potential {Q : V → V → Type*} [Fintype V] [∀ x y, Fintype (Q x y)]
    (g : TauCeti.Assignment Q ℝ) (π : V → ℝ) :
    (∑ i, ∑ j, ∑ e : Q i j, g e * (π i - π j)) = ∑ v, (-TauCeti.excessAt g v) * π v := by
  have hsub : (∑ i, ∑ j, ∑ e : Q i j, g e * (π i - π j)) =
      (∑ i, ∑ j, ∑ e : Q i j, g e * π i) - ∑ i, ∑ j, ∑ e : Q i j, g e * π j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have hout : (∑ i, ∑ j, ∑ e : Q i j, g e * π i) = ∑ v, (∑ w, ∑ e : Q v w, g e) * π v :=
    Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.sum_mul]
  have hin : (∑ i, ∑ j, ∑ e : Q i j, g e * π j) = ∑ v, (∑ w, ∑ e : Q w v, g e) * π v := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Finset.sum_mul]
  rw [hsub, hout, hin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [TauCeti.excessAt_def]; ring

variable (N : RestructuringNetwork V A AR)

private theorem flow_val_mul_sub_eq_sum [Fintype V] [∀ x x', Fintype (A x x')]
    [∀ x x', Fintype (AR x x')] (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink) (π : V → ℝ) :
    f.val * (π N.source - π N.sink) =
      ∑ i, ∑ j, ∑ e : CombinedHom A AR i j, f.toFun e * (π i - π j) := by
  rw [sum_mul_sub_potential, Fintype.sum_eq_add N.source N.sink N.source_ne_sink fun v hv ↦ by
    rw [f.conserve v hv.1 hv.2, neg_zero, zero_mul], f.excessAt_source, ← f.val_def]
  ring

/-- Feasibility of `(π, θ)` in the initial dual-based trilevel inner minimization problem, with
terminal gauge `π N.source = 1, π N.sink = 0` and all three arc-potential constraint groups. -/
def IsTlforigDualFeasible (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : Prop :=
  π N.source = 1 ∧ π N.sink = 0 ∧ (∀ ⦃j⦄ (e : CombinedHom A AR N.source j), 1 ≤ π j + θ e) ∧
    (∀ ⦃i j⦄ (e : CombinedHom A AR i j), 0 ≤ π j - π i + θ e) ∧
    (∀ ⦃i⦄ (e : CombinedHom A AR i N.sink), 0 ≤ -π i + θ e) ∧ 0 ≤ θ

theorem isTlforigDualFeasible_def (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsTlforigDualFeasible π θ ↔ π N.source = 1 ∧ π N.sink = 0 ∧
      (∀ ⦃j⦄ (e : CombinedHom A AR N.source j), 1 ≤ π j + θ e) ∧
      (∀ ⦃i j⦄ (e : CombinedHom A AR i j), 0 ≤ π j - π i + θ e) ∧
      (∀ ⦃i⦄ (e : CombinedHom A AR i N.sink), 0 ≤ -π i + θ e) ∧ 0 ≤ θ := by rfl

/-- Under `π N.source = 1` and `π N.sink = 0`, the terminal arc constraints are redundant with the
uniform arc inequality `0 ≤ π j - π i + θ e`. -/
@[simp] theorem isTlforigDualFeasible_iff (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : N.IsTlforigDualFeasible π θ ↔
      π N.source = 1 ∧ π N.sink = 0 ∧
        (∀ ⦃i j⦄ (e : CombinedHom A AR i j), 0 ≤ π j - π i + θ e) ∧ 0 ≤ θ := by
  rw [isTlforigDualFeasible_def]
  exact ⟨fun ⟨hs, ht, _, harc, _, hθ⟩ ↦ ⟨hs, ht, harc, hθ⟩, fun ⟨hs, ht, harc, hθ⟩ ↦
    ⟨hs, ht, fun _ e ↦ by linarith [harc e, hs], harc, fun _ e ↦ by linarith [harc e, ht], hθ⟩⟩

/-- Shift-invariant linear programming dual feasibility for maximum flow, requiring
`1 ≤ π N.source - π N.sink`, `0 ≤ π j - π i + θ e` on every combined arc, and `0 ≤ θ`. -/
def IsShiftInvariantDualFeasible (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : Prop :=
  1 ≤ π N.source - π N.sink ∧ (∀ ⦃i j⦄ (e : CombinedHom A AR i j), 0 ≤ π j - π i + θ e) ∧ 0 ≤ θ

theorem isShiftInvariantDualFeasible_def (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : N.IsShiftInvariantDualFeasible π θ ↔
      1 ≤ π N.source - π N.sink ∧
        (∀ ⦃i j⦄ (e : CombinedHom A AR i j), 0 ≤ π j - π i + θ e) ∧ 0 ≤ θ := by rfl

variable {N} in
/-- Every terminal-gauged dual solution satisfies `IsShiftInvariantDualFeasible`. -/
theorem IsTlforigDualFeasible.isShiftInvariantDualFeasible {π : V → ℝ}
    {θ : TauCeti.Assignment (CombinedHom A AR) ℝ} (h : N.IsTlforigDualFeasible π θ) :
    N.IsShiftInvariantDualFeasible π θ := by
  obtain ⟨hs, ht, harc, hθ⟩ := (N.isTlforigDualFeasible_iff π θ).1 h; exact ⟨by linarith, harc, hθ⟩

variable {N} in
/-- Every feasible cut solution `(π, θ)` satisfies `IsTlforigDualFeasible`. -/
theorem IsFeasibleCutSolution.isTlforigDualFeasible [DecidableEq V] {π : V → ℝ}
    {θ : TauCeti.Assignment (CombinedHom A AR) ℝ} (hcut : N.IsFeasibleCutSolution π θ) :
    N.IsTlforigDualFeasible π θ := by
  obtain ⟨S, hs, ht, rfl, rfl⟩ := (N.isFeasibleCutSolution_def π θ).1 hcut
  rw [isTlforigDualFeasible_iff]
  refine ⟨cutPotential_of_mem hs, cutPotential_of_notMem ht, fun i j e ↦ ?_,
    fun _ _ e ↦ cutArcIndicator_nonneg S e⟩
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]

/-- Dual objective value of the initial trilevel inner problem for plans `(y, z)` and `θ`. -/
def tlforigDualObj (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ e : A i j, N.origCap e * (1 - indicator (y e)) * θ (Sum.inl e)) +
    (∑ i, ∑ j, ∑ e : AR i j, N.restCap e * indicator (z e) * θ (Sum.inr e))

theorem tlforigDualObj_def (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : N.tlforigDualObj y z θ =
      (∑ i, ∑ j, ∑ e : A i j, N.origCap e * (1 - indicator (y e)) * θ (Sum.inl e)) +
        (∑ i, ∑ j, ∑ e : AR i j, N.restCap e * indicator (z e) * θ (Sum.inr e)) := by rfl

/-- `tlforigDualObj` equals the sum of `N.effectiveCap y z e * θ e` over all combined arcs. -/
theorem tlforigDualObj_eq_sum_effectiveCap (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : N.tlforigDualObj y z θ =
      ∑ i, ∑ j, ∑ e : CombinedHom A AR i j, N.effectiveCap y z e * θ e := by
  simp only [tlforigDualObj_def, Fintype.sum_sum_type, effectiveCap_inl, effectiveCap_inr,
    Finset.sum_add_distrib]

/-- For nonnegative arc dual variables `0 ≤ θ`, `N.tlforigDualObj y z θ` is nonnegative. -/
theorem tlforigDualObj_nonneg (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {θ : TauCeti.Assignment (CombinedHom A AR) ℝ} (hθ : 0 ≤ θ) : 0 ≤ N.tlforigDualObj y z θ := by
  rw [tlforigDualObj_eq_sum_effectiveCap]
  exact sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦
    mul_nonneg (N.effectiveCap_nonneg y z i j e) (hθ i j e)

/-- Shifting `π` by `-π N.sink` and scaling by `(π N.source - π N.sink)⁻¹` converts any
`IsShiftInvariantDualFeasible` solution into an `IsTlforigDualFeasible` solution with no larger
dual objective value. -/
theorem exists_isTlforigDualFeasible_le_of_shiftInvariant (y : InterdictionPlan A)
    (z : RestructuringPlan AR) {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (h : N.IsShiftInvariantDualFeasible π θ) :
    ∃ π' θ', N.IsTlforigDualFeasible π' θ' ∧ N.tlforigDualObj y z θ' ≤ N.tlforigDualObj y z θ := by
  obtain ⟨hst, harc, hθ⟩ := h
  set d : ℝ := π N.source - π N.sink
  have hd_pos : 0 < d := by linarith
  let π' : V → ℝ := fun v ↦ (π v - π N.sink) / d
  let θ' : TauCeti.Assignment (CombinedHom A AR) ℝ := fun _ _ e ↦ θ e / d
  refine ⟨π', θ', (N.isTlforigDualFeasible_iff π' θ').2 ⟨div_self (ne_of_gt hd_pos), by simp [π'],
    fun i j e ↦ ?_, fun i j e ↦ div_nonneg (hθ i j e) hd_pos.le⟩, ?_⟩
  · have hnum : 0 ≤ (π j - π N.sink) - (π i - π N.sink) + θ e := by linarith [harc e]
    exact (div_nonneg hnum hd_pos.le).trans_eq (by simp only [π', θ']; ring)
  · have hscale : N.tlforigDualObj y z θ' = N.tlforigDualObj y z θ * d⁻¹ := by
      simp only [tlforigDualObj_eq_sum_effectiveCap, θ', div_eq_mul_inv, ← mul_assoc,
        ← Finset.sum_mul]
    rw [hscale, ← div_eq_mul_inv]; exact div_le_self (N.tlforigDualObj_nonneg y z hθ) hst

/-- Optimal objective value of the inner dual minimization of the initial trilevel formulation. -/
noncomputable def tlforigInnerVal (y : InterdictionPlan A) (z : RestructuringPlan AR) : ℝ :=
  sInf {v | ∃ π θ, N.IsTlforigDualFeasible π θ ∧ N.tlforigDualObj y z θ = v}

theorem tlforigInnerVal_def (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.tlforigInnerVal y z =
      sInf {v | ∃ π θ, N.IsTlforigDualFeasible π θ ∧ N.tlforigDualObj y z θ = v} := by rfl

/-- Optimal objective value of the shift-invariant LP dual of maximum flow for fixed `(y, z)`. -/
noncomputable def shiftInvariantInnerVal (y : InterdictionPlan A) (z : RestructuringPlan AR) : ℝ :=
  sInf {v | ∃ π θ, N.IsShiftInvariantDualFeasible π θ ∧ N.tlforigDualObj y z θ = v}

theorem shiftInvariantInnerVal_def (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.shiftInvariantInnerVal y z =
      sInf {v | ∃ π θ, N.IsShiftInvariantDualFeasible π θ ∧ N.tlforigDualObj y z θ = v} := by rfl

/-- Optimal objective value of the initial trilevel dual formulation over `Y` and `Z`. -/
noncomputable def tlforigOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) : ℝ :=
  sInf ((fun y ↦ sSup (N.tlforigInnerVal y '' Z y)) '' Y)

theorem tlforigOptVal_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.tlforigOptVal Y Z = sInf ((fun y ↦ sSup (N.tlforigInnerVal y '' Z y)) '' Y) := by rfl

/-- Weak LP duality for the shift-invariant dual: `f.val ≤ N.tlforigDualObj y z θ`. -/
theorem flow_val_le_tlforigDualObj_of_shiftInvariant (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink)
    {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hdual : N.IsShiftInvariantDualFeasible π θ) : f.val ≤ N.tlforigDualObj y z θ := by
  obtain ⟨hst, harc, hθ⟩ := hdual
  calc
    f.val = f.val * 1 := (mul_one f.val).symm
    _ ≤ f.val * (π N.source - π N.sink) := mul_le_mul_of_nonneg_left hst f.val_nonneg
    _ = ∑ i, ∑ j, ∑ e : CombinedHom A AR i j, f.toFun e * (π i - π j) :=
      flow_val_mul_sub_eq_sum N y z f π
    _ ≤ ∑ i, ∑ j, ∑ e : CombinedHom A AR i j, N.effectiveCap y z e * θ e :=
      sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun e _ ↦
        (mul_le_mul_of_nonneg_left (by linarith [harc e]) (f.nonneg e)).trans
          (mul_le_mul_of_nonneg_right (f.le_upper e) (hθ i j e))
    _ = N.tlforigDualObj y z θ := (N.tlforigDualObj_eq_sum_effectiveCap y z θ).symm

/-- Weak LP duality for `IsTlforigDualFeasible`: `f.val ≤ N.tlforigDualObj y z θ`. -/
theorem flow_val_le_tlforigDualObj (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink)
    {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hdual : N.IsTlforigDualFeasible π θ) : f.val ≤ N.tlforigDualObj y z θ :=
  N.flow_val_le_tlforigDualObj_of_shiftInvariant y z f hdual.isShiftInvariantDualFeasible

/-- `N.maxFlowVal y z ≤ N.tlforigDualObj y z θ` for any shift-invariant dual solution. -/
theorem maxFlowVal_le_tlforigDualObj_of_shiftInvariant (y : InterdictionPlan A)
    (z : RestructuringPlan AR) {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hdual : N.IsShiftInvariantDualFeasible π θ) : N.maxFlowVal y z ≤ N.tlforigDualObj y z θ := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y z
  exact hfv ▸ N.flow_val_le_tlforigDualObj_of_shiftInvariant y z f hdual

/-- `N.maxFlowVal y z ≤ N.tlforigDualObj y z θ` for any `IsTlforigDualFeasible` solution. -/
theorem maxFlowVal_le_tlforigDualObj (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hdual : N.IsTlforigDualFeasible π θ) : N.maxFlowVal y z ≤ N.tlforigDualObj y z θ :=
  N.maxFlowVal_le_tlforigDualObj_of_shiftInvariant y z hdual.isShiftInvariantDualFeasible

/-- On `cutArcIndicator S`, `N.tlforigDualObj y z` equals `TauCeti.arrowSum _ S Sᶜ`. -/
theorem tlforigDualObj_cutArcIndicator [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) :
    N.tlforigDualObj y z (cutArcIndicator S) = TauCeti.arrowSum (N.effectiveCap y z) S Sᶜ := by
  rw [tlforigDualObj_eq_sum_effectiveCap, TauCeti.arrowSum_eq_sum_ite]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- There exists a feasible cut solution `(π, θ)` attaining `N.maxFlowVal y z` in the initial
trilevel dual problem. -/
theorem exists_isFeasibleCutSolution_eq_maxFlowVal [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) : ∃ π θ, N.IsFeasibleCutSolution π θ ∧
      N.IsTlforigDualFeasible π θ ∧ N.tlforigDualObj y z θ = N.maxFlowVal y z := by
  obtain ⟨S, hs, ht, hS⟩ := N.exists_minCut_eq_maxFlowVal y z
  have hcut : N.IsFeasibleCutSolution (cutPotential S) (cutArcIndicator S) :=
    (N.isFeasibleCutSolution_def _ _).2 ⟨S, hs, ht, rfl, rfl⟩
  exact ⟨cutPotential S, cutArcIndicator S, hcut, hcut.isTlforigDualFeasible,
    (N.tlforigDualObj_cutArcIndicator y z S).trans hS.symm⟩

/-- Strong LP duality for the initial trilevel inner problem: `N.tlforigInnerVal = N.maxFlowVal`. -/
theorem tlforigInnerVal_eq_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.tlforigInnerVal y z = N.maxFlowVal y z := by
  classical
  obtain ⟨π₀, θ₀, -, hfeas₀, hval₀⟩ := N.exists_isFeasibleCutSolution_eq_maxFlowVal y z
  rw [tlforigInnerVal_def]
  exact csInf_eq_of_mem_of_le ⟨π₀, θ₀, hfeas₀, hval₀⟩
    fun _ ⟨_, _, hfeas, hv⟩ ↦ hv ▸ N.maxFlowVal_le_tlforigDualObj y z hfeas

/-- Strong LP duality for the shift-invariant dual: `N.shiftInvariantInnerVal = N.maxFlowVal`. -/
theorem shiftInvariantInnerVal_eq_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.shiftInvariantInnerVal y z = N.maxFlowVal y z := by
  classical
  obtain ⟨π₀, θ₀, -, hfeas₀, hval₀⟩ := N.exists_isFeasibleCutSolution_eq_maxFlowVal y z
  rw [shiftInvariantInnerVal_def]
  exact csInf_eq_of_mem_of_le ⟨π₀, θ₀, hfeas₀.isShiftInvariantDualFeasible, hval₀⟩
    fun _ ⟨_, _, hfeas, hv⟩ ↦ hv ▸ N.maxFlowVal_le_tlforigDualObj_of_shiftInvariant y z hfeas

/-- Fixing `π N.source = 1, π N.sink = 0` leaves the inner dual optimal value unchanged. -/
theorem shiftInvariantInnerVal_eq_tlforigInnerVal (y : InterdictionPlan A)
    (z : RestructuringPlan AR) : N.shiftInvariantInnerVal y z = N.tlforigInnerVal y z := by
  rw [shiftInvariantInnerVal_eq_maxFlowVal, tlforigInnerVal_eq_maxFlowVal]

/-- The inner minimization of the initial trilevel formulation is attained by a feasible cut. -/
theorem exists_isFeasibleCutSolution_eq_tlforigInnerVal [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) : ∃ π θ, N.IsFeasibleCutSolution π θ ∧
      N.IsTlforigDualFeasible π θ ∧ N.tlforigDualObj y z θ = N.tlforigInnerVal y z := by
  obtain ⟨π, θ, hcut, hfeas, hval⟩ := N.exists_isFeasibleCutSolution_eq_maxFlowVal y z
  exact ⟨π, θ, hcut, hfeas, hval.trans (N.tlforigInnerVal_eq_maxFlowVal y z).symm⟩

/-- Maximizing `N.tlforigInnerVal y` over `Z y` yields `N.optResponseVal Z y`. -/
theorem sSup_tlforigInnerVal_eq_optResponseVal (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (y : InterdictionPlan A) : sSup (N.tlforigInnerVal y '' Z y) = N.optResponseVal Z y := by
  rw [optResponseVal_def, funext (N.tlforigInnerVal_eq_maxFlowVal y)]

/-- Strong duality equivalence between the initial trilevel dual and bilevel formulations. -/
theorem tlforigOptVal_eq_bilevelOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.tlforigOptVal Y Z = N.bilevelOptVal Y Z := by
  rw [tlforigOptVal_def, bilevelOptVal_def, funext (N.sSup_tlforigInnerVal_eq_optResponseVal Z)]

end TlforigDual

/-! ### Linearized dual formulation `\eqref{tlf}` and Theorem `\ref{thrm:equiv}` -/

section TlfDual

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable (N : RestructuringNetwork V A AR)

/-- Feasibility of `(π, θ)` in the linearized trilevel inner minimization problem for `(y, z)` with
terminal gauge `π N.source = 1, π N.sink = 0` and all six arc-potential constraint groups. -/
def IsTlfDualFeasible (y : InterdictionPlan A) (z : RestructuringPlan AR) (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : Prop :=
  π N.source = 1 ∧ π N.sink = 0 ∧
    (∀ ⦃j⦄ (e : A N.source j), 1 - indicator (y e) ≤ π j + θ (Sum.inl e)) ∧
    (∀ ⦃i j⦄ (e : A i j), -indicator (y e) ≤ π j - π i + θ (Sum.inl e)) ∧
    (∀ ⦃i⦄ (e : A i N.sink), -indicator (y e) ≤ -π i + θ (Sum.inl e)) ∧
    (∀ ⦃j⦄ (e : AR N.source j), indicator (z e) ≤ π j + θ (Sum.inr e)) ∧
    (∀ ⦃i j⦄ (e : AR i j), indicator (z e) - 1 ≤ π j - π i + θ (Sum.inr e)) ∧
    (∀ ⦃i⦄ (e : AR i N.sink), indicator (z e) - 1 ≤ -π i + θ (Sum.inr e)) ∧ 0 ≤ θ

theorem isTlfDualFeasible_def (y : InterdictionPlan A) (z : RestructuringPlan AR) (π : V → ℝ)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsTlfDualFeasible y z π θ ↔ π N.source = 1 ∧ π N.sink = 0 ∧
      (∀ ⦃j⦄ (e : A N.source j), 1 - indicator (y e) ≤ π j + θ (Sum.inl e)) ∧
      (∀ ⦃i j⦄ (e : A i j), -indicator (y e) ≤ π j - π i + θ (Sum.inl e)) ∧
      (∀ ⦃i⦄ (e : A i N.sink), -indicator (y e) ≤ -π i + θ (Sum.inl e)) ∧
      (∀ ⦃j⦄ (e : AR N.source j), indicator (z e) ≤ π j + θ (Sum.inr e)) ∧
      (∀ ⦃i j⦄ (e : AR i j), indicator (z e) - 1 ≤ π j - π i + θ (Sum.inr e)) ∧
      (∀ ⦃i⦄ (e : AR i N.sink), indicator (z e) - 1 ≤ -π i + θ (Sum.inr e)) ∧ 0 ≤ θ := by rfl

/-- Under `π N.source = 1` and `π N.sink = 0`, the six arc-potential constraint families of
`IsTlfDualFeasible` reduce to the uniform original-arc and restructurable-arc inequalities. -/
@[simp] theorem isTlfDualFeasible_iff (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (π : V → ℝ) (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.IsTlfDualFeasible y z π θ ↔ π N.source = 1 ∧ π N.sink = 0 ∧
      (∀ ⦃i j⦄ (e : A i j), -indicator (y e) ≤ π j - π i + θ (Sum.inl e)) ∧
      (∀ ⦃i j⦄ (e : AR i j), indicator (z e) - 1 ≤ π j - π i + θ (Sum.inr e)) ∧ 0 ≤ θ := by
  rw [isTlfDualFeasible_def]
  refine ⟨fun ⟨hs, ht, _, hA, _, _, hAR, _, hθ⟩ ↦ ⟨hs, ht, hA, hAR, hθ⟩,
    fun ⟨hs, ht, hA, hAR, hθ⟩ ↦ ⟨hs, ht, fun _ e ↦ by linarith [hA e, hs], hA,
      fun _ e ↦ by linarith [hA e, ht], fun _ e ↦ by linarith [hAR e, hs], hAR,
      fun _ e ↦ by linarith [hAR e, ht], hθ⟩⟩

variable {N} in
/-- Every active feasible cut solution `(π, θ)` for `(y, z)` satisfies `IsTlfDualFeasible y z π θ`.
-/
theorem IsActiveFeasibleCutSolution.isTlfDualFeasible [DecidableEq V] {y : InterdictionPlan A}
    {z : RestructuringPlan AR} {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hcut : N.IsActiveFeasibleCutSolution y z π θ) : N.IsTlfDualFeasible y z π θ := by
  obtain ⟨S, hs, ht, rfl, rfl⟩ := (N.isActiveFeasibleCutSolution_def y z π θ).1 hcut
  rw [isTlfDualFeasible_iff]
  refine ⟨cutPotential_of_mem hs, cutPotential_of_notMem ht, fun i j e ↦ ?_, fun i j e ↦ ?_,
    fun _ _ e ↦ activeCutArcIndicator_nonneg y z S e⟩
  · rw [activeCutArcIndicator_inl]; by_cases h : i ∈ S ∧ j ∉ S
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte, add_zero]
      linarith [cutPotential_sub_nonneg_of_not h, indicator_nonneg (y e)]
  · rw [activeCutArcIndicator_inr]; by_cases h : i ∈ S ∧ j ∉ S
    · simp [h.1, h.2]
    · simp only [h, ↓reduceIte, add_zero]
      linarith [cutPotential_sub_nonneg_of_not h, indicator_le_one (z e)]

variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]

/-- Bilinear-free dual objective value of the linearized trilevel inner problem. -/
def tlfDualObj (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ e : A i j, N.origCap e * θ (Sum.inl e)) +
    (∑ i, ∑ j, ∑ e : AR i j, N.restCap e * θ (Sum.inr e))

theorem tlfDualObj_def (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.tlfDualObj θ = (∑ i, ∑ j, ∑ e : A i j, N.origCap e * θ (Sum.inl e)) +
      (∑ i, ∑ j, ∑ e : AR i j, N.restCap e * θ (Sum.inr e)) := by rfl

/-- For nonnegative arc dual variables `0 ≤ θ`, `N.tlfDualObj θ` is nonnegative. -/
theorem tlfDualObj_nonneg {θ : TauCeti.Assignment (CombinedHom A AR) ℝ} (hθ : 0 ≤ θ) :
    0 ≤ N.tlfDualObj θ := by
  rw [tlfDualObj_def]
  exact add_nonneg
    (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦
      mul_nonneg (N.origCap_nonneg e) (hθ i j (Sum.inl e)))
    (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sum_nonneg fun e _ ↦
      mul_nonneg (N.restCap_nonneg e) (hθ i j (Sum.inr e)))

/-- Evaluating `N.tlfDualObj` on `convertCutToActive y z θ` equals `N.tlforigDualObj y z θ`. -/
theorem tlfDualObj_convertCutToActive (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (θ : TauCeti.Assignment (CombinedHom A AR) ℝ) :
    N.tlfDualObj (convertCutToActive y z θ) = N.tlforigDualObj y z θ := by
  simp only [tlfDualObj_def, tlforigDualObj_def, convertCutToActive_inl, convertCutToActive_inr,
    mul_assoc]

/-- On `activeCutArcIndicator y z S`, `N.tlfDualObj` equals `TauCeti.arrowSum _ S Sᶜ`. -/
theorem tlfDualObj_activeCutArcIndicator [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (S : Finset V) :
    N.tlfDualObj (activeCutArcIndicator y z S) = TauCeti.arrowSum (N.effectiveCap y z) S Sᶜ := by
  rw [← convertCutToActive_cutArcIndicator, tlfDualObj_convertCutToActive,
    tlforigDualObj_cutArcIndicator]

variable {N} in
/-- Forward cut conversion from `IsFeasibleCutSolution` to `IsActiveFeasibleCutSolution` preserving
objective value. -/
theorem IsFeasibleCutSolution.convert_to_tlf [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hcut : N.IsFeasibleCutSolution π θ) :
    N.IsActiveFeasibleCutSolution y z π (convertCutToActive y z θ) ∧
      N.IsTlfDualFeasible y z π (convertCutToActive y z θ) ∧
      N.tlfDualObj (convertCutToActive y z θ) = N.tlforigDualObj y z θ := by
  obtain ⟨S, hs, ht, rfl, rfl⟩ := (N.isFeasibleCutSolution_def π θ).1 hcut
  have hact : N.IsActiveFeasibleCutSolution y z (cutPotential S)
      (convertCutToActive y z (cutArcIndicator S)) :=
    (N.isActiveFeasibleCutSolution_def y z _ _).2
      ⟨S, hs, ht, rfl, convertCutToActive_cutArcIndicator y z S⟩
  exact ⟨hact, hact.isTlfDualFeasible, N.tlfDualObj_convertCutToActive y z (cutArcIndicator S)⟩

variable {N} in
/-- Reverse cut conversion from `IsActiveFeasibleCutSolution` to `IsFeasibleCutSolution` preserving
objective value. -/
theorem IsActiveFeasibleCutSolution.convert_to_tlforig [DecidableEq V] {y : InterdictionPlan A}
    {z : RestructuringPlan AR} {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hcut : N.IsActiveFeasibleCutSolution y z π θ) :
    N.IsFeasibleCutSolution π (convertActiveToCut π θ) ∧
      N.IsTlforigDualFeasible π (convertActiveToCut π θ) ∧
      N.tlforigDualObj y z (convertActiveToCut π θ) = N.tlfDualObj θ := by
  obtain ⟨S, hs, ht, rfl, rfl⟩ := (N.isActiveFeasibleCutSolution_def y z π θ).1 hcut
  have hconv := convertActiveToCut_activeCutArcIndicator y z S
  have hfeasCut : N.IsFeasibleCutSolution (cutPotential S)
      (convertActiveToCut (cutPotential S) (activeCutArcIndicator y z S)) :=
    (N.isFeasibleCutSolution_def _ _).2 ⟨S, hs, ht, rfl, hconv⟩
  refine ⟨hfeasCut, hfeasCut.isTlforigDualFeasible, ?_⟩
  rw [hconv, tlforigDualObj_cutArcIndicator, tlfDualObj_activeCutArcIndicator]

/-- Weak LP duality for the linearized dual problem: `f.val ≤ N.tlfDualObj θ`. -/
theorem flow_val_le_tlfDualObj (y : InterdictionPlan A) (z : RestructuringPlan AR)
    (f : TauCeti.Flow (N.effectiveCap y z) N.source N.sink)
    {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hdual : N.IsTlfDualFeasible y z π θ) : f.val ≤ N.tlfDualObj θ := by
  obtain ⟨hs, ht, hA, hAR, hθ⟩ := (N.isTlfDualFeasible_iff y z π θ).1 hdual
  have hval : f.val = (∑ i, ∑ j, ∑ e : A i j, f.toFun (Sum.inl e) * (π i - π j)) +
      ∑ i, ∑ j, ∑ e : AR i j, f.toFun (Sum.inr e) * (π i - π j) := by
    have htel := flow_val_mul_sub_eq_sum N y z f π
    rw [hs, ht, sub_zero, mul_one] at htel
    simpa only [Fintype.sum_sum_type, Finset.sum_add_distrib] using htel
  rw [hval, tlfDualObj_def]
  refine add_le_add
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun e _ ↦ ?_)
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun e _ ↦ ?_)
  · cases hye : y e
    · have hpot : π i - π j ≤ θ (Sum.inl e) := by
        have h := hA e; rw [hye, indicator_false, neg_zero] at h; linarith
      have hcap : f.toFun (Sum.inl e) ≤ N.origCap e := by
        simpa [effectiveCap_inl, hye] using f.le_upper (Sum.inl e)
      exact (mul_le_mul_of_nonneg_left hpot (f.nonneg (Sum.inl e))).trans
        (mul_le_mul_of_nonneg_right hcap (hθ i j (Sum.inl e)))
    · have hf0 : f.toFun (Sum.inl e) = 0 := le_antisymm
        (by simpa [effectiveCap_inl, hye] using f.le_upper (Sum.inl e)) (f.nonneg (Sum.inl e))
      rw [hf0, zero_mul]; exact mul_nonneg (N.origCap_nonneg e) (hθ i j (Sum.inl e))
  · cases hze : z e
    · have hf0 : f.toFun (Sum.inr e) = 0 := le_antisymm
        (by simpa [effectiveCap_inr, hze] using f.le_upper (Sum.inr e)) (f.nonneg (Sum.inr e))
      rw [hf0, zero_mul]; exact mul_nonneg (N.restCap_nonneg e) (hθ i j (Sum.inr e))
    · have hpot : π i - π j ≤ θ (Sum.inr e) := by
        have h := hAR e; rw [hze, indicator_true, sub_self] at h; linarith
      have hcap : f.toFun (Sum.inr e) ≤ N.restCap e := by
        simpa [effectiveCap_inr, hze] using f.le_upper (Sum.inr e)
      exact (mul_le_mul_of_nonneg_left hpot (f.nonneg (Sum.inr e))).trans
        (mul_le_mul_of_nonneg_right hcap (hθ i j (Sum.inr e)))

/-- `N.maxFlowVal y z ≤ N.tlfDualObj θ` for any `IsTlfDualFeasible y z` solution. -/
theorem maxFlowVal_le_tlfDualObj (y : InterdictionPlan A) (z : RestructuringPlan AR)
    {π : V → ℝ} {θ : TauCeti.Assignment (CombinedHom A AR) ℝ}
    (hdual : N.IsTlfDualFeasible y z π θ) : N.maxFlowVal y z ≤ N.tlfDualObj θ := by
  obtain ⟨f, -, hfv⟩ := N.exists_isMaximum_flow y z
  exact hfv ▸ N.flow_val_le_tlfDualObj y z f hdual

/-- Optimal objective value of the inner linearized dual minimization for `(y, z)`. -/
noncomputable def tlfInnerVal (y : InterdictionPlan A) (z : RestructuringPlan AR) : ℝ :=
  sInf {v | ∃ π θ, N.IsTlfDualFeasible y z π θ ∧ N.tlfDualObj θ = v}

theorem tlfInnerVal_def (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.tlfInnerVal y z = sInf {v | ∃ π θ, N.IsTlfDualFeasible y z π θ ∧ N.tlfDualObj θ = v} := by rfl

/-- Optimal objective value of the linearized trilevel dual formulation over `Y` and `Z`. -/
noncomputable def tlfOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) : ℝ :=
  sInf ((fun y ↦ sSup (N.tlfInnerVal y '' Z y)) '' Y)

theorem tlfOptVal_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.tlfOptVal Y Z = sInf ((fun y ↦ sSup (N.tlfInnerVal y '' Z y)) '' Y) := by rfl

/-- Active feasible cut attainment of `N.maxFlowVal y z` in the linearized trilevel dual problem. -/
theorem exists_isActiveFeasibleCutSolution_eq_maxFlowVal [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) : ∃ π θ, N.IsActiveFeasibleCutSolution y z π θ ∧
      N.IsTlfDualFeasible y z π θ ∧ N.tlfDualObj θ = N.maxFlowVal y z := by
  obtain ⟨S, hs, ht, hS⟩ := N.exists_minCut_eq_maxFlowVal y z
  have hact : N.IsActiveFeasibleCutSolution y z (cutPotential S) (activeCutArcIndicator y z S) :=
    (N.isActiveFeasibleCutSolution_def y z _ _).2 ⟨S, hs, ht, rfl, rfl⟩
  exact ⟨cutPotential S, activeCutArcIndicator y z S, hact, hact.isTlfDualFeasible,
    (N.tlfDualObj_activeCutArcIndicator y z S).trans hS.symm⟩

/-- Strong LP duality for the linearized trilevel inner problem: `N.tlfInnerVal = N.maxFlowVal`. -/
theorem tlfInnerVal_eq_maxFlowVal (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.tlfInnerVal y z = N.maxFlowVal y z := by
  classical
  obtain ⟨π₀, θ₀, -, hfeas₀, hval₀⟩ := N.exists_isActiveFeasibleCutSolution_eq_maxFlowVal y z
  rw [tlfInnerVal_def]
  exact csInf_eq_of_mem_of_le ⟨π₀, θ₀, hfeas₀, hval₀⟩
    fun _ ⟨_, _, hfeas, hv⟩ ↦ hv ▸ N.maxFlowVal_le_tlfDualObj y z hfeas

/-- Active feasible cut attainment of `N.tlfInnerVal y z`. -/
theorem exists_isActiveFeasibleCutSolution_eq_tlfInnerVal [DecidableEq V] (y : InterdictionPlan A)
    (z : RestructuringPlan AR) : ∃ π θ, N.IsActiveFeasibleCutSolution y z π θ ∧
      N.IsTlfDualFeasible y z π θ ∧ N.tlfDualObj θ = N.tlfInnerVal y z := by
  obtain ⟨π, θ, hcut, hfeas, hval⟩ := N.exists_isActiveFeasibleCutSolution_eq_maxFlowVal y z
  exact ⟨π, θ, hcut, hfeas, hval.trans (N.tlfInnerVal_eq_maxFlowVal y z).symm⟩

/-- Equivalence of the inner optimal objective values via mutual cut-solution conversion. -/
theorem tlforigInnerVal_eq_tlfInnerVal (y : InterdictionPlan A) (z : RestructuringPlan AR) :
    N.tlforigInnerVal y z = N.tlfInnerVal y z := by
  classical
  have hbdd_tlf : BddBelow {v | ∃ π θ, N.IsTlfDualFeasible y z π θ ∧ N.tlfDualObj θ = v} :=
    ⟨0, fun _ ⟨π, θ, hfeas, hv⟩ ↦
      hv ▸ N.tlfDualObj_nonneg ((N.isTlfDualFeasible_iff y z π θ).1 hfeas).2.2.2.2⟩
  have hbdd_orig : BddBelow {v | ∃ π θ, N.IsTlforigDualFeasible π θ ∧ N.tlforigDualObj y z θ = v} :=
    ⟨0, fun _ ⟨π, θ, hfeas, hv⟩ ↦
      hv ▸ N.tlforigDualObj_nonneg y z ((N.isTlforigDualFeasible_iff π θ).1 hfeas).2.2.2⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨π₂, θ₂, hcut₂, -, hval₂⟩ := N.exists_isActiveFeasibleCutSolution_eq_tlfInnerVal y z
    obtain ⟨-, hfeas₂, hobj₂⟩ := hcut₂.convert_to_tlforig; rw [tlforigInnerVal_def]
    exact csInf_le hbdd_orig ⟨π₂, convertActiveToCut π₂ θ₂, hfeas₂, hobj₂.trans hval₂⟩
  · obtain ⟨π₁, θ₁, hcut₁, -, hval₁⟩ := N.exists_isFeasibleCutSolution_eq_tlforigInnerVal y z
    obtain ⟨-, hfeas₁, hobj₁⟩ := hcut₁.convert_to_tlf y z; rw [tlfInnerVal_def]
    exact csInf_le hbdd_tlf ⟨π₁, convertCutToActive y z θ₁, hfeas₁, hobj₁.trans hval₁⟩

/-- Equivalence of the optimal objective values of the initial and linearized trilevel dual
formulations for all `Y` and `Z`. -/
theorem tlforigOptVal_eq_tlfOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.tlforigOptVal Y Z = N.tlfOptVal Y Z := by
  rw [tlforigOptVal_def, tlfOptVal_def,
    funext fun y ↦ funext fun z ↦ N.tlforigInnerVal_eq_tlfInnerVal y z]

/-- Maximizing `N.tlfInnerVal y` over `Z y` yields `N.optResponseVal Z y`. -/
theorem sSup_tlfInnerVal_eq_optResponseVal (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (y : InterdictionPlan A) : sSup (N.tlfInnerVal y '' Z y) = N.optResponseVal Z y := by
  rw [optResponseVal_def, funext (N.tlfInnerVal_eq_maxFlowVal y)]

/-- `N.tlfOptVal Y Z` equals `N.bilevelOptVal Y Z`. -/
theorem tlfOptVal_eq_bilevelOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.tlfOptVal Y Z = N.bilevelOptVal Y Z := by
  rw [← tlforigOptVal_eq_tlfOptVal, tlforigOptVal_eq_bilevelOptVal]

end TlfDual

/-! ### Full-enumeration formulation `\eqref{tlfFE}` -/

section TlfFullEnumeration

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
variable (N : RestructuringNetwork V A AR)

/-- Feasibility of `(y, π, θ, η)` in the single-level full-enumeration reformulation: `y ∈ Y` and
for every `z ∈ Z y`, `(π z, θ z)` is feasible for `(y, z)` with `N.tlfDualObj (θ z) ≤ η`. -/
def IsTlfFEFeasible (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) (y : InterdictionPlan A)
    (π : RestructuringPlan AR → V → ℝ)
    (θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ) (η : ℝ) : Prop :=
  y ∈ Y ∧ ∀ z ∈ Z y, N.tlfDualObj (θ z) ≤ η ∧ N.IsTlfDualFeasible y z (π z) (θ z)

theorem isTlfFEFeasible_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) (y : InterdictionPlan A)
    (π : RestructuringPlan AR → V → ℝ)
    (θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ) (η : ℝ) :
    N.IsTlfFEFeasible Y Z y π θ η ↔
      y ∈ Y ∧ ∀ z ∈ Z y, N.tlfDualObj (θ z) ≤ η ∧ N.IsTlfDualFeasible y z (π z) (θ z) := by rfl

variable {N} in
/-- When `(Z y).Nonempty`, `N.IsTlfFEFeasible Y Z y π θ η` implies `N.optResponseVal Z y ≤ η`. -/
theorem IsTlfFEFeasible.optResponseVal_le {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} {y : InterdictionPlan A}
    {π : RestructuringPlan AR → V → ℝ}
    {θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ} {η : ℝ}
    (hfe : N.IsTlfFEFeasible Y Z y π θ η) (hZy : (Z y).Nonempty) : N.optResponseVal Z y ≤ η :=
  N.optResponseVal_le hZy fun z hz ↦
    (N.maxFlowVal_le_tlfDualObj y z (hfe.2 z hz).2).trans (hfe.2 z hz).1

variable {N} in
/-- When `(Z y).Nonempty`, `N.IsTlfFEFeasible Y Z y π θ η` implies `N.bilevelOptVal Y Z ≤ η`. -/
theorem IsTlfFEFeasible.bilevelOptVal_le {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} {y : InterdictionPlan A}
    {π : RestructuringPlan AR → V → ℝ}
    {θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ} {η : ℝ}
    (hfe : N.IsTlfFEFeasible Y Z y π θ η) (hZy : (Z y).Nonempty) : N.bilevelOptVal Y Z ≤ η :=
  (N.bilevelOptVal_le hfe.1).trans (hfe.optResponseVal_le hZy)

/-- Optimal objective value of the full-enumeration master formulation over `(y, π, θ, η)`. -/
noncomputable def tlfFEOptVal (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) : ℝ :=
  sInf {η | ∃ y π θ, N.IsTlfFEFeasible Y Z y π θ η}

theorem tlfFEOptVal_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR)) :
    N.tlfFEOptVal Y Z = sInf {η | ∃ y π θ, N.IsTlfFEFeasible Y Z y π θ η} := by rfl

private theorem exists_activeCutFamily_eq_maxFlowVal [DecidableEq V] (y : InterdictionPlan A) :
    ∃ (π : RestructuringPlan AR → V → ℝ)
      (θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ),
      ∀ z, N.IsActiveFeasibleCutSolution y z (π z) (θ z) ∧
        N.IsTlfDualFeasible y z (π z) (θ z) ∧ N.tlfDualObj (θ z) = N.maxFlowVal y z := by
  let cutChoice : RestructuringPlan AR → Finset V :=
    fun z ↦ Classical.choose (N.exists_minCut_eq_maxFlowVal y z)
  have hcutSpec : ∀ z, N.source ∈ cutChoice z ∧ N.sink ∉ cutChoice z ∧
      N.maxFlowVal y z = TauCeti.arrowSum (N.effectiveCap y z) (cutChoice z) (cutChoice z)ᶜ :=
    fun z ↦ Classical.choose_spec (N.exists_minCut_eq_maxFlowVal y z)
  refine ⟨fun z ↦ cutPotential (cutChoice z),
    fun z ↦ activeCutArcIndicator y z (cutChoice z), fun z ↦ ?_⟩
  have hact : N.IsActiveFeasibleCutSolution y z (cutPotential (cutChoice z))
      (activeCutArcIndicator y z (cutChoice z)) :=
    (N.isActiveFeasibleCutSolution_def y z _ _).2
      ⟨cutChoice z, (hcutSpec z).1, (hcutSpec z).2.1, rfl, rfl⟩
  exact ⟨hact, hact.isTlfDualFeasible,
    (N.tlfDualObj_activeCutArcIndicator y z (cutChoice z)).trans (hcutSpec z).2.2.symm⟩

/-- For fixed `y` with `(Z y).Nonempty`, enumerating linearized dual variables over `z ∈ Z y`
minimizes `η` at `N.optResponseVal Z y`. -/
theorem sInf_tlfEnumeration_eq_optResponseVal {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
    {y : InterdictionPlan A} (hZy : (Z y).Nonempty) :
    sInf {η | ∃ (π : RestructuringPlan AR → V → ℝ)
        (θ : RestructuringPlan AR → TauCeti.Assignment (CombinedHom A AR) ℝ),
        ∀ z ∈ Z y, N.tlfDualObj (θ z) ≤ η ∧ N.IsTlfDualFeasible y z (π z) (θ z)} =
      N.optResponseVal Z y := by
  classical
  obtain ⟨π₀, θ₀, hfam⟩ := N.exists_activeCutFamily_eq_maxFlowVal y
  exact csInf_eq_of_mem_of_le
    ⟨π₀, θ₀, fun z hz ↦ ⟨(hfam z).2.2.trans_le (N.maxFlowVal_le_optResponseVal hz), (hfam z).2.1⟩⟩
    fun _ ⟨_, _, h⟩ ↦ N.optResponseVal_le hZy fun z hz ↦
      (N.maxFlowVal_le_tlfDualObj y z (h z hz).2).trans (h z hz).1

/-- When `Y` and each `Z y` (`y ∈ Y`) are nonempty, `N.tlfFEOptVal Y Z = N.bilevelOptVal Y Z`. -/
theorem tlfFEOptVal_eq_bilevelOptVal {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (Z y).Nonempty) : N.tlfFEOptVal Y Z = N.bilevelOptVal Y Z := by
  classical
  obtain ⟨y₀, hy₀, -, hy₀eq⟩ := N.exists_isMinOn_bilevelOpt hY
  obtain ⟨π₀, θ₀, hfam⟩ := N.exists_activeCutFamily_eq_maxFlowVal y₀
  rw [tlfFEOptVal_def]
  exact csInf_eq_of_mem_of_le
    ⟨y₀, π₀, θ₀, hy₀, fun z hz ↦
      ⟨(hfam z).2.2.trans_le ((N.maxFlowVal_le_optResponseVal hz).trans_eq hy₀eq), (hfam z).2.1⟩⟩
    fun _ ⟨y, _, _, hfe⟩ ↦ hfe.bilevelOptVal_le (hZ y hfe.1)

/-- When `Y` and each `Z y` (`y ∈ Y`) are nonempty, `N.tlfFEOptVal Y Z = N.tlfOptVal Y Z`. -/
theorem tlfFEOptVal_eq_tlfOptVal {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (Z y).Nonempty) : N.tlfFEOptVal Y Z = N.tlfOptVal Y Z := by
  rw [N.tlfFEOptVal_eq_bilevelOptVal hY hZ, N.tlfOptVal_eq_bilevelOptVal]

/-- When `Y` and each `Z y` (`y ∈ Y`) are nonempty, `N.tlfFEOptVal Y Z = N.tlforigOptVal Y Z`. -/
theorem tlfFEOptVal_eq_tlforigOptVal {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (Z y).Nonempty) : N.tlfFEOptVal Y Z = N.tlforigOptVal Y Z := by
  rw [N.tlfFEOptVal_eq_tlfOptVal hY hZ, N.tlforigOptVal_eq_tlfOptVal]

/-- When `Y` and each `Z y` (`y ∈ Y`) are nonempty, the full-enumeration master problem attains
`N.tlfFEOptVal Y Z` at an optimal `y ∈ Y` and active feasible cut solutions `(π z, θ z)`. -/
theorem exists_opt_tlfFE [DecidableEq V] {Y : Set (InterdictionPlan A)}
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    ∃ y π θ, N.IsTlfFEFeasible Y Z y π θ (N.tlfFEOptVal Y Z) ∧
      (∀ z ∈ Z y, N.IsActiveFeasibleCutSolution y z (π z) (θ z)) ∧
      N.optResponseVal Z y = N.tlfFEOptVal Y Z := by
  obtain ⟨y₀, hy₀, -, hy₀eq⟩ := N.exists_isMinOn_bilevelOpt hY
  obtain ⟨π₀, θ₀, hfam⟩ := N.exists_activeCutFamily_eq_maxFlowVal y₀
  have hfeEq : N.tlfFEOptVal Y Z = N.bilevelOptVal Y Z := N.tlfFEOptVal_eq_bilevelOptVal hY hZ
  refine ⟨y₀, π₀, θ₀, ⟨hy₀, fun z hz ↦ ⟨?_, (hfam z).2.1⟩⟩,
    fun z _ ↦ (hfam z).1, hy₀eq.trans hfeEq.symm⟩
  have h1 : N.maxFlowVal y₀ z ≤ N.tlfFEOptVal Y Z :=
    (N.maxFlowVal_le_optResponseVal hz).trans_eq (hy₀eq.trans hfeEq.symm)
  exact (hfam z).2.2.trans_le h1

end TlfFullEnumeration

end RestructuringNetwork

end Papers.arxiv_2011_07093
