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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Network.MinimumCut.Residual

/-!
# Flow-Preserving Restructuring Across Minimum Cuts

This module formalizes the structural flow-preservation theory and counterintuitive finite-network
example for the maximum flow network interdiction problem with restructuring (MFNIP-R) from
Section 2.2 and Appendix A of Kosmas, Sharkey, Mitchell, Maass, and Martin (`arXiv:2011.07093v4`,
updated 2022-12-02), under standard Lean axioms.

## Main declarations

- `RestructuringNetwork.residualAuxCap`, `residualSourceSet`, `residualSourceFinset`: auxiliary
  residual capacities `D_f`, source-reachable cut `U`, optimal-flow invariance, and min-cut duality.
- `RestructuringNetwork.maxFlowVal_singleArc_eq_of_sinkside`,
  `maxFlowVal_singleArc_eq_of_sourceside`, `maxFlowVal_singleArc_eq_of_crosscut`,
  `maxFlowVal_noRestructuring_lt_singleArc`, `maxFlowVal_singleArc_eq_iff`: full bi-directional
  Lemma 1 characterizing single-arc flow preservation.
- `RestructuringNetwork.AugStep`, `IsAugWalk`, `CompletesSimpleSTPath`,
  `maxFlowVal_eq_of_sinkside_or_sourceside`, `optResponseVal_eq_of_sinkside_or_sourceside`,
  `maxFlowVal_eq_of_no_completing_subset`, `optResponseVal_eq_of_no_completing_subset`,
  `maxFlowVal_noRestructuring_lt_of_completesSimpleSTPath`: Theorem 1 Parts 1 and 2 and sharpness.
- `exists_flowIncrease_and_mfnipSuboptimal`: explicit 4-vertex simple DAG witness illustrating
  post-interdiction flow increase and MFNIP suboptimality (Section 2.2, Figure 2).

## Source correspondence

- Section 2.2 flow-increase example (`main.tex:136-175`):
  `exists_flowIncrease_and_mfnipSuboptimal`.
- Auxiliary network `D_f` and cut `[U, \bar{U}]` (`main.tex:176-177`): `residualAuxCap`,
  `residualAuxCap_inl_pos_iff`, `residualAuxCap_inr_pos_iff`, `residualSourceSet`,
  `residualSourceFinset`, `residualSourceSet_eq_of_isMaximum`,
  `positiveReachable_sink_residualAuxCap_iff`, `isMinimum_interdictedCap_residualSourceFinset`,
  `isMinimum_effectiveCap_noRestructuring_residualSourceFinset`,
  `positiveReachable_liftInterdictedFlow_noRestructuring_iff`.
- Lemma 1 and Appendix A proof (`main.tex:178-187, 779-791`):
  `maxFlowVal_singleArc_eq_of_sinkside`, `maxFlowVal_singleArc_eq_of_sourceside`,
  `maxFlowVal_singleArc_eq_of_crosscut`, `maxFlowVal_noRestructuring_lt_singleArc`,
  `maxFlowVal_singleArc_eq_iff`.
- Theorem 1 (`main.tex:192-199`): `AugStep`, `IsAugWalk`, `CompletesSimpleSTPath`,
  `maxFlowVal_eq_of_sinkside_or_sourceside`, `optResponseVal_eq_of_sinkside_or_sourceside`,
  `maxFlowVal_eq_of_no_completing_subset`, `optResponseVal_eq_of_no_completing_subset`,
  `maxFlowVal_noRestructuring_lt_of_completesSimpleSTPath`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset TauCeti

universe u v w

namespace RestructuringNetwork

/-! ### Auxiliary residual network `D_f` and source-reachable cut `[U, Uᶜ]` (`main.tex:159-160`) -/

section ResidualAux

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable [Fintype V] [∀ x x', Fintype (A x x')]
variable (N : RestructuringNetwork V A AR)

/-- Residual capacity assignment of the auxiliary residual network `D_f` for `(y, f)`. -/
def residualAuxCap (y : InterdictionPlan A) (f : Flow (N.interdictedCap y) N.source N.sink) :
    Assignment (ResidualHom A) ℝ :=
  residualCapacity 0 (N.interdictedCap y) f.toFun

theorem residualAuxCap_def (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) :
    N.residualAuxCap y f = residualCapacity 0 (N.interdictedCap y) f.toFun := by rfl

@[simp, grind =] theorem residualAuxCap_inl (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {x x' : V} (e : A x x') :
    N.residualAuxCap y f (Sum.inl e) = N.interdictedCap y e - f.toFun e := by
  simp [residualAuxCap_def]

@[simp, grind =] theorem residualAuxCap_inr (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {x x' : V} (e : A x' x) :
    N.residualAuxCap y f (Sum.inr e) = f.toFun e := by simp [residualAuxCap_def]

/-- A forward residual arrow `Sum.inl e` is positive in `D_f` iff `f` is strictly below capacity. -/
theorem residualAuxCap_inl_pos_iff (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {x x' : V} (e : A x x') :
    0 < N.residualAuxCap y f (Sum.inl e) ↔ f.toFun e < N.interdictedCap y e := by
  rw [residualAuxCap_inl, sub_pos]

/-- A backward residual arrow `Sum.inr e` is positive in `D_f` iff `f` has positive flow on `e`. -/
theorem residualAuxCap_inr_pos_iff (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {x x' : V} (e : A x' x) :
    0 < N.residualAuxCap y f (Sum.inr e) ↔ 0 < f.toFun e := by rw [residualAuxCap_inr]

/-- Residual capacities in `D_f` are nonnegative. -/
theorem residualAuxCap_nonneg (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) : 0 ≤ N.residualAuxCap y f := by
  rw [residualAuxCap_def]; exact residualCapacity_nonneg f.mem_Icc

/-- Source-side vertex set `U` of vertices positively reachable from `N.source` in `D_f`. -/
def residualSourceSet (y : InterdictionPlan A) (f : Flow (N.interdictedCap y) N.source N.sink) :
    Set V := {v | PositiveReachable (N.residualAuxCap y f) N.source v}

theorem residualSourceSet_def (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) :
    N.residualSourceSet y f = {v | PositiveReachable (N.residualAuxCap y f) N.source v} := by rfl

@[simp, grind =] theorem mem_residualSourceSet_iff (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {v : V} :
    v ∈ N.residualSourceSet y f ↔ PositiveReachable (N.residualAuxCap y f) N.source v := by rfl

/-- The source vertex belongs to `residualSourceSet y f`. -/
theorem source_mem_residualSourceSet (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) :
    N.source ∈ N.residualSourceSet y f := PositiveReachable.refl _ N.source

/-- Finite source-side cut `U` of vertices positively reachable from `N.source` in `D_f`. -/
noncomputable def residualSourceFinset (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) : Finset V :=
  @Finset.filter V (fun v ↦ v ∈ N.residualSourceSet y f)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

@[simp] theorem mem_residualSourceFinset_iff (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {v : V} :
    v ∈ N.residualSourceFinset y f ↔ v ∈ N.residualSourceSet y f := by simp [residualSourceFinset]

@[simp] theorem coe_residualSourceFinset (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) :
    (N.residualSourceFinset y f : Set V) = N.residualSourceSet y f := by ext v; simp

/-- The source vertex belongs to `residualSourceFinset y f`. -/
theorem source_mem_residualSourceFinset (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) :
    N.source ∈ N.residualSourceFinset y f := by simp

/-- When `f` is maximum, `N.sink` does not belong to `residualSourceSet y f`. -/
theorem sink_notMem_residualSourceSet_of_isMaximum (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    N.sink ∉ N.residualSourceSet y f := by
  rw [mem_residualSourceSet_iff, residualAuxCap_def]
  exact ((Flow.isMaximum_toBoundedFlow f).2 hf).not_positiveReachable N.source_ne_sink

/-- When `f` is maximum, `N.sink` does not belong to `residualSourceFinset y f`. -/
theorem sink_notMem_residualSourceFinset_of_isMaximum (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    N.sink ∉ N.residualSourceFinset y f := by
  rw [mem_residualSourceFinset_iff]; exact N.sink_notMem_residualSourceSet_of_isMaximum y hf

/-- When `f` is maximum, no vertex in `residualSourceSet y f` can reach `N.sink` in `D_f`. -/
theorem not_positiveReachable_sink_of_mem_residualSourceSet (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {j : V} (hj : j ∈ N.residualSourceSet y f) :
    ¬ PositiveReachable (N.residualAuxCap y f) j N.sink :=
  fun hjt ↦ N.sink_notMem_residualSourceSet_of_isMaximum y hf (hj.trans hjt)

/-- Positive reachability from `N.source` in `D_f` is invariant across maximum flows. -/
theorem positiveReachable_source_residualAuxCap_iff (y : InterdictionPlan A)
    {f g : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) (hg : g.IsMaximum)
    {v : V} :
    PositiveReachable (N.residualAuxCap y f) N.source v ↔
      PositiveReachable (N.residualAuxCap y g) N.source v := by
  rw [residualAuxCap_def, residualAuxCap_def]
  exact ((Flow.isMaximum_toBoundedFlow f).2 hf).positiveReachable_source_iff
    N.source_ne_sink ((Flow.isMaximum_toBoundedFlow g).2 hg)

/-- The source-side cut `residualSourceSet y f` is the same for all maximum flows `f` and `g`. -/
theorem residualSourceSet_eq_of_isMaximum (y : InterdictionPlan A)
    {f g : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) (hg : g.IsMaximum) :
    N.residualSourceSet y f = N.residualSourceSet y g := by
  ext v; exact N.positiveReachable_source_residualAuxCap_iff y hf hg

/-- The finite source-side cut `residualSourceFinset y f` is the same for all maximum flows. -/
theorem residualSourceFinset_eq_of_isMaximum (y : InterdictionPlan A)
    {f g : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) (hg : g.IsMaximum) :
    N.residualSourceFinset y f = N.residualSourceFinset y g := by
  ext v; simp [N.residualSourceSet_eq_of_isMaximum y hf hg]

/-- Positive reachability to `N.sink` in `D_f` is invariant across maximum flows. -/
theorem positiveReachable_sink_residualAuxCap_iff (y : InterdictionPlan A)
    {f g : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) (hg : g.IsMaximum)
    {v : V} :
    PositiveReachable (N.residualAuxCap y f) v N.sink ↔
      PositiveReachable (N.residualAuxCap y g) v N.sink := by
  rw [residualAuxCap_def, residualAuxCap_def]
  exact ((Flow.isMaximum_toBoundedFlow f).2 hf).positiveReachable_sink_iff
    N.source_ne_sink ((Flow.isMaximum_toBoundedFlow g).2 hg)

/-- When `f` is maximum, `residualSourceFinset y f` is a minimum `(N.source, N.sink)`-cut of
`N.interdictedCap y`. -/
theorem isMinimum_interdictedCap_residualSourceFinset [DecidableEq V] (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    TerminalCut.IsMinimum (fun S : Finset V ↦ arrowSum (N.interdictedCap y) S Sᶜ)
      {N.source} {N.sink} (N.residualSourceFinset y f) := by
  rw [hf.isMinimum_iff]
  refine ⟨N.source_mem_residualSourceFinset y f,
    N.sink_notMem_residualSourceFinset_of_isMaximum y hf, fun v hv w hw e ↦ ?_⟩
  rw [mem_residualSourceFinset_iff, mem_residualSourceSet_iff] at hv hw; rw [← residualAuxCap_def]
  exact ((N.residualAuxCap_nonneg y f v w e).eq_or_lt.resolve_right
    fun hpos ↦ hw (hv.tail e hpos)).symm

/-- When `f` is maximum, the cut capacity of `residualSourceFinset y f` in `N.interdictedCap y`
equals `f.val`. -/
theorem arrowSum_interdictedCap_residualSourceFinset [DecidableEq V] (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    arrowSum (N.interdictedCap y)
      (N.residualSourceFinset y f) (N.residualSourceFinset y f)ᶜ = f.val := by
  have hmin := N.isMinimum_interdictedCap_residualSourceFinset y hf
  have hcut : cutBound (0 : Assignment A ℝ) (N.interdictedCap y) =
      fun S : Finset V ↦ arrowSum (N.interdictedCap y) S Sᶜ :=
    funext (cutBound_zero_left (N.interdictedCap y))
  rw [← hcut] at hmin
  have hval := (((Flow.isMaximum_toBoundedFlow f).2 hf).isMinimum_cutBound_iff_val_eq.1 hmin).2.2
  rw [hcut] at hval; exact hval.symm

end ResidualAux

/-! ### Effective minimum-cut duality and combined residual bridge -/

section CombinedResidualBridge

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
variable [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
variable (N : RestructuringNetwork V A AR)

omit [Fintype V] in
/-- Effective cut capacity under `noRestructuring` equals post-interdiction original cut capacity.
-/
@[simp]
theorem arrowSum_effectiveCap_noRestructuring (y : InterdictionPlan A) (S T : Finset V) :
    arrowSum (N.effectiveCap y noRestructuring) S T = arrowSum (N.interdictedCap y) S T := by
  rw [N.arrowSum_effectiveCap, arrowSum_def]; simp

/-- When `f` is maximum on `N.interdictedCap y`, `residualSourceFinset y f` is a minimum
`(N.source, N.sink)`-cut of `N.effectiveCap y noRestructuring`. -/
theorem isMinimum_effectiveCap_noRestructuring_residualSourceFinset [DecidableEq V]
    (y : InterdictionPlan A) {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    TerminalCut.IsMinimum (fun S : Finset V ↦ arrowSum (N.effectiveCap y noRestructuring) S Sᶜ)
      {N.source} {N.sink} (N.residualSourceFinset y f) := by
  have hfun : (fun S : Finset V ↦ arrowSum (N.effectiveCap y noRestructuring) S Sᶜ) =
      fun S : Finset V ↦ arrowSum (N.interdictedCap y) S Sᶜ :=
    funext fun S ↦ N.arrowSum_effectiveCap_noRestructuring y S Sᶜ
  rw [hfun]; exact N.isMinimum_interdictedCap_residualSourceFinset y hf

/-- When `f` is maximum on `N.interdictedCap y`, the effective cut capacity of
`residualSourceFinset y f` under `noRestructuring` equals `N.maxFlowVal y noRestructuring`. -/
theorem arrowSum_effectiveCap_noRestructuring_residualSourceFinset [DecidableEq V]
    (y : InterdictionPlan A) {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) :
    arrowSum (N.effectiveCap y noRestructuring)
      (N.residualSourceFinset y f) (N.residualSourceFinset y f)ᶜ =
      N.maxFlowVal y noRestructuring := by
  rw [N.arrowSum_effectiveCap_noRestructuring, N.arrowSum_interdictedCap_residualSourceFinset y hf,
    N.maxFlowVal_noRestructuring_eq y hf]

private def liftResidualArrow {x x' : V} (r : ResidualHom A x x') :
    ResidualHom (CombinedHom A AR) x x' :=
  Sum.elim (fun a ↦ Sum.inl (Sum.inl a)) (fun a ↦ Sum.inr (Sum.inl a)) r

private theorem residualCapacity_liftResidualArrow (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (f : Flow (N.interdictedCap y) N.source N.sink)
    {x x' : V} (r : ResidualHom A x x') :
    residualCapacity 0 (N.effectiveCap y z) (N.liftInterdictedFlow y z f).toFun
      (liftResidualArrow (AR := AR) r) = N.residualAuxCap y f r := by
  rcases r with a | a <;> simp [liftResidualArrow]

private theorem pos_residualCapacity_liftInterdictedFlow (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (f : Flow (N.interdictedCap y) N.source N.sink)
    {x x' : V} {r : ResidualHom (CombinedHom A AR) x x'}
    (hr : 0 < residualCapacity 0 (N.effectiveCap y z) (N.liftInterdictedFlow y z f).toFun r) :
    (∃ r₀ : ResidualHom A x x', 0 < N.residualAuxCap y f r₀) ∨
      (∃ e : AR x x', z e = true ∧ 0 < N.restCap e) := by
  rcases r with (a | e) | (a | e)
  · exact Or.inl ⟨Sum.inl a, by simpa using hr⟩
  · simp only [residualCapacity_inl, effectiveCap_inr, liftInterdictedFlow_toFun_inr,
      sub_zero] at hr
    cases hze : z e
    · simp [hze] at hr
    · simp only [hze, indicator_true, mul_one] at hr; exact Or.inr ⟨e, hze, hr⟩
  · exact Or.inl ⟨Sum.inr a, by simpa using hr⟩
  · simp at hr

/-- Positive reachability in `D_f` lifts to positive reachability in the residual network of
`N.liftInterdictedFlow y z f`. -/
theorem positiveReachable_liftInterdictedFlow_of_residualAuxCap (y : InterdictionPlan A)
    (z : RestructuringPlan AR) (f : Flow (N.interdictedCap y) N.source N.sink)
    {u w : V} (h : PositiveReachable (N.residualAuxCap y f) u w) :
    PositiveReachable (residualCapacity 0 (N.effectiveCap y z) (N.liftInterdictedFlow y z f).toFun)
      u w := by
  rw [positiveReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨r₀, hr₀⟩ := he
    exact .tail ih ⟨liftResidualArrow (AR := AR) r₀,
      (N.residualCapacity_liftResidualArrow y z f r₀).symm ▸ hr₀⟩

/-- Under `noRestructuring`, positive reachability in the residual network of
`N.liftInterdictedFlow y noRestructuring f` coincides with positive reachability in `D_f`. -/
theorem positiveReachable_liftInterdictedFlow_noRestructuring_iff (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) {u w : V} :
    PositiveReachable (residualCapacity 0 (N.effectiveCap y noRestructuring)
      (N.liftInterdictedFlow y noRestructuring f).toFun) u w ↔
      PositiveReachable (N.residualAuxCap y f) u w := by
  refine ⟨fun h ↦ ?_, N.positiveReachable_liftInterdictedFlow_of_residualAuxCap y noRestructuring f⟩
  rw [positiveReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    obtain ⟨r, hr⟩ := he
    rcases N.pos_residualCapacity_liftInterdictedFlow y noRestructuring f hr with
      ⟨r₀, hpos⟩ | ⟨e, hze, _⟩
    · exact .tail ih ⟨r₀, hpos⟩
    · simp at hze

/-! ### Augmented residual walks, Lemma 1, and Theorem 1 (`main.tex:178-199, 779-791`) -/

omit [∀ x x', Fintype (AR x x')] in
/-- One directed step from `u` to `w` in the augmented auxiliary network `D_f ∪ J`: either a
positive-capacity residual arc in `D_f` or a restructurable arc belonging to `J`. -/
@[expose] def AugStep (y : InterdictionPlan A) (f : Flow (N.interdictedCap y) N.source N.sink)
    (J : Set (Σ u v, AR u v)) (u w : V) : Prop :=
  (∃ r : ResidualHom A u w, 0 < N.residualAuxCap y f r) ∨ (∃ e : AR u w, ⟨u, w, e⟩ ∈ J)

omit [∀ x x', Fintype (AR x x')] in
/-- A nonempty vertex list `v₀, v₁, ..., v_m` whose consecutive pairs are steps of
`N.AugStep y f J`. -/
@[expose] def IsAugWalk (y : InterdictionPlan A) (f : Flow (N.interdictedCap y) N.source N.sink)
    (J : Set (Σ u v, AR u v)) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => N.AugStep y f J u v ∧ IsAugWalk y f J (v :: rest)

omit [∀ x x', Fintype (AR x x')] in
/-- A subset `J` of restructurable arcs completes a vertex-simple `s`-`t` path in `D_f ∪ J`
including arc `a = ⟨i, j, e⟩ ∈ J` when there are walks `s ⇝ i` and `j ⇝ t` in `D_f ∪ J` whose
concatenation across `a` has no repeated vertices. -/
@[expose] def CompletesSimpleSTPath (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink)
    (J : Set (Σ u v, AR u v)) (a : Σ u v, AR u v) : Prop :=
  a ∈ J ∧ ∃ p₁ p₂ : List V,
    (p₁ ++ [a.1, a.2.1] ++ p₂).Nodup ∧
    N.IsAugWalk y f J (p₁ ++ [a.1]) ∧
    N.IsAugWalk y f J (a.2.1 :: p₂) ∧
    (p₁ ++ [a.1]).head? = some N.source ∧
    (a.2.1 :: p₂).getLast? = some N.sink

private def IsRelWalk {α : Type u} (R : α → α → Prop) : List α → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => R u v ∧ IsRelWalk R (v :: rest)

omit [∀ x x', Fintype (AR x x')] in
private theorem isAugWalk_eq_isRelWalk (y : InterdictionPlan A)
    (f : Flow (N.interdictedCap y) N.source N.sink) (J : Set (Σ u v, AR u v)) (l : List V) :
    N.IsAugWalk y f J l = IsRelWalk (N.AugStep y f J) l := by
  induction l with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v tl => simp only [IsAugWalk, IsRelWalk]; rw [ih]

private theorem isRelWalk_mono {α : Type u} {R₁ R₂ : α → α → Prop}
    (hR : ∀ x y, R₁ x y → R₂ x y) {l : List α} (hl : IsRelWalk R₁ l) : IsRelWalk R₂ l := by
  induction l with
  | nil => exact hl.elim
  | cons u rest ih =>
    cases rest with
    | nil => trivial
    | cons v tl => exact ⟨hR u v hl.1, ih hl.2⟩

private theorem isRelWalk_append_singleton {α : Type u} {R : α → α → Prop} {l : List α} {x y : α}
    (hl : IsRelWalk R l) (hlast : l.getLast? = some x) (hxy : R x y) :
    IsRelWalk R (l ++ [y]) := by
  induction l with
  | nil => exact hl.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast; exact ⟨hxy, trivial⟩
    | cons b tl =>
      have hlast' : (b :: tl).getLast? = some x := by simpa using hlast
      exact ⟨hl.1, ih hl.2 hlast'⟩

private theorem isRelWalk_prefix_to_mem {α : Type u} {R : α → α → Prop} {w : List α} {u v : α}
    (hnd : w.Nodup) (hw : IsRelWalk R w) (hhd : w.head? = some u) (hv : v ∈ w) :
    ∃ p : List α, p.Nodup ∧ IsRelWalk R p ∧ p.head? = some u ∧ p.getLast? = some v ∧
      ∀ x ∈ p, x ∈ w := by
  induction w generalizing u with
  | nil => exact hw.elim
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rest with
    | nil =>
      have hva : v = a := List.mem_singleton.1 hv
      subst hva
      exact ⟨[v], List.nodup_singleton v, trivial, rfl, rfl, fun _ hx ↦ hx⟩
    | cons b tl =>
      by_cases hva : v = a
      · subst hva
        exact ⟨[v], List.nodup_singleton v, trivial, rfl, rfl,
          fun _ hx ↦ List.mem_singleton.1 hx ▸ List.mem_cons_self⟩
      · have hv' : v ∈ b :: tl := (List.mem_cons.1 hv).resolve_left hva
        obtain ⟨haNot, hnd'⟩ := List.nodup_cons.1 hnd
        obtain ⟨p, hpnd, hpw, hphd, hplast, hpsub⟩ := ih hnd' hw.2 rfl hv'
        cases p with
        | nil => simp at hphd
        | cons b' p' =>
          simp only [List.head?_cons, Option.some.injEq] at hphd; subst hphd
          refine ⟨a :: b' :: p', List.nodup_cons.2 ⟨fun ha ↦ haNot (hpsub a ha), hpnd⟩,
            ⟨hw.1, hpw⟩, rfl, by simpa using hplast, fun x hx ↦ ?_⟩
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hpsub x hx')

private theorem exists_nodup_isRelWalk_of_reflTransGen {α : Type u} {R : α → α → Prop} {u v : α}
    (h : Relation.ReflTransGen R u v) :
    ∃ w : List α, w.Nodup ∧ IsRelWalk R w ∧ w.head? = some u ∧ w.getLast? = some v := by
  induction h with
  | refl => exact ⟨[u], List.nodup_singleton u, trivial, rfl, rfl⟩
  | @tail x y _ hstep ih =>
    obtain ⟨w, hnd, hw, hhd, hlast⟩ := ih
    by_cases hy : y ∈ w
    · obtain ⟨p, hpnd, hpw, hphd, hplast, -⟩ := isRelWalk_prefix_to_mem hnd hw hhd hy
      exact ⟨p, hpnd, hpw, hphd, hplast⟩
    · have hwne : w ≠ [] := fun hnil ↦ by simp [hnil] at hhd
      refine ⟨w ++ [y], List.nodup_append.2 ⟨hnd, List.nodup_singleton y,
        fun z hz z' hz' hzz' ↦ hy (List.mem_singleton.1 hz' ▸ hzz' ▸ hz)⟩,
        isRelWalk_append_singleton hw hlast hstep,
        by rw [List.head?_append_of_ne_nil _ hwne, hhd], by simp⟩

private theorem isRelWalk_mem_of_closed {α : Type u} {R : α → α → Prop} {S : Set α}
    {w : List α} {s : α} (hw : IsRelWalk R w) (hhd : w.head? = some s) (hs : s ∈ S)
    (hclosed : ∀ x y, x ∈ S → R x y → y ∈ S) : ∀ x ∈ w, x ∈ S := by
  induction w generalizing s with
  | nil => exact hw.elim
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rest with
    | nil => intro x hx; exact List.mem_singleton.1 hx ▸ hs
    | cons b tl =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact hs
      · exact ih hw.2 rfl (hclosed a b hs hw.1) x hx'

private theorem exists_last_crossing {α : Type u} {R : α → α → Prop} {U : Set α}
    {w : List α} {t : α} (hnd : w.Nodup) (hw : IsRelWalk R w) (hlast : w.getLast? = some t)
    (ht : t ∉ U) (hex : ∃ x ∈ w, x ∈ U) :
    ∃ (u v : α) (p₂ : List α), u ∈ U ∧ R u v ∧ (∀ x ∈ v :: p₂, x ∉ U) ∧
      (v :: p₂).Nodup ∧ IsRelWalk R (v :: p₂) ∧ (v :: p₂).getLast? = some t := by
  induction w with
  | nil => exact hw.elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      obtain ⟨x, hx, hxU⟩ := hex
      exact absurd (List.mem_singleton.1 hx ▸ hxU) ht
    | cons b tl =>
      have hlast' : (b :: tl).getLast? = some t := by simpa using hlast
      have hnd' : (b :: tl).Nodup := (List.nodup_cons.1 hnd).2
      by_cases hrest : ∃ x ∈ b :: tl, x ∈ U
      · exact ih hnd' hw.2 hlast' hrest
      · have haU : a ∈ U := by
          obtain ⟨x, hx, hxU⟩ := hex
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hxU
          · exact False.elim (hrest ⟨x, hx', hxU⟩)
        exact ⟨a, b, tl, haU, hw.1, fun x hx hxU ↦ hrest ⟨x, hx, hxU⟩, hnd', hw.2, hlast'⟩

private theorem isRelWalk_to_reflTransGen {α : Type u} {R : α → α → Prop} {w : List α} {u v : α}
    (hw : IsRelWalk R w) (hhd : w.head? = some u) (hlast : w.getLast? = some v) :
    Relation.ReflTransGen R u v := by
  induction w generalizing u with
  | nil => exact hw.elim
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast; exact .refl
    | cons b tl =>
      exact Relation.ReflTransGen.head hw.1 (ih hw.2 rfl (by simpa using hlast))

/-- Theorem 1 Part 2 (`main.tex:192-199`): if every restructurable arc in `I` satisfies Condition 1,
2, or 3 of Lemma 1, and for every Condition-3 arc `a ∈ I` no subset `J ⊆ I` completes a simple
`s`-`t` path in `D_f ∪ J` including `a`, then any restructuring plan `z` supported on `I`
preserves the maximum flow value. -/
theorem maxFlowVal_eq_of_no_completing_subset (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) {I : Set (Σ u v, AR u v)}
    (hI : ∀ a ∈ I, a.1 ∉ N.residualSourceSet y f ∨
      (a.1 ∈ N.residualSourceSet y f ∧ a.2.1 ∈ N.residualSourceSet y f) ∨
      (a.1 ∈ N.residualSourceSet y f ∧ a.2.1 ∉ N.residualSourceSet y f ∧
        ¬ PositiveReachable (N.residualAuxCap y f) a.2.1 N.sink))
    (hnopath : ∀ a ∈ I, a.1 ∈ N.residualSourceSet y f → a.2.1 ∉ N.residualSourceSet y f →
      ¬ PositiveReachable (N.residualAuxCap y f) a.2.1 N.sink →
      ¬ ∃ J ⊆ I, N.CompletesSimpleSTPath y f J a)
    {z : RestructuringPlan AR} (hz : ∀ ⦃i j⦄ (e : AR i j), z e = true → ⟨i, j, e⟩ ∈ I) :
    N.maxFlowVal y z = N.maxFlowVal y noRestructuring := by
  let fz := N.liftInterdictedFlow y z f
  suffices hmax : fz.IsMaximum by
    rw [N.maxFlowVal_eq_of_isMaximum y z hmax, N.liftInterdictedFlow_val,
      N.maxFlowVal_noRestructuring_eq y hf]
  rw [Flow.isMaximum_iff_not_positiveReachable N.source_ne_sink]; intro hreach
  have hrt : Relation.ReflTransGen (N.AugStep y f I) N.source N.sink := by
    rw [positiveReachable_iff_reflTransGen] at hreach
    refine Relation.ReflTransGen.mono (fun u w h ↦ ?_) N.source N.sink hreach
    obtain ⟨r, hr⟩ := h
    rcases N.pos_residualCapacity_liftInterdictedFlow y z f hr with
      ⟨r₀, hpos⟩ | ⟨e', hze', _⟩
    · exact Or.inl ⟨r₀, hpos⟩
    · exact Or.inr ⟨e', hz e' hze'⟩
  obtain ⟨w, hwnd, hwwalk, hwhd, hwlast⟩ := exists_nodup_isRelWalk_of_reflTransGen hrt
  have hsMemW : N.source ∈ w := List.mem_of_head? hwhd
  obtain ⟨u, v, p₂, huU, huvStep, hp₂notU, hp₂nd, hp₂walk, hp₂last⟩ :=
    exists_last_crossing hwnd hwwalk hwlast (N.sink_notMem_residualSourceSet_of_isMaximum y hf)
      ⟨N.source, hsMemW, N.source_mem_residualSourceSet y f⟩
  have hvNotU : v ∉ N.residualSourceSet y f := hp₂notU v List.mem_cons_self
  have heI : ∃ e : AR u v, (⟨u, v, e⟩ : Σ x y, AR x y) ∈ I := by
    rcases huvStep with ⟨r₀, hpos⟩ | ⟨e, he⟩
    · exact False.elim (hvNotU (huU.trans (.single r₀ hpos)))
    · exact ⟨e, he⟩
  obtain ⟨e, hemem⟩ := heI
  have hcond3 : ¬ PositiveReachable (N.residualAuxCap y f) v N.sink := by
    rcases hI ⟨u, v, e⟩ hemem with h1 | ⟨_, hvU⟩ | ⟨_, _, hvnt⟩
    · exact absurd huU h1
    · exact absurd hvU hvNotU
    · exact hvnt
  have hrtU : Relation.ReflTransGen
      (fun x x' ↦ ∃ r : ResidualHom A x x', 0 < N.residualAuxCap y f r) N.source u :=
    positiveReachable_iff_reflTransGen.1 huU
  obtain ⟨q, hqnd, hqwalk, hqhd, hqlast⟩ := exists_nodup_isRelWalk_of_reflTransGen hrtU
  have hqAllU : ∀ x ∈ q, x ∈ N.residualSourceSet y f :=
    isRelWalk_mem_of_closed hqwalk hqhd (N.source_mem_residualSourceSet y f)
      fun _ _ hx ⟨r₀, hpos⟩ ↦ hx.trans (.single r₀ hpos)
  have hqne : q ≠ [] := fun hnil ↦ by simp [hnil] at hqhd
  let p₁ : List V := q.dropLast
  have hqEq : p₁ ++ [u] = q := by
    have hlastEq : q.getLast hqne = u :=
      Option.some.inj ((List.getLast?_eq_some_getLast hqne).symm.trans hqlast)
    simpa [p₁, hlastEq] using List.dropLast_append_getLast hqne
  have hcatEq : p₁ ++ [u, v] ++ p₂ = q ++ (v :: p₂) := by
    simp [← hqEq, List.append_assoc]
  have hcatNd : (p₁ ++ [u, v] ++ p₂).Nodup := by
    rw [hcatEq]
    exact List.nodup_append.2 ⟨hqnd, hp₂nd, fun x hxq y hyp₂ hxy ↦
      hp₂notU y hyp₂ (hxy ▸ hqAllU x hxq)⟩
  have hqAug : N.IsAugWalk y f I (p₁ ++ [u]) := by
    rw [hqEq, N.isAugWalk_eq_isRelWalk]
    exact isRelWalk_mono (fun _ _ h ↦ Or.inl h) hqwalk
  have hp₂Aug : N.IsAugWalk y f I (v :: p₂) := by
    rw [N.isAugWalk_eq_isRelWalk]; exact hp₂walk
  exact hnopath ⟨u, v, e⟩ hemem huU hvNotU hcond3
    ⟨I, Set.Subset.rfl, hemem, p₁, p₂, hcatNd, hqAug, hp₂Aug, hqEq.symm ▸ hqhd, hp₂last⟩

/-- Optimal-response corollary for Theorem 1 Part 2 (`main.tex:192-199`). -/
theorem optResponseVal_eq_of_no_completing_subset
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) {I : Set (Σ u v, AR u v)}
    (hI : ∀ a ∈ I, a.1 ∉ N.residualSourceSet y f ∨
      (a.1 ∈ N.residualSourceSet y f ∧ a.2.1 ∈ N.residualSourceSet y f) ∨
      (a.1 ∈ N.residualSourceSet y f ∧ a.2.1 ∉ N.residualSourceSet y f ∧
        ¬ PositiveReachable (N.residualAuxCap y f) a.2.1 N.sink))
    (hnopath : ∀ a ∈ I, a.1 ∈ N.residualSourceSet y f → a.2.1 ∉ N.residualSourceSet y f →
      ¬ PositiveReachable (N.residualAuxCap y f) a.2.1 N.sink →
      ¬ ∃ J ⊆ I, N.CompletesSimpleSTPath y f J a)
    (hZne : (Z y).Nonempty) (hZ : ∀ z ∈ Z y, ∀ ⦃i j⦄ (e : AR i j), z e = true → ⟨i, j, e⟩ ∈ I) :
    N.optResponseVal Z y = N.maxFlowVal y noRestructuring := by
  obtain ⟨z, hz, -, hzeq⟩ := N.exists_isMaxOn_optResponse hZne
  rw [← hzeq]; exact N.maxFlowVal_eq_of_no_completing_subset y hf hI hnopath (hZ z hz)

/-- Sharpness of Theorem 1 Part 2: whenever a subset `J` of positive-capacity restructurable arcs
completes a simple `s`-`t` path in `D_f ∪ J`, any plan `z` activating `J` strictly increases the
maximum flow value. -/
theorem maxFlowVal_noRestructuring_lt_of_completesSimpleSTPath (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {J : Set (Σ u v, AR u v)} {a : Σ u v, AR u v}
    (hpath : N.CompletesSimpleSTPath y f J a) {z : RestructuringPlan AR}
    (hzJ : ∀ b ∈ J, z b.2.2 = true ∧ 0 < N.restCap b.2.2) :
    N.maxFlowVal y noRestructuring < N.maxFlowVal y z := by
  obtain ⟨haJ, p₁, p₂, -, hp₁, hp₂, hp₁hd, hp₂last⟩ := hpath
  let fz := N.liftInterdictedFlow y z f
  have hstep : ∀ u w, N.AugStep y f J u w →
      ∃ r : ResidualHom (CombinedHom A AR) u w,
        0 < residualCapacity 0 (N.effectiveCap y z) fz.toFun r := by
    rintro u w (⟨r₀, hpos⟩ | ⟨e, heJ⟩)
    · exact ⟨liftResidualArrow (AR := AR) r₀,
        (N.residualCapacity_liftResidualArrow y z f r₀).symm ▸ hpos⟩
    · obtain ⟨hze, hcap⟩ := hzJ ⟨u, w, e⟩ heJ
      refine ⟨Sum.inl (Sum.inr e), ?_⟩
      simpa [fz, residualCapacity_inl, effectiveCap_inr, hze] using hcap
  rw [N.isAugWalk_eq_isRelWalk] at hp₁ hp₂
  have hr₁ : PositiveReachable (residualCapacity 0 (N.effectiveCap y z) fz.toFun) N.source a.1 :=
    positiveReachable_iff_reflTransGen.2
      (Relation.ReflTransGen.mono hstep N.source a.1
        (isRelWalk_to_reflTransGen hp₁ hp₁hd (by simp)))
  have hr₂ : PositiveReachable (residualCapacity 0 (N.effectiveCap y z) fz.toFun) a.2.1 N.sink :=
    positiveReachable_iff_reflTransGen.2
      (Relation.ReflTransGen.mono hstep a.2.1 N.sink (isRelWalk_to_reflTransGen hp₂ rfl hp₂last))
  obtain ⟨rMid, hrMid⟩ := hstep a.1 a.2.1 (Or.inr ⟨a.2.2, haJ⟩)
  have hreach : PositiveReachable (residualCapacity 0 (N.effectiveCap y z) fz.toFun)
      N.source N.sink := (hr₁.trans (.single rMid hrMid)).trans hr₂
  obtain ⟨g, hlt⟩ := fz.toBoundedFlow.exists_val_lt_of_positiveReachable N.source_ne_sink hreach
  have hvalEq : N.maxFlowVal y noRestructuring = fz.val := by
    rw [N.maxFlowVal_noRestructuring_eq y hf, N.liftInterdictedFlow_val]
  let gFlow : Flow (N.effectiveCap y z) N.source N.sink :=
    { toFun := g.toFun, mem_Icc := g.mem_Icc, conserve := g.conserve,
      excessAt_sink_nonneg := by
        have hfv : 0 ≤ fz.val := fz.val_nonneg
        have hgval : fz.val < g.val := hlt
        linarith [g.val_def] }
  exact lt_of_lt_of_le (hvalEq ▸ hlt) (N.flow_val_le_maxFlowVal y z gFlow)

/-- Theorem 1 Part 1 (`main.tex:192-196`): if every allowed restructurable arc in `I` either starts
outside `U` or has both endpoints in `U`, then any restructuring plan `z` supported on `I`
preserves the maximum flow value. -/
theorem maxFlowVal_eq_of_sinkside_or_sourceside (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) {I : Set (Σ u v, AR u v)}
    (hI : ∀ a ∈ I, a.1 ∉ N.residualSourceSet y f ∨
      (a.1 ∈ N.residualSourceSet y f ∧ a.2.1 ∈ N.residualSourceSet y f))
    {z : RestructuringPlan AR} (hz : ∀ ⦃i j⦄ (e : AR i j), z e = true → ⟨i, j, e⟩ ∈ I) :
    N.maxFlowVal y z = N.maxFlowVal y noRestructuring :=
  N.maxFlowVal_eq_of_no_completing_subset y hf
    (fun a ha ↦ (hI a ha).elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
    (fun a ha ha1 ha2 _ _ ↦ (hI a ha).elim (absurd ha1) fun h ↦ absurd h.2 ha2) hz

/-- Optimal-response corollary for Theorem 1 Part 1 (`main.tex:192-196`). -/
theorem optResponseVal_eq_of_sinkside_or_sourceside
    {Z : InterdictionPlan A → Set (RestructuringPlan AR)} (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum) {I : Set (Σ u v, AR u v)}
    (hI : ∀ a ∈ I, a.1 ∉ N.residualSourceSet y f ∨
      (a.1 ∈ N.residualSourceSet y f ∧ a.2.1 ∈ N.residualSourceSet y f))
    (hZne : (Z y).Nonempty) (hZ : ∀ z ∈ Z y, ∀ ⦃i j⦄ (e : AR i j), z e = true → ⟨i, j, e⟩ ∈ I) :
    N.optResponseVal Z y = N.maxFlowVal y noRestructuring := by
  obtain ⟨z, hz, -, hzeq⟩ := N.exists_isMaxOn_optResponse hZne
  rw [← hzeq]; exact N.maxFlowVal_eq_of_sinkside_or_sourceside y hf hI (hZ z hz)

/-- Lemma 1 Condition 1 (`main.tex:182`): restructuring a single arc `(i, j)` whose tail `i` lies
outside `U` preserves the maximum flow value. -/
theorem maxFlowVal_singleArc_eq_of_sinkside (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {i j : V} (e : AR i j) (hi : i ∉ N.residualSourceSet y f) :
    N.maxFlowVal y (singleArcPlan e) = N.maxFlowVal y noRestructuring :=
  N.maxFlowVal_eq_of_sinkside_or_sourceside y hf (I := {⟨i, j, e⟩})
    (by rintro _ rfl; exact Or.inl hi) fun _ _ _ he' ↦
      Set.mem_singleton_iff.2 ((singleArcPlan_eq_true_iff e).1 he')

/-- Lemma 1 Condition 2 (`main.tex:183`): restructuring a single arc `(i, j)` with both endpoints
`i, j ∈ U` preserves the maximum flow value. -/
theorem maxFlowVal_singleArc_eq_of_sourceside (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {i j : V} (e : AR i j) (hi : i ∈ N.residualSourceSet y f) (hj : j ∈ N.residualSourceSet y f) :
    N.maxFlowVal y (singleArcPlan e) = N.maxFlowVal y noRestructuring :=
  N.maxFlowVal_eq_of_sinkside_or_sourceside y hf (I := {⟨i, j, e⟩})
    (by rintro _ rfl; exact Or.inr ⟨hi, hj⟩) fun _ _ _ he' ↦
      Set.mem_singleton_iff.2 ((singleArcPlan_eq_true_iff e).1 he')

/-- Lemma 1 Condition 3 (`main.tex:184`): restructuring a single cross-cut arc `(i, j)` with
`i ∈ U`, `j ∉ U`, and no positive path from `j` to `N.sink` in `D_f` preserves the maximum flow
value. -/
theorem maxFlowVal_singleArc_eq_of_crosscut (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {i j : V} (e : AR i j) (hi : i ∈ N.residualSourceSet y f) (hj : j ∉ N.residualSourceSet y f)
    (hjt : ¬ PositiveReachable (N.residualAuxCap y f) j N.sink) :
    N.maxFlowVal y (singleArcPlan e) = N.maxFlowVal y noRestructuring := by
  refine N.maxFlowVal_eq_of_no_completing_subset y hf (I := {⟨i, j, e⟩})
    (by rintro _ rfl; exact Or.inr (Or.inr ⟨hi, hj, hjt⟩)) ?_ fun _ _ _ he' ↦
      Set.mem_singleton_iff.2 ((singleArcPlan_eq_true_iff e).1 he')
  rintro _ rfl - - - ⟨J, hJI, -, p₁, p₂, hnd, -, hp₂, -, hp₂last⟩
  rw [N.isAugWalk_eq_isRelWalk] at hp₂
  have hstep2 : ∀ {w : List V} {u : V}, IsRelWalk (N.AugStep y f J) w →
      w.head? = some u → w.getLast? = some N.sink → (∀ x ∈ w, x ≠ i) →
      PositiveReachable (N.residualAuxCap y f) u N.sink := by
    intro w
    induction w with
    | nil => intro _ hw; exact hw.elim
    | cons a rest ih =>
      intro u hw hhd hlast hnoi
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
        exact .refl _ _
      | cons b tl =>
        have ha_ne : a ≠ i := hnoi a List.mem_cons_self
        have hr₀ : ∃ r : ResidualHom A a b, 0 < N.residualAuxCap y f r := by
          rcases hw.1 with h | ⟨e', he'J⟩
          · exact h
          · exact absurd (congrArg Sigma.fst (Set.mem_singleton_iff.1 (hJI he'J))) ha_ne
        obtain ⟨r₀, hpos⟩ := hr₀
        exact (PositiveReachable.single r₀ hpos).trans
          (ih hw.2 rfl (by simpa using hlast) fun x hx ↦ hnoi x (List.mem_cons_of_mem a hx))
  have hnoi : ∀ x ∈ j :: p₂, x ≠ i := by
    intro x hx hxi
    have hnd' : ((p₁ ++ [i]) ++ (j :: p₂)).Nodup := by simpa [List.append_assoc] using hnd
    exact (List.nodup_append.1 hnd').2.2 i (by simp) x hx hxi.symm
  exact hjt (hstep2 hp₂ rfl hp₂last hnoi)

/-- Converse of Lemma 1 (`main.tex:186, 201, 790`): if a positive-capacity restructurable arc
`(i, j)` satisfies `i ∈ U` and `j` can reach `N.sink` in `D_f` (so none of Conditions 1–3 hold),
then restructuring `(i, j)` strictly increases the maximum flow value. -/
theorem maxFlowVal_noRestructuring_lt_singleArc (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {i j : V} (e : AR i j) (hpos : 0 < N.restCap e)
    (hi : i ∈ N.residualSourceSet y f)
    (hjt : PositiveReachable (N.residualAuxCap y f) j N.sink) :
    N.maxFlowVal y noRestructuring < N.maxFlowVal y (singleArcPlan e) := by
  let fz := N.liftInterdictedFlow y (singleArcPlan e) f
  have hr1 : PositiveReachable (residualCapacity 0 (N.effectiveCap y (singleArcPlan e)) fz.toFun)
      N.source i := N.positiveReachable_liftInterdictedFlow_of_residualAuxCap y _ f hi
  have hr2 : PositiveReachable (residualCapacity 0 (N.effectiveCap y (singleArcPlan e)) fz.toFun)
      j N.sink := N.positiveReachable_liftInterdictedFlow_of_residualAuxCap y _ f hjt
  have hmid : PositiveReachable (residualCapacity 0 (N.effectiveCap y (singleArcPlan e)) fz.toFun)
      i j := .single (Sum.inl (Sum.inr e)) (by simpa [fz] using hpos)
  have hreach := (hr1.trans hmid).trans hr2
  obtain ⟨g, hlt⟩ := fz.toBoundedFlow.exists_val_lt_of_positiveReachable N.source_ne_sink hreach
  have hvalEq : N.maxFlowVal y noRestructuring = fz.val := by
    rw [N.maxFlowVal_noRestructuring_eq y hf, N.liftInterdictedFlow_val]
  let gFlow : Flow (N.effectiveCap y (singleArcPlan e)) N.source N.sink :=
    { toFun := g.toFun, mem_Icc := g.mem_Icc, conserve := g.conserve,
      excessAt_sink_nonneg := by
        have hfv : 0 ≤ fz.val := fz.val_nonneg
        have hgval : fz.val < g.val := hlt
        linarith [g.val_def] }
  exact lt_of_lt_of_le (hvalEq ▸ hlt) (N.flow_val_le_maxFlowVal y (singleArcPlan e) gFlow)

/-- Full bi-directional Lemma 1 (`main.tex:178-187, 779-791`): for a positive-capacity
restructurable arc `(i, j)` (`0 < N.restCap e`), restructuring `(i, j)` leaves the maximum flow
value unchanged if and only if `(i, j)` satisfies Condition 1 (`i ∉ U`), Condition 2
(`i ∈ U ∧ j ∈ U`), or Condition 3 (`i ∈ U ∧ j ∉ U ∧ ¬ PositiveReachable D_f j t`). -/
theorem maxFlowVal_singleArc_eq_iff (y : InterdictionPlan A)
    {f : Flow (N.interdictedCap y) N.source N.sink} (hf : f.IsMaximum)
    {i j : V} (e : AR i j) (hpos : 0 < N.restCap e) :
    N.maxFlowVal y (singleArcPlan e) = N.maxFlowVal y noRestructuring ↔
      i ∉ N.residualSourceSet y f ∨
      (i ∈ N.residualSourceSet y f ∧ j ∈ N.residualSourceSet y f) ∨
      (i ∈ N.residualSourceSet y f ∧ j ∉ N.residualSourceSet y f ∧
        ¬ PositiveReachable (N.residualAuxCap y f) j N.sink) := by
  constructor
  · intro heq
    by_cases hi : i ∈ N.residualSourceSet y f
    · by_cases hj : j ∈ N.residualSourceSet y f
      · exact Or.inr (Or.inl ⟨hi, hj⟩)
      · refine Or.inr (Or.inr ⟨hi, hj, fun hjt ↦ ?_⟩)
        exact ne_of_gt (N.maxFlowVal_noRestructuring_lt_singleArc y hf e hpos hi hjt) heq
    · exact Or.inl hi
  · rintro (hi | ⟨hi, hj⟩ | ⟨hi, hj, hjt⟩)
    · exact N.maxFlowVal_singleArc_eq_of_sinkside y hf e hi
    · exact N.maxFlowVal_singleArc_eq_of_sourceside y hf e hi hj
    · exact N.maxFlowVal_singleArc_eq_of_crosscut y hf e hi hj hjt

end CombinedResidualBridge
end RestructuringNetwork

/-! ### Explicit finite network witness (Section 2.2, Figure 2, `main.tex:136-175`) -/

private abbrev BoolHom {V : Type*} (cond : V → V → Bool) (u v : V) : Type :=
  { _u : Unit // cond u v = true }

private theorem sum_boolHom {V : Type*} (cond : V → V → Bool) (u v : V)
    (g : BoolHom cond u v → ℝ) :
    (∑ e : BoolHom cond u v, g e) = if h : cond u v = true then g ⟨(), h⟩ else 0 := by
  split_ifs with h
  · have : Unique (BoolHom cond u v) := ⟨⟨⟨(), h⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩; exact Fintype.sum_unique g
  · have : IsEmpty (BoolHom cond u v) := ⟨fun e ↦ h e.2⟩; exact Fintype.sum_empty g

@[simp] private theorem card_boolHom {V : Type*} (cond : V → V → Bool) (u v : V) :
    Fintype.card (BoolHom cond u v) = if cond u v = true then 1 else 0 := by
  by_cases h : cond u v = true
  · have : Unique (BoolHom cond u v) := ⟨⟨⟨(), h⟩⟩, fun ⟨(), _⟩ ↦ rfl⟩; simp [h]
  · have : IsEmpty (BoolHom cond u v) := ⟨fun e ↦ h e.2⟩; simp [h]

/-! ### Counterintuitive flow-increase and MFNIP suboptimality witness (`main.tex:136-175`) -/

section FlowIncreaseExample

private def isOrig4 (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 3) || (u == 0 && v == 2) || (u == 2 && v == 3)
private def isRest4 (u v : Fin 4) : Bool := u == 1 && v == 2
private abbrev Orig4 := BoolHom isOrig4
private abbrev Rest4 := BoolHom isRest4

private theorem isOrig4_cases {u v : Fin 4} (h : isOrig4 u v = true) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  revert h; fin_cases u <;> fin_cases v <;> decide
private theorem isRest4_cases {u v : Fin 4} (h : isRest4 u v = true) : u = 1 ∧ v = 2 := by
  revert h; fin_cases u <;> fin_cases v <;> decide

private def origCap4Val (u v : Fin 4) : ℝ :=
  if u == 0 && v == 1 then 5 else if u == 1 && v == 3 then 4
  else if u == 0 && v == 2 then 2 else if u == 2 && v == 3 then 7 else 0

private def net4 : RestructuringNetwork (Fin 4) Orig4 Rest4 where
  origCap u v _ := origCap4Val u v
  restCap _ _ _ := 5
  origCap_nonneg u v e := by
    rcases isOrig4_cases e.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [origCap4Val]
  restCap_nonneg _ _ _ := by norm_num
  source := 0; sink := 3; source_ne_sink := by decide
@[simp] private theorem net4_origCap {u v : Fin 4} (e : Orig4 u v) :
    net4.origCap e = origCap4Val u v := rfl
@[simp] private theorem net4_restCap {u v : Fin 4} (e : Rest4 u v) : net4.restCap e = 5 := rfl
@[simp] private theorem net4_source : net4.source = 0 := rfl
@[simp] private theorem net4_sink : net4.sink = 3 := rfl
private def yMfnip4 : InterdictionPlan Orig4 := fun u v _ ↦ u == 1 && v == 3
private def yBilevel4 : InterdictionPlan Orig4 := fun u v _ ↦ u == 0 && v == 2
private def Y4 : Set (InterdictionPlan Orig4) := {noInterdiction, yMfnip4, yBilevel4}
@[simp] private theorem yMfnip4_apply {u v : Fin 4} (e : Orig4 u v) :
    yMfnip4 e = (u == 1 && v == 3) := rfl
@[simp] private theorem yBilevel4_apply {u v : Fin 4} (e : Orig4 u v) :
    yBilevel4 e = (u == 0 && v == 2) := rfl
private def Z4 (y : InterdictionPlan Orig4) : Set (RestructuringPlan Rest4) :=
  {z | ∀ e : Rest4 1 2, z e = true → y (⟨(), by decide⟩ : Orig4 1 3) = true}

private theorem monotonic_Y4_Z4 : IsMonotonicRestructuring Y4 Z4 := by
  rw [isMonotonicRestructuring_iff]
  exact fun _ _ _ hz _ hle e hze' ↦ hz e (Bool.eq_true_of_true_le (hze' ▸ hle e))

private abbrev ValidFlow4 (y : InterdictionPlan Orig4) (z : RestructuringPlan Rest4)
    (f01 f13 f02 f23 f12 : ℝ) : Prop :=
  0 ≤ f01 ∧ f01 ≤ 5 * (1 - indicator (y (⟨(), by decide⟩ : Orig4 0 1))) ∧
    0 ≤ f13 ∧ f13 ≤ 4 * (1 - indicator (y (⟨(), by decide⟩ : Orig4 1 3))) ∧
    0 ≤ f02 ∧ f02 ≤ 2 * (1 - indicator (y (⟨(), by decide⟩ : Orig4 0 2))) ∧
    0 ≤ f23 ∧ f23 ≤ 7 * (1 - indicator (y (⟨(), by decide⟩ : Orig4 2 3))) ∧
    0 ≤ f12 ∧ f12 ≤ 5 * indicator (z (⟨(), by decide⟩ : Rest4 1 2))

private def mkFlow4 (y : InterdictionPlan Orig4) (z : RestructuringPlan Rest4)
    (f01 f13 f02 f23 f12 : ℝ) (hIcc : ValidFlow4 y z f01 f13 f02 f23 f12)
    (h1 : f01 = f13 + f12) (h2 : f02 + f12 = f23) :
    Flow (net4.effectiveCap y z) net4.source net4.sink where
  toFun u v e := match e with
    | Sum.inl _ =>
      if u == 0 && v == 1 then f01 else if u == 1 && v == 3 then f13
      else if u == 0 && v == 2 then f02 else if u == 2 && v == 3 then f23 else 0
    | Sum.inr _ => if u == 1 && v == 2 then f12 else 0
  mem_Icc := by
    rcases hIcc with ⟨h01a, h01b, h13a, h13b, h02a, h02b, h23a, h23b, h12a, h12b⟩
    refine ⟨fun u v e ↦ ?_, fun u v e ↦ ?_⟩ <;> rcases e with ⟨⟨⟩, h⟩ | ⟨⟨⟩, h⟩
    · rcases isOrig4_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · rcases isRest4_cases h with ⟨rfl, rfl⟩; simp_all
    · rcases isOrig4_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp_all [origCap4Val]
    · rcases isRest4_cases h with ⟨rfl, rfl⟩; simp_all
  conserve v _ _ := by
    simp only [excessAt_def, Fintype.sum_sum_type, sum_boolHom]
    fin_cases v <;> simp_all [Fin.sum_univ_four, isOrig4, isRest4]; linarith
  excessAt_sink_nonneg := by
    have h3 : 0 ≤ f13 + f23 := add_nonneg hIcc.2.2.1 hIcc.2.2.2.2.2.2.1
    simp only [excessAt_def, Fintype.sum_sum_type, sum_boolHom]
    simp [Fin.sum_univ_four, isOrig4, isRest4, h3]

private theorem maxFlowVal_net4_eq (y : InterdictionPlan Orig4) (z : RestructuringPlan Rest4)
    (S : Finset (Fin 4)) (f01 f13 f02 f23 f12 c : ℝ)
    (hcut : arrowSum (net4.effectiveCap y z) S Sᶜ = c := by
      rw [arrowSum_eq_sum_ite]; try rw [noInterdiction_def]
      try rw [noRestructuring_def]
      simp [Fintype.sum_sum_type, Fin.sum_univ_four, origCap4Val, isOrig4, isRest4]; try norm_num)
    (hIcc : ValidFlow4 y z f01 f13 f02 f23 f12 := by
      rw [ValidFlow4]; try rw [noInterdiction_def]
      try rw [noRestructuring_def]
      simp; try norm_num)
    (hs : (0 : Fin 4) ∈ S := by decide) (ht : (3 : Fin 4) ∉ S := by decide)
    (h1 : f01 = f13 + f12 := by norm_num) (h2 : f02 + f12 = f23 := by norm_num)
    (hc : f13 + f23 = c := by norm_num) : net4.maxFlowVal y z = c := by
  refine le_antisymm ((net4.maxFlowVal_le_cut y z hs ht).trans_eq hcut) ?_
  let f := mkFlow4 y z f01 f13 f02 f23 f12 hIcc h1 h2
  have hval : f.val = c := by
    rw [BoundedFlow.val_def]; simp only [excessAt_def, Fintype.sum_sum_type, sum_boolHom]
    simpa [Fin.sum_univ_four, f, mkFlow4, isOrig4, isRest4] using hc
  exact hval ▸ net4.flow_val_le_maxFlowVal y z f

private theorem mf4_00 : net4.maxFlowVal noInterdiction noRestructuring = 6 :=
  maxFlowVal_net4_eq _ _ {0, 1} 4 4 2 2 0 6
private theorem mf4_m0 : net4.maxFlowVal yMfnip4 noRestructuring = 2 :=
  maxFlowVal_net4_eq _ _ {0, 1} 0 0 2 2 0 2
private theorem mf4_m1 : net4.maxFlowVal yMfnip4 (fun _ _ _ ↦ true) = 7 :=
  maxFlowVal_net4_eq _ _ {0, 1, 2} 5 0 2 7 5 7
private theorem mf4_b0 : net4.maxFlowVal yBilevel4 noRestructuring = 4 :=
  maxFlowVal_net4_eq _ _ {0, 1} 4 4 0 0 0 4

private theorem eq_noRestructuring_of_Z4 {y : InterdictionPlan Orig4}
    (hy : y (⟨(), by decide⟩ : Orig4 1 3) = false) {z : RestructuringPlan Rest4} (hz : z ∈ Z4 y) :
    z = noRestructuring := by
  rw [noRestructuring_def]; ext u v ⟨⟨⟩, he⟩; rcases isRest4_cases he with ⟨rfl, rfl⟩
  cases hze : z ⟨(), he⟩; · rfl
  · exact absurd (hz ⟨(), he⟩ hze) (by simp [hy])

private theorem optResp_of_false4 {y : InterdictionPlan Orig4}
    (hy : y (⟨(), by decide⟩ : Orig4 1 3) = false) :
    net4.optResponseVal Z4 y = net4.maxFlowVal y noRestructuring := by
  have hmem : noRestructuring ∈ Z4 y := by simp [Z4, noRestructuring_def]
  refine le_antisymm (net4.optResponseVal_le ⟨_, hmem⟩ fun z hz ↦ ?_)
    (net4.maxFlowVal_le_optResponseVal hmem)
  rw [eq_noRestructuring_of_Z4 hy hz]

private theorem optResponseVal_yMfnip4 : net4.optResponseVal Z4 yMfnip4 = 7 := by
  have hmem : (fun _ _ _ ↦ true : RestructuringPlan Rest4) ∈ Z4 yMfnip4 := by simp [Z4]
  refine le_antisymm (net4.optResponseVal_le ⟨_, hmem⟩ fun z _ ↦ ?_)
    (mf4_m1 ▸ net4.maxFlowVal_le_optResponseVal hmem)
  exact (net4.maxFlowVal_mono_restructuring yMfnip4 (fun _ _ _ ↦ Bool.le_true _)).trans_eq mf4_m1

private theorem mfnipOptVal_Y4 : net4.mfnipOptVal Y4 = 2 := by
  have hy : yMfnip4 ∈ Y4 := Or.inr (Or.inl rfl)
  refine le_antisymm ?_ (by
    rw [net4.mfnipOptVal_eq_sInf]; refine le_csInf (Set.Nonempty.image _ ⟨yMfnip4, hy⟩) ?_
    rintro _ ⟨y, rfl | rfl | rfl, rfl⟩ <;> dsimp only
    · rw [mf4_00]; norm_num
    · rw [mf4_m0]
    · rw [mf4_b0]; norm_num)
  simpa [RestructuringNetwork.mfnipOptVal_def, RestructuringNetwork.optResponseVal_def, mf4_m0]
    using net4.bilevelOptVal_le (Z := fun _ ↦ {noRestructuring}) hy

private theorem bilevelOptVal_Y4_Z4 : net4.bilevelOptVal Y4 Z4 = 4 := by
  have hb : net4.optResponseVal Z4 yBilevel4 = 4 := (optResp_of_false4 (by decide)).trans mf4_b0
  refine (net4.bilevelOptVal_eq_of_isMinOn (Z := Z4) (Or.inr (Or.inr rfl)) ?_).trans hb
  rintro y (rfl | rfl | rfl)
  · change net4.optResponseVal Z4 yBilevel4 ≤ net4.optResponseVal Z4 noInterdiction
    rw [hb, optResp_of_false4 (by simp), mf4_00]; norm_num
  · change net4.optResponseVal Z4 yBilevel4 ≤ net4.optResponseVal Z4 yMfnip4
    rw [hb, optResponseVal_yMfnip4]; norm_num
  · exact le_rfl

/-- Concrete 4-vertex simple DAG `RestructuringNetwork` with monotonic restructuring sets `(Y, Z)`
containing `noInterdiction` where interdicting an MFNIP-optimal plan `y_mfnip ∈ Y` strictly
increases flow over doing nothing and satisfies
`mfnipOptVal Y < bilevelOptVal Y Z < optResponseVal Z y_mfnip`. -/
theorem exists_flowIncrease_and_mfnipSuboptimal :
    ∃ (A AR : Fin 4 → Fin 4 → Type) (_instFA : ∀ u v, Fintype (A u v))
      (_instFAR : ∀ u v, Fintype (AR u v)) (N : RestructuringNetwork (Fin 4) A AR)
      (Y : Set (InterdictionPlan A)) (Z : InterdictionPlan A → Set (RestructuringPlan AR))
      (y_mfnip : InterdictionPlan A),
      IsMonotonicRestructuring Y Z ∧ noInterdiction ∈ Y ∧ y_mfnip ∈ Y ∧
      N.optResponseVal Z noInterdiction = N.maxFlowVal noInterdiction noRestructuring ∧
      N.maxFlowVal noInterdiction noRestructuring < N.optResponseVal Z y_mfnip ∧
      N.maxFlowVal y_mfnip noRestructuring = N.mfnipOptVal Y ∧
      N.mfnipOptVal Y < N.bilevelOptVal Y Z ∧
      N.bilevelOptVal Y Z < N.optResponseVal Z y_mfnip := by
  refine ⟨Orig4, Rest4, inferInstance, inferInstance, net4, Y4, Z4, yMfnip4,
    monotonic_Y4_Z4, Or.inl rfl, Or.inr (Or.inl rfl), optResp_of_false4 (by simp), ?_, ?_, ?_, ?_⟩
  · rw [mf4_00, optResponseVal_yMfnip4]; norm_num
  · rw [mf4_m0, mfnipOptVal_Y4]
  · rw [mfnipOptVal_Y4, bilevelOptVal_Y4_Z4]; norm_num
  · rw [bilevelOptVal_Y4_Z4, optResponseVal_yMfnip4]; norm_num

end FlowIncreaseExample
end Papers.arxiv_2011_07093
