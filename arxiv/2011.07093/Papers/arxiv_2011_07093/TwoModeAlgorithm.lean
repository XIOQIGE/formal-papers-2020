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

public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2011_07093.Algorithm
public import Papers.arxiv_2011_07093.PerPlanMaster
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Algorithm 1 and Theorem 4 for Two-Mode Per-Plan (23) and Rational (25)–(26) Masters

Formalizes Algorithm 1 (`\label{alg:cncg}`, `main.tex:536-553`) and Theorem 4
(`\label{thrm:correct}`, `main.tex:555-562`) directly for `arXiv:2011.07093v4`'s two-mode
per-plan partial-information master Eq. (23) (`\eqref{tlfPEwP}`) and defender subproblem
Eq. (24) (`\eqref{OptResponseSP}`), as well as Section 4.1's compact rational shared-`w`
master Eqs. (25)–(26) (`main.tex:568-578`), under standard Lean axioms.

## Main declarations

- `TwoModeCncgIterate`, `initTwoModeCncgIterate`, `twoModeCncgNextIterate`, `TwoModeCncgTrace`:
  outer-loop state and finite execution traces over two-mode plans `(z^{in}, z^{out})`.
- `ParticipantNetwork.IsPerPlanCncgRun`, `ParticipantNetwork.perPlanCncgRun`,
  `ParticipantNetwork.IsPerPlanCncgRun.duplicate_visit_terminates`,
  `ParticipantNetwork.perPlanCncg_terminates_le_card`,
  `ParticipantNetwork.IsPerPlanCncgRun.eps_optimal`,
  `ParticipantNetwork.IsPerPlanCncgRun.converges_zero_tol`,
  `ParticipantNetwork.perPlanCncgRun_eps_optimal`,
  `ParticipantNetwork.perPlanCncgRun_converges_zero_tol`: Algorithm 1 and Theorem 4 on Eq. (23).
- `ParticipantNetwork.IsRationalCncgRun`, `ParticipantNetwork.rationalCncgRun`,
  `ParticipantNetwork.IsRationalCncgRun.duplicate_visit_terminates`,
  `ParticipantNetwork.rationalCncg_terminates_le_card`,
  `ParticipantNetwork.IsRationalCncgRun.eps_optimal`,
  `ParticipantNetwork.IsRationalCncgRun.converges_zero_tol`,
  `ParticipantNetwork.rationalCncgRun_eps_optimal`,
  `ParticipantNetwork.rationalCncgRun_converges_zero_tol`: Algorithm 1 and Theorem 4 on
  Section 4.1 Eqs. (25)–(26).

## Source correspondence

- Algorithm 1 (`\label{alg:cncg}`, `main.tex:536-553`) & Theorem 4 (`\label{thrm:correct}`,
  `main.tex:555-562`) for Eq. (23): `IsPerPlanCncgRun`, `perPlanCncgRun`,
  `perPlanCncg_terminates_le_card`, `IsPerPlanCncgRun.converges_zero_tol`,
  `perPlanCncgRun_converges_zero_tol`.
- Section 4.1 rational shared-`w` C&CG (`main.tex:568-578`): `IsRationalCncgRun`,
  `rationalCncgRun`, `rationalCncg_terminates_le_card`, `IsRationalCncgRun.converges_zero_tol`,
  `rationalCncgRun_converges_zero_tol`.
-/

public section

namespace Papers.arxiv_2011_07093

open Finset TauCeti

universe u v w

/-! ### `v4` Algorithm 1 and Theorem 4 for two-mode per-plan (23) and rational (25)–(26) masters -/

section TwoModeCncgCore

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}

/-- An outer-loop iterate of Algorithm 1 (`\label{alg:cncg}`, `main.tex:536-553`) over two-mode
defender restructuring plans `(z^{in}, z^{out})`. -/
structure TwoModeCncgIterate (V₀ : Type u) (E₀ : V₀ → V₀ → Type v) (ER₀ : V₀ → V₀ → Type w) where
  /-- Current lower bound `L` (`⊥` representing `-∞` at initialization). -/
  lowerBound : WithBot ℝ
  /-- Current upper bound `U` (`none` representing `+∞` at initialization, `some u` once finite). -/
  upperBound : Option ℝ
  /-- Current incumbent interdiction plan `y*`. -/
  incumbentY : InterdictionPlan (SplitHom E₀)
  /-- Current incumbent two-mode restructuring plan `z* = (z^{in,*}, z^{out,*})`. -/
  incumbentZ : TwoModePlan ER₀
  /-- Enumerated list of two-mode restructuring plans included in the master problem. -/
  plans : List (TwoModePlan ER₀)
  /-- The enumerated restructuring plan list is always nonempty. -/
  plans_ne_nil : plans ≠ []

/-- Indexed pool `Fin it.plans.length → TwoModePlan ER₀` of enumerated two-mode plans. -/
@[expose] def TwoModeCncgIterate.planPool (it : TwoModeCncgIterate V₀ E₀ ER₀) :
    Fin it.plans.length → TwoModePlan ER₀ := it.plans.get

/-- The enumerated two-mode plan pool length is always nonzero. -/
instance TwoModeCncgIterate.instNeZeroPlansLength (it : TwoModeCncgIterate V₀ E₀ ER₀) :
    NeZero it.plans.length :=
  ⟨List.length_pos_iff.2 it.plans_ne_nil |>.ne'⟩

/-- Initial two-mode C&CG iterate with `L = ⊥`, `U = none`, `y* = noInterdiction`, and
`z^1 = noTwoModeRestructuring`. -/
@[expose] def initTwoModeCncgIterate : TwoModeCncgIterate V₀ E₀ ER₀ where
  lowerBound := ⊥
  upperBound := none
  incumbentY := noInterdiction
  incumbentZ := noTwoModeRestructuring
  plans := [noTwoModeRestructuring]
  plans_ne_nil := List.cons_ne_nil _ _

/-- Pure state update for Steps 2 and 3 of Algorithm 1 (`main.tex:545-552`) given master decision
`(y, η)` and optimal defender two-mode response `(z, ηHat)`. -/
@[expose] noncomputable def twoModeCncgNextIterate (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (y : InterdictionPlan (SplitHom E₀)) (η : ℝ) (z : TwoModePlan ER₀) (ηHat : ℝ) :
    TwoModeCncgIterate V₀ E₀ ER₀ :=
  let improved : Prop := match it.upperBound with | none => True | some u => ηHat < u
  let _ : Decidable improved := Classical.propDecidable _
  if improved then
    { lowerBound := ↑η, upperBound := some ηHat, incumbentY := y, incumbentZ := z,
      plans := it.plans ++ [z],
      plans_ne_nil := List.append_ne_nil_of_left_ne_nil it.plans_ne_nil [z] }
  else
    { lowerBound := ↑η, upperBound := it.upperBound, incumbentY := it.incumbentY,
      incumbentZ := it.incumbentZ, plans := it.plans ++ [z],
      plans_ne_nil := List.append_ne_nil_of_left_ne_nil it.plans_ne_nil [z] }

@[simp] theorem twoModeCncgNextIterate_plans (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (y : InterdictionPlan (SplitHom E₀)) (η : ℝ) (z : TwoModePlan ER₀) (ηHat : ℝ) :
    (twoModeCncgNextIterate it y η z ηHat).plans = it.plans ++ [z] := by
  dsimp [twoModeCncgNextIterate]; split_ifs <;> rfl

private theorem twoModeCncgNextIterate_none {it : TwoModeCncgIterate V₀ E₀ ER₀}
    (h : it.upperBound = none) (y : InterdictionPlan (SplitHom E₀)) (η : ℝ)
    (z : TwoModePlan ER₀) (ηHat : ℝ) :
    (twoModeCncgNextIterate it y η z ηHat).upperBound = some ηHat ∧
      (twoModeCncgNextIterate it y η z ηHat).incumbentY = y ∧
      (twoModeCncgNextIterate it y η z ηHat).incumbentZ = z := by
  dsimp [twoModeCncgNextIterate]; rw [h]; split_ifs with ht
  · exact ⟨rfl, rfl, rfl⟩
  · exact False.elim (ht trivial)

private theorem twoModeCncgNextIterate_some {it : TwoModeCncgIterate V₀ E₀ ER₀} {u : ℝ}
    (h : it.upperBound = some u) (y : InterdictionPlan (SplitHom E₀)) (η : ℝ)
    (z : TwoModePlan ER₀) (ηHat : ℝ) :
    (ηHat < u ∧ (twoModeCncgNextIterate it y η z ηHat).upperBound = some ηHat ∧
        (twoModeCncgNextIterate it y η z ηHat).incumbentY = y ∧
        (twoModeCncgNextIterate it y η z ηHat).incumbentZ = z) ∨
      (u ≤ ηHat ∧ (twoModeCncgNextIterate it y η z ηHat).upperBound = some u ∧
        (twoModeCncgNextIterate it y η z ηHat).incumbentY = it.incumbentY ∧
        (twoModeCncgNextIterate it y η z ηHat).incumbentZ = it.incumbentZ) := by
  dsimp [twoModeCncgNextIterate]; rw [h]; split_ifs with hlt
  · exact Or.inl ⟨hlt, rfl, rfl, rfl⟩
  · exact Or.inr ⟨le_of_not_gt hlt, rfl, rfl, rfl⟩

/-- Complete execution trace of a finite run of Algorithm 1 on a two-mode master problem. -/
structure TwoModeCncgTrace (V₀ : Type u) (E₀ : V₀ → V₀ → Type v) (ER₀ : V₀ → V₀ → Type w) where
  /-- Number of completed Step 2–3 updates prior to termination. -/
  numUpdates : ℕ
  /-- Outer-loop iterates prior to Step 1 at each pass `0, ..., numUpdates`. -/
  iterates : Fin (numUpdates + 1) → TwoModeCncgIterate V₀ E₀ ER₀
  /-- Optimal master interdiction plans chosen at Step 1. -/
  masterY : Fin (numUpdates + 1) → InterdictionPlan (SplitHom E₀)
  /-- Optimal master objective values computed at Step 1. -/
  masterObj : Fin (numUpdates + 1) → ℝ
  /-- Optimal two-mode defender response plans chosen at Step 2. -/
  responseZ : Fin numUpdates → TwoModePlan ER₀
  /-- Optimal defender response values computed at Step 2. -/
  responseObj : Fin numUpdates → ℝ
  /-- Returned optimal interdiction plan `y*`. -/
  optY : InterdictionPlan (SplitHom E₀)
  /-- Returned optimal two-mode restructuring plan `z*`. -/
  optZ : TwoModePlan ER₀
  /-- Returned objective value `U`. -/
  optVal : ℝ

/-- Total number of outer-loop master solves (`1`-indexed iteration counter at termination). -/
@[expose] def TwoModeCncgTrace.numIterations (tr : TwoModeCncgTrace V₀ E₀ ER₀) : ℕ :=
  tr.numUpdates + 1

private theorem twoModeCncgPrefix_invariants {K : ℕ}
    {iters : Fin (K + 1) → TwoModeCncgIterate V₀ E₀ ER₀}
    {ySeq : Fin K → InterdictionPlan (SplitHom E₀)} {ηSeq : Fin K → ℝ}
    {zSeq : Fin K → TwoModePlan ER₀} {rSeq : Fin K → ℝ}
    (h0 : iters 0 = initTwoModeCncgIterate)
    (hstep : ∀ i : Fin K, iters i.succ =
      twoModeCncgNextIterate (iters i.castSucc) (ySeq i) (ηSeq i) (zSeq i) (rSeq i)) :
    (∀ (i : Fin K) (j : Fin (K + 1)), (i : ℕ) < (j : ℕ) → zSeq i ∈ (iters j).plans) ∧
      (∀ (j : Fin (K + 1)), 0 < (j : ℕ) →
        ∃ u : ℝ, (iters j).upperBound = some u ∧
          (∀ i : Fin K, (i : ℕ) < (j : ℕ) → u ≤ rSeq i) ∧
          ∃ i : Fin K, (i : ℕ) < (j : ℕ) ∧ (iters j).incumbentY = ySeq i ∧
            (iters j).incumbentZ = zSeq i ∧ u = rSeq i) := by
  refine ⟨fun i ⟨k, hk⟩ hij ↦ ?_, fun ⟨k, hk⟩ hj ↦ ?_⟩
  · change (i : ℕ) < k at hij
    induction k with
    | zero => omega
    | succ m ih =>
      let mFin : Fin K := ⟨m, by omega⟩
      change zSeq i ∈ (iters mFin.succ).plans
      rw [hstep mFin, twoModeCncgNextIterate_plans, List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hlt | heq
      · exact Or.inl (ih (by omega) hlt)
      · exact Or.inr (List.mem_singleton.2 (congrArg zSeq (Fin.ext heq)))
  · change 0 < k at hj
    induction k with
    | zero => omega
    | succ m ih =>
      let mFin : Fin K := ⟨m, by omega⟩
      have hsucc : (⟨m + 1, hk⟩ : Fin (K + 1)) = mFin.succ := rfl
      rw [hsucc, hstep mFin]
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hNone : (iters mFin.castSucc).upperBound = none := by
          change (iters 0).upperBound = none; rw [h0]; rfl
        obtain ⟨hu, hy, hz⟩ := twoModeCncgNextIterate_none hNone _ _ _ _
        refine ⟨rSeq mFin, hu, fun i hi ↦ ?_, mFin, Nat.zero_lt_one, hy, hz, rfl⟩
        change (i : ℕ) < 1 at hi; rw [show i = mFin from Fin.ext (Nat.lt_one_iff.1 hi)]
      · obtain ⟨uP, huP, hleP, iP, hiP, hyP, hzP, huEq⟩ := ih (by omega) hmpos
        rcases twoModeCncgNextIterate_some (it := iters mFin.castSucc) huP _ _ _ _ with
          ⟨hlt, hu, hy, hz⟩ | ⟨hge, hu, hy, hz⟩
        · refine ⟨rSeq mFin, hu, fun i hi ↦ ?_, mFin, Nat.lt_succ_self m, hy, hz, rfl⟩
          change (i : ℕ) < m + 1 at hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt' | heq
          · exact (le_of_lt hlt).trans (hleP i hlt')
          · rw [show i = mFin from Fin.ext heq]
        · refine ⟨uP, hu, fun i hi ↦ ?_, iP, Nat.lt_succ_of_lt hiP, hy.trans hyP, hz.trans hzP,
            huEq⟩
          change (i : ℕ) < m + 1 at hi
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt' | heq
          · exact hleP i hlt'
          · rw [show i = mFin from Fin.ext heq]; exact hge

end TwoModeCncgCore

namespace ParticipantNetwork

section TwoModeCncgProofs

variable {V₀ : Type u} {E₀ : V₀ → V₀ → Type v} {ER₀ : V₀ → V₀ → Type w}
  [Fintype V₀] [DecidableEq V₀] [∀ i j, Fintype (E₀ i j)] [∀ i j, Fintype (ER₀ i j)]
  (P : ParticipantNetwork V₀ E₀ ER₀)

private theorem exists_isMaxOn_twoModeOptResponse {outLim inLim qParam : V₀ → ℝ}
    {resCost : TauCeti.Assignment ER₀ ℝ} {resBudget : ℝ} {promoSet crossOrgSet : Finset V₀}
    {y : InterdictionPlan (SplitHom E₀)}
    (hZ : (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty) :
    ∃ z ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet y,
      P.toRestructuringNetwork.maxFlowVal y
        (SplitRestHom.assignment (combinedRestPlan z.1 z.2)) =
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) y := by
  have hZy : (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hZ; exact ⟨_, z₀.1, z₀.2, hz₀, rfl⟩
  obtain ⟨z', ⟨zI, zO, hf, rfl⟩, -, hval⟩ := P.toRestructuringNetwork.exists_isMaxOn_optResponse hZy
  exact ⟨(zI, zO), hf, hval⟩

/-- Relational specification of Algorithm 1 (`\label{alg:cncg}`, `main.tex:536-553`) using `v4`'s
per-plan projection master Eq. (23) (`\eqref{tlfPEwP}`) and defender subproblem Eq. (24)
(`\eqref{OptResponseSP}`). -/
@[expose] def IsPerPlanCncgRun (outLim inLim qParam : V₀ → ℝ) (resCost : TauCeti.Assignment ER₀ ℝ)
    (resBudget γ : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (ε : ℝ)
    (tr : TwoModeCncgTrace V₀ E₀ ER₀) : Prop :=
  let Z₂ := twoModeFeasibleSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet
  tr.iterates 0 = initTwoModeCncgIterate ∧
    (∀ i : Fin (tr.numUpdates + 1),
      (∃ w κIn κOut δIn δOut π θ,
        P.IsPerPlanPEwPFeasible qParam γ Y (tr.iterates i).planPool
          (tr.masterObj i) (tr.masterY i) w κIn κOut δIn δOut π θ) ∧
      tr.masterObj i = P.perPlanPEwPOptVal qParam γ Y (tr.iterates i).planPool) ∧
    (∀ i : Fin tr.numUpdates,
      (∀ u, (tr.iterates i.castSucc).upperBound = some u → ε < u - tr.masterObj i.castSucc) ∧
      tr.responseZ i ∈ Z₂ (tr.masterY i.castSucc) ∧
      P.toRestructuringNetwork.maxFlowVal (tr.masterY i.castSucc)
        (SplitRestHom.assignment (combinedRestPlan (tr.responseZ i).1 (tr.responseZ i).2)) =
        tr.responseObj i ∧
      tr.responseObj i = P.toRestructuringNetwork.optResponseVal Z (tr.masterY i.castSucc) ∧
      tr.iterates i.succ = twoModeCncgNextIterate (tr.iterates i.castSucc)
        (tr.masterY i.castSucc) (tr.masterObj i.castSucc) (tr.responseZ i) (tr.responseObj i)) ∧
    (tr.iterates (Fin.last tr.numUpdates)).upperBound = some tr.optVal ∧
    tr.optVal - tr.masterObj (Fin.last tr.numUpdates) ≤ ε ∧
    tr.optY = (tr.iterates (Fin.last tr.numUpdates)).incumbentY ∧
    tr.optZ = (tr.iterates (Fin.last tr.numUpdates)).incumbentZ

variable {outLim inLim qParam : V₀ → ℝ} {resCost : TauCeti.Assignment ER₀ ℝ} {resBudget γ : ℝ}
  {promoSet crossOrgSet : Finset V₀} {Y : Set (InterdictionPlan (SplitHom E₀))}

private theorem isPerPlanCncgRun_plans_subset_pool {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε tr)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (j : Fin (tr.numUpdates + 1)) :
    ∀ z ∈ (tr.iterates j).plans,
      z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y := by
  cases j with | mk k hk =>
  induction k with
  | zero =>
    change ∀ z ∈ (tr.iterates 0).plans, _
    rw [hrun.1]; intro z hz; simp only [initTwoModeCncgIterate, List.mem_singleton] at hz; subst hz
    obtain ⟨y₀, hy₀⟩ := hY; obtain ⟨z₀, hz₀⟩ := hZ y₀ hy₀
    exact mem_allTwoModePool_iff.2 ⟨y₀, hy₀,
      hz₀.mono hCost (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)⟩
  | succ m ih =>
    let mFin : Fin tr.numUpdates := ⟨m, by omega⟩
    change ∀ z ∈ (tr.iterates mFin.succ).plans, _
    rw [(hrun.2.2.1 mFin).2.2.2.2, twoModeCncgNextIterate_plans]
    intro z hz; rcases List.mem_append.1 hz with hl | hr
    · exact ih (by omega) z hl
    · rw [List.mem_singleton.1 hr]
      obtain ⟨_, _, _, _, _, _, _, hfeas⟩ := (hrun.2.1 mFin.castSucc).1
      exact mem_allTwoModePool_iff.2 ⟨_, hfeas.1, (hrun.2.2.1 mFin).2.1⟩

/-- Duplicate-visit termination for `v4` Algorithm 1 with per-plan master Eq. (23): if
`tr.masterY j = tr.masterY i.castSucc` for `i < j`, then `tr.responseObj i ≤ tr.masterObj j`
and `j = Fin.last tr.numUpdates`. -/
theorem IsPerPlanCncgRun.duplicate_visit_terminates {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε tr)
    (hγ : 0 < γ)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) {i : Fin tr.numUpdates} {j : Fin (tr.numUpdates + 1)}
    (hij : (i : ℕ) < (j : ℕ)) (heq : tr.masterY j = tr.masterY i.castSucc) :
    tr.responseObj i ≤ tr.masterObj j ∧ j = Fin.last tr.numUpdates := by
  obtain ⟨hmemPlans, hincInv⟩ := twoModeCncgPrefix_invariants hrun.1 fun m ↦
    (hrun.2.2.1 m).2.2.2.2
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hmemPlans i j hij)
  obtain ⟨w, κIn, κOut, δIn, δOut, π, θ, hfeasj⟩ := (hrun.2.1 j).1
  obtain ⟨_, _, _, _, _, _, _, hfeasi⟩ := (hrun.2.1 i.castSucc).1
  obtain ⟨hproj, hη, hdual⟩ := hfeasj.2 idx
  change IsPerPlanProjectionFeasible P qParam γ (tr.masterY j) ((tr.iterates j).plans.get idx)
    (w idx) (κIn idx) (κOut idx) (δIn idx) (δOut idx) at hproj
  have hzPool : tr.responseZ i ∈
      allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y :=
    mem_allTwoModePool_iff.2 ⟨_, hfeasi.1, (hrun.2.2.1 i).2.1⟩
  have hself := hproj.projectTwoMode_eq_self_of_feasible hγ
    (hidx.symm ▸ hTerm _ hzPool) (hidx.symm ▸ heq.symm ▸ (hrun.2.2.1 i).2.1)
  have hle : tr.responseObj i ≤ tr.masterObj j := by
    have hweak := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual
    change P.toRestructuringNetwork.maxFlowVal (tr.masterY j)
      (SplitRestHom.assignment (combinedRestPlan
        (projectPlan ((tr.iterates j).plans.get idx).1 (w idx).1)
        (projectPlan ((tr.iterates j).plans.get idx).2 (w idx).2))) ≤
      P.splitDualObj (θ idx) at hweak
    have h1 : projectPlan ((tr.iterates j).plans.get idx).1 (w idx).1 =
        ((tr.iterates j).plans.get idx).1 := congrArg Prod.fst hself
    have h2 : projectPlan ((tr.iterates j).plans.get idx).2 (w idx).2 =
        ((tr.iterates j).plans.get idx).2 := congrArg Prod.snd hself
    rw [h1, h2, hidx, heq, (hrun.2.2.1 i).2.2.1] at hweak
    exact hweak.trans hη
  refine ⟨hle, ?_⟩; by_contra hjne
  let jFin : Fin tr.numUpdates :=
    ⟨j, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h ↦ hjne (Fin.ext h)⟩
  have hjEq : jFin.castSucc = j := Fin.ext rfl
  obtain ⟨u, hu, hule, -⟩ := hincInv j (by omega)
  have hnot := (hrun.2.2.1 jFin).1 u (hjEq.symm ▸ hu); rw [hjEq] at hnot
  linarith [hule i hij]

/-- Non-terminating master decisions in any per-plan C&CG run are pairwise distinct. -/
theorem IsPerPlanCncgRun.masterY_injective_before_last {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε tr)
    (hγ : 0 < γ)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) :
    Function.Injective (fun i : Fin tr.numUpdates ↦ tr.masterY i.castSucc) := fun i₁ i₂ heq ↦ by
  rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | hEq | hgt
  · have h := congrArg Fin.val
      (hrun.duplicate_visit_terminates P hγ hTerm hε (j := i₂.castSucc) hlt heq.symm).2
    change (i₂ : ℕ) = tr.numUpdates at h; omega
  · exact Fin.ext hEq
  · have h := congrArg Fin.val
      (hrun.duplicate_visit_terminates P hγ hTerm hε (j := i₁.castSucc) hgt heq).2
    change (i₁ : ℕ) = tr.numUpdates at h; omega

/-- Theorem 4 finite-termination bound for `v4` Algorithm 1 with per-plan master Eq. (23):
every valid run terminates in at most `Fintype.card (InterdictionPlan (SplitHom E₀)) + 1`
master solves. -/
theorem perPlanCncg_terminates_le_card [Fintype (InterdictionPlan (SplitHom E₀))] {ε : ℝ}
    {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε tr)
    (hγ : 0 < γ)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) :
    tr.numIterations ≤ Fintype.card (InterdictionPlan (SplitHom E₀)) + 1 := by
  have hinj := hrun.masterY_injective_before_last P hγ hTerm hε
  exact Nat.add_le_add_right (by simpa using Fintype.card_le_of_injective _ hinj) 1

/-- `ε`-optimality of `v4` Algorithm 1 with per-plan master Eq. (23). -/
theorem IsPerPlanCncgRun.eps_optimal {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε tr)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty) :
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
        tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet)
        tr.optY = tr.optVal ∧
      0 ≤ tr.optVal - P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet
        crossOrgSet Y ∧
      tr.optVal - P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet
        crossOrgSet Y ≤ ε ∧
      (∃ i : Fin tr.numUpdates, tr.optY = tr.masterY i.castSucc) := by
  have hpos : 0 < tr.numUpdates := by
    by_contra h0; have hub := hrun.2.2.2.1
    rw [show Fin.last tr.numUpdates = 0 from Fin.ext (Nat.eq_zero_of_not_pos h0), hrun.1] at hub
    simp [initTwoModeCncgIterate] at hub
  obtain ⟨-, hincInv⟩ := twoModeCncgPrefix_invariants hrun.1 fun m ↦ (hrun.2.2.1 m).2.2.2.2
  let last := Fin.last tr.numUpdates
  obtain ⟨u, hu, -, iStar, -, hyStar, hzStar, huStar⟩ := hincInv last hpos
  have huOpt : u = tr.optVal := Option.some.inj (hu.symm.trans hrun.2.2.2.1)
  have hyEq : tr.optY = tr.masterY iStar.castSucc := hrun.2.2.2.2.2.1.trans hyStar
  have hzEq : tr.optZ = tr.responseZ iStar := hrun.2.2.2.2.2.2.trans hzStar
  obtain ⟨_, _, _, _, _, _, _, hfeasi⟩ := (hrun.2.1 iStar.castSucc).1
  have hyMem : tr.optY ∈ Y := hyEq ▸ hfeasi.1
  have hzMem : tr.optZ ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet
      crossOrgSet tr.optY := by rw [hyEq, hzEq]; exact (hrun.2.2.1 iStar).2.1
  have hflowEq : P.toRestructuringNetwork.maxFlowVal tr.optY
      (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal := by
    rw [hyEq, hzEq, (hrun.2.2.1 iStar).2.2.1, ← huStar, huOpt]
  have hrespEq : P.toRestructuringNetwork.optResponseVal
      (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet)
      tr.optY = tr.optVal := by
    rw [hyEq, ← (hrun.2.2.1 iStar).2.2.2.1, ← huStar, huOpt]
  have hUpper : P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ≤
      tr.optVal := by
    rw [P.perPlanFEwPOptVal_eq_bilevelOptVal hY hZ hγ hq hCost hTerm, ← hrespEq]
    exact P.toRestructuringNetwork.bilevelOptVal_le hyMem
  have hLower : tr.masterObj last ≤
      P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y := by
    rw [(hrun.2.1 last).2]
    exact P.perPlanPEwPOptVal_le_perPlanFEwPOptVal
      (fun k ↦ P.isPerPlanCncgRun_plans_subset_pool hrun hCost hY hZ last _ (List.get_mem _ _))
      hY hγ hq
  exact ⟨hyMem, hzMem, hflowEq, hrespEq, by linarith, by linarith [hrun.2.2.2.2.1], ⟨iStar, hyEq⟩⟩

/-- Theorem 4 (`\label{thrm:correct}`, `main.tex:555-562`) for `v4`'s per-plan master Eq. (23):
at `ε = 0`, every valid C&CG run returns an optimal bilevel solution attaining
`perPlanFEwPOptVal = bilevelOptVal`, and visits an optimal first-stage solution of Eq. (22). -/
theorem IsPerPlanCncgRun.converges_zero_tol {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y 0 tr)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty) :
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
        tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet)
        tr.optY = tr.optVal ∧
      tr.optVal = P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet
        crossOrgSet Y ∧
      tr.optVal = P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) ∧
      (∃ i : Fin (tr.numUpdates + 1), ∃ w κIn κOut δIn δOut π θ,
        P.IsPerPlanFEwPFeasible outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y
          (P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y)
          (tr.masterY i) w κIn κOut δIn δOut π θ) := by
  obtain ⟨hyMem, hzMem, hflow, hresp, hge, hle, iStar, hiStar⟩ :=
    hrun.eps_optimal P hγ hq hCost hTerm hY hZ
  have hOptFE : tr.optVal =
      P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y := by
    linarith
  let pool := allTwoModePool (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet Y
  have hProjOpt : ∀ z : TwoModePlan ER₀, ∃ w κIn κOut δIn δOut,
      IsPerPlanProjectionFeasible P qParam γ tr.optY z w κIn κOut δIn δOut ∧
      (z ∈ pool → IsFeasibleTwoModePlan outLim inLim qParam resCost resBudget promoSet crossOrgSet
        tr.optY (projectPlan z.1 w.1) (projectPlan z.2 w.2)) := by
    intro z
    by_cases hz : z ∈ pool
    · obtain ⟨_, -, hf₀⟩ := mem_allTwoModePool_iff.1 hz
      obtain ⟨w, κIn, κOut, δIn, δOut, hp, hf⟩ :=
        exists_perPlanProjection_feasible_in_Z hγ hq hCost hyMem hf₀
      exact ⟨w, κIn, κOut, δIn, δOut, hp, fun _ ↦ hf⟩
    · obtain ⟨w, κIn, κOut, δIn, δOut, hp⟩ := exists_perPlanProjection_any hγ hq hyMem z
      exact ⟨w, κIn, κOut, δIn, δOut, hp, fun h ↦ (hz h).elim⟩
  choose wStar κInStar κOutStar δInStar δOutStar hwStar using hProjOpt
  choose πStar θStar hdualStar using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal tr.optY z.1 z.2 (wStar z).1 (wStar z).2
  refine ⟨hyMem, hzMem, hflow, hresp, hOptFE,
    hOptFE.trans (P.perPlanFEwPOptVal_eq_bilevelOptVal hY hZ hγ hq hCost hTerm),
    iStar.castSucc, wStar, κInStar, κOutStar, δInStar, δOutStar, πStar, θStar, ?_⟩
  rw [← hiStar, ← hOptFE]
  refine ⟨hyMem, fun z hz ↦ ⟨(hwStar z).1, ?_, (hdualStar z).1⟩⟩
  rw [(hdualStar z).2, ← hresp]
  exact P.toRestructuringNetwork.maxFlowVal_le_optResponseVal ⟨_, _, (hwStar z).2 hz, rfl⟩

private noncomputable def perPlanStep1Choice (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (hY : Y.Nonempty) (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i) :
    InterdictionPlan (SplitHom E₀) :=
  Classical.choose (P.exists_opt_perPlanPEwP it.planPool hY hγ hq)

private theorem perPlanStep1Choice_spec (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (hY : Y.Nonempty) (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i) :
    ∃ w κIn κOut δIn δOut π θ, P.IsPerPlanPEwPFeasible qParam γ Y it.planPool
      (P.perPlanPEwPOptVal qParam γ Y it.planPool) (P.perPlanStep1Choice it hY hγ hq)
      w κIn κOut δIn δOut π θ :=
  Classical.choose_spec (P.exists_opt_perPlanPEwP it.planPool hY hγ hq)

private theorem perPlanStep1Choice_mem (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (hY : Y.Nonempty) (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i) :
    P.perPlanStep1Choice it hY hγ hq ∈ Y := by
  obtain ⟨_, _, _, _, _, _, _, hf⟩ := P.perPlanStep1Choice_spec it hY hγ hq; exact hf.1

private noncomputable def perPlanCncgSeqIter (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i) :
    ℕ → TwoModeCncgIterate V₀ E₀ ER₀ :=
  Nat.rec initTwoModeCncgIterate fun _ it ↦
    let y := P.perPlanStep1Choice it hY hγ hq
    let z := Classical.choose
      (P.exists_isMaxOn_twoModeOptResponse (hZ y (P.perPlanStep1Choice_mem it hY hγ hq)))
    twoModeCncgNextIterate it y (P.perPlanPEwPOptVal qParam γ Y it.planPool) z
      (P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) y)

private theorem exists_perPlanCncgSeqIter_terminates {ε : ℝ} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) :
    ∃ t : ℕ, ∃ u : ℝ, (P.perPlanCncgSeqIter hY hZ hγ hq t).upperBound = some u ∧
      u - P.perPlanPEwPOptVal qParam γ Y (P.perPlanCncgSeqIter hY hZ hγ hq t).planPool ≤ ε := by
  classical
  let _instFintypeY : Fintype (InterdictionPlan (SplitHom E₀)) :=
    Fintype.ofEquiv ((s : Σ x y, SplitHom E₀ x y) → Bool) interdictionPlanEquivSigma.symm
  let seq := P.perPlanCncgSeqIter hY hZ hγ hq
  let ySeq := fun t ↦ P.perPlanStep1Choice (seq t) hY hγ hq
  let zSeq := fun t ↦ Classical.choose
    (P.exists_isMaxOn_twoModeOptResponse (hZ (ySeq t) (P.perPlanStep1Choice_mem (seq t) hY hγ hq)))
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim qParam resCost resBudget promoSet crossOrgSet
  let card := Fintype.card (InterdictionPlan (SplitHom E₀))
  obtain ⟨hmemPlans, hubInv⟩ := twoModeCncgPrefix_invariants (K := card)
    (iters := fun i ↦ seq i) (ySeq := fun i ↦ ySeq i)
    (ηSeq := fun i ↦ P.perPlanPEwPOptVal qParam γ Y (seq i).planPool)
    (zSeq := fun i ↦ zSeq i)
    (rSeq := fun i ↦ P.toRestructuringNetwork.optResponseVal Z (ySeq i)) rfl fun _ ↦ rfl
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (card + 1) ↦ ySeq k) (by simp [card])
  wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
  · exact this b a hab.symm heq.symm
      (Nat.lt_of_le_of_ne (le_of_not_gt hlt) fun h ↦ hab (Fin.ext h).symm)
  let aFin : Fin card := ⟨a, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 b.isLt)⟩
  obtain ⟨u, hu, hule, -⟩ := hubInv b (by omega)
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hmemPlans aFin b hlt)
  obtain ⟨w, κIn, κOut, δIn, δOut, π, θ, hfeasb⟩ := P.perPlanStep1Choice_spec (seq b) hY hγ hq
  obtain ⟨hza, hvala⟩ := Classical.choose_spec
    (P.exists_isMaxOn_twoModeOptResponse (hZ (ySeq a) (P.perPlanStep1Choice_mem (seq a) hY hγ hq)))
  change zSeq a ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
    (ySeq a) at hza
  change P.toRestructuringNetwork.maxFlowVal (ySeq a)
    (SplitRestHom.assignment (combinedRestPlan (zSeq a).1 (zSeq a).2)) =
    P.toRestructuringNetwork.optResponseVal Z (ySeq a) at hvala
  obtain ⟨hproj, hη, hdual⟩ := hfeasb.2 idx
  change IsPerPlanProjectionFeasible P qParam γ (ySeq b) ((seq b).plans.get idx)
    (w idx) (κIn idx) (κOut idx) (δIn idx) (δOut idx) at hproj
  have hzPool : zSeq a ∈
      allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y :=
    mem_allTwoModePool_iff.2 ⟨ySeq a, P.perPlanStep1Choice_mem (seq a) hY hγ hq, hza⟩
  have hyEq : ySeq b = ySeq a := heq.symm
  change (seq b).plans.get idx = zSeq a at hidx
  have hself := hproj.projectTwoMode_eq_self_of_feasible hγ.1
    (hidx.symm ▸ hTerm _ hzPool) (hidx.symm ▸ hyEq.symm ▸ hza)
  have hweak := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual
  change P.toRestructuringNetwork.maxFlowVal (ySeq b)
    (SplitRestHom.assignment (combinedRestPlan
      (projectPlan ((seq b).plans.get idx).1 (w idx).1)
      (projectPlan ((seq b).plans.get idx).2 (w idx).2))) ≤ P.splitDualObj (θ idx) at hweak
  have h1 : projectPlan ((seq b).plans.get idx).1 (w idx).1 =
      ((seq b).plans.get idx).1 := congrArg Prod.fst hself
  have h2 : projectPlan ((seq b).plans.get idx).2 (w idx).2 =
      ((seq b).plans.get idx).2 := congrArg Prod.snd hself
  rw [h1, h2, hidx, hyEq, hvala] at hweak
  exact ⟨b, u, hu, by linarith [hule aFin hlt, hweak.trans hη]⟩

private noncomputable def perPlanCncgTermStep (ε : ℝ) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) : ℕ :=
  @Nat.find _ (Classical.decPred _)
    (P.exists_perPlanCncgSeqIter_terminates hY hZ hγ hq hTerm hε)

/-- Concrete execution of `v4` Algorithm 1 on per-plan master Eq. (23), returning a finite
`TwoModeCncgTrace`. -/
noncomputable def perPlanCncgRun (outLim inLim qParam : V₀ → ℝ)
    (resCost : TauCeti.Assignment ER₀ ℝ) (resBudget γ : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (ε : ℝ) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) : TwoModeCncgTrace V₀ E₀ ER₀ :=
  let K := P.perPlanCncgTermStep ε hY hZ hγ hq hTerm hε
  let seq := P.perPlanCncgSeqIter hY hZ hγ hq
  let hspec : ∃ u : ℝ, (seq K).upperBound = some u ∧
      u - P.perPlanPEwPOptVal qParam γ Y (seq K).planPool ≤ ε :=
    @Nat.find_spec _ (Classical.decPred _)
      (P.exists_perPlanCncgSeqIter_terminates hY hZ hγ hq hTerm hε)
  { numUpdates := K, iterates := fun i ↦ seq i,
    masterY := fun i ↦ P.perPlanStep1Choice (seq i) hY hγ hq,
    masterObj := fun i ↦ P.perPlanPEwPOptVal qParam γ Y (seq i).planPool,
    responseZ := fun i ↦ Classical.choose (P.exists_isMaxOn_twoModeOptResponse
      (hZ _ (P.perPlanStep1Choice_mem (seq i) hY hγ hq))),
    responseObj := fun i ↦ P.toRestructuringNetwork.optResponseVal
      (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet)
      (P.perPlanStep1Choice (seq i) hY hγ hq),
    optY := (seq K).incumbentY, optZ := (seq K).incumbentZ, optVal := Classical.choose hspec }

/-- The concrete per-plan trace `P.perPlanCncgRun` satisfies `P.IsPerPlanCncgRun`. -/
theorem perPlanCncgRun_isPerPlanCncgRun {ε : ℝ} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) :
    P.IsPerPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε
      (P.perPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε
        hY hZ hγ hq hTerm hε) := by
  have hspec := Classical.choose_spec (@Nat.find_spec _ (Classical.decPred _)
    (P.exists_perPlanCncgSeqIter_terminates hY hZ hγ hq hTerm hε))
  refine ⟨rfl, fun i ↦ ⟨P.perPlanStep1Choice_spec _ hY hγ hq, rfl⟩, fun i ↦ ?_,
    hspec.1, hspec.2, rfl, rfl⟩
  have hmin := @Nat.find_min _ (Classical.decPred _)
    (P.exists_perPlanCncgSeqIter_terminates hY hZ hγ hq hTerm hε) i i.isLt
  obtain ⟨hz, hval⟩ := Classical.choose_spec (P.exists_isMaxOn_twoModeOptResponse
    (hZ _ (P.perPlanStep1Choice_mem (P.perPlanCncgSeqIter hY hZ hγ hq i) hY hγ hq)))
  exact ⟨fun u hu ↦ lt_of_not_ge fun hle ↦ hmin ⟨u, hu, hle⟩, hz, hval, rfl, rfl⟩

/-- `ε`-optimality of `P.perPlanCncgRun`. -/
theorem perPlanCncgRun_eps_optimal {ε : ℝ} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z)
    (hε : 0 ≤ ε) :
    let tr := P.perPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y ε
      hY hZ hγ hq hTerm hε
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
        tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet)
        tr.optY = tr.optVal ∧
      0 ≤ tr.optVal - P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet
        crossOrgSet Y ∧
      tr.optVal - P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet
        crossOrgSet Y ≤ ε ∧
      (∃ i : Fin tr.numUpdates, tr.optY = tr.masterY i.castSucc) :=
  (P.perPlanCncgRun_isPerPlanCncgRun hY hZ hγ hq hTerm hε).eps_optimal P hγ hq hCost hTerm hY hZ

/-- Exact zero-tolerance convergence of `P.perPlanCncgRun` (Theorem 4 for Eq. (23)). -/
theorem perPlanCncgRun_converges_zero_tol (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
      y).Nonempty)
    (hγ : IsValidFloorEps P Y qParam γ) (hq : ∀ i, 0 ≤ qParam i)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e)
    (hTerm : ∀ z ∈ allTwoModePool outLim inLim qParam resCost resBudget promoSet crossOrgSet Y,
      NoTerminalRestructuring P.source P.sink z) :
    let tr := P.perPlanCncgRun outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y 0
      hY hZ hγ hq hTerm le_rfl
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim qParam resCost resBudget promoSet crossOrgSet
        tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet)
        tr.optY = tr.optVal ∧
      tr.optVal = P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet
        crossOrgSet Y ∧
      tr.optVal = P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim qParam resCost resBudget promoSet crossOrgSet) ∧
      (∃ i : Fin (tr.numUpdates + 1), ∃ w κIn κOut δIn δOut π θ,
        P.IsPerPlanFEwPFeasible outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y
          (P.perPlanFEwPOptVal outLim inLim qParam resCost resBudget γ promoSet crossOrgSet Y)
          (tr.masterY i) w κIn κOut δIn δOut π θ) :=
  (P.perPlanCncgRun_isPerPlanCncgRun hY hZ hγ hq hTerm le_rfl).converges_zero_tol P
    hγ hq hCost hTerm hY hZ

/-! #### Section 4.1 rational shared-`w` master Eqs. (25)–(26) C&CG (`main.tex:568-578`) -/

/-- Relational specification of Algorithm 1 using Section 4.1's compact shared-`w` master
Eqs. (25)–(26) for rational `q_i = a_i / b_i` and `l_i, s_j ≤ 1`. -/
@[expose] def IsRationalCncgRun (outLim inLim : V₀ → ℝ) (a b : V₀ → ℕ)
    (resCost : TauCeti.Assignment ER₀ ℝ) (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (ε : ℝ)
    (tr : TwoModeCncgTrace V₀ E₀ ER₀) : Prop :=
  let q := fun i ↦ (a i : ℝ) / (b i : ℝ)
  let Z₂ := twoModeFeasibleSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim q resCost resBudget promoSet crossOrgSet
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim q resCost resBudget promoSet crossOrgSet
  tr.iterates 0 = initTwoModeCncgIterate ∧
    (∀ i : Fin (tr.numUpdates + 1),
      (∃ w π θ, P.IsRationalPEwPFeasible a b Y (tr.iterates i).planPool
        (tr.masterObj i) (tr.masterY i) w π θ) ∧
      tr.masterObj i = P.rationalPEwPOptVal a b Y (tr.iterates i).planPool) ∧
    (∀ i : Fin tr.numUpdates,
      (∀ u, (tr.iterates i.castSucc).upperBound = some u → ε < u - tr.masterObj i.castSucc) ∧
      tr.responseZ i ∈ Z₂ (tr.masterY i.castSucc) ∧
      P.toRestructuringNetwork.maxFlowVal (tr.masterY i.castSucc)
        (SplitRestHom.assignment (combinedRestPlan (tr.responseZ i).1 (tr.responseZ i).2)) =
        tr.responseObj i ∧
      tr.responseObj i = P.toRestructuringNetwork.optResponseVal Z (tr.masterY i.castSucc) ∧
      tr.iterates i.succ = twoModeCncgNextIterate (tr.iterates i.castSucc)
        (tr.masterY i.castSucc) (tr.masterObj i.castSucc) (tr.responseZ i) (tr.responseObj i)) ∧
    (tr.iterates (Fin.last tr.numUpdates)).upperBound = some tr.optVal ∧
    tr.optVal - tr.masterObj (Fin.last tr.numUpdates) ≤ ε ∧
    tr.optY = (tr.iterates (Fin.last tr.numUpdates)).incumbentY ∧
    tr.optZ = (tr.iterates (Fin.last tr.numUpdates)).incumbentZ

variable {a b : V₀ → ℕ}

private theorem isRationalCncgRun_plans_subset_pool {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsRationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε tr)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (j : Fin (tr.numUpdates + 1)) :
    ∀ z ∈ (tr.iterates j).plans,
      z ∈ allTwoModePool outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
        promoSet crossOrgSet Y := by
  cases j with | mk k hk =>
  induction k with
  | zero =>
    change ∀ z ∈ (tr.iterates 0).plans, _
    rw [hrun.1]; intro z hz; simp only [initTwoModeCncgIterate, List.mem_singleton] at hz; subst hz
    obtain ⟨y₀, hy₀⟩ := hY; obtain ⟨z₀, hz₀⟩ := hZ y₀ hy₀
    exact mem_allTwoModePool_iff.2 ⟨y₀, hy₀,
      hz₀.mono hCost (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)⟩
  | succ m ih =>
    let mFin : Fin tr.numUpdates := ⟨m, by omega⟩
    change ∀ z ∈ (tr.iterates mFin.succ).plans, _
    rw [(hrun.2.2.1 mFin).2.2.2.2, twoModeCncgNextIterate_plans]
    intro z hz; rcases List.mem_append.1 hz with hl | hr
    · exact ih (by omega) z hl
    · rw [List.mem_singleton.1 hr]
      obtain ⟨_, _, _, hfeas⟩ := (hrun.2.1 mFin.castSucc).1
      exact mem_allTwoModePool_iff.2 ⟨_, hfeas.1, (hrun.2.2.1 mFin).2.1⟩

/-- Duplicate-visit termination for Section 4.1 rational shared-`w` C&CG. -/
theorem IsRationalCncgRun.duplicate_visit_terminates {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsRationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε tr)
    (hb : ∀ i, 1 ≤ b i) (hε : 0 ≤ ε) {i : Fin tr.numUpdates} {j : Fin (tr.numUpdates + 1)}
    (hij : (i : ℕ) < (j : ℕ)) (heq : tr.masterY j = tr.masterY i.castSucc) :
    tr.responseObj i ≤ tr.masterObj j ∧ j = Fin.last tr.numUpdates := by
  obtain ⟨hmemPlans, hincInv⟩ := twoModeCncgPrefix_invariants hrun.1 fun m ↦
    (hrun.2.2.1 m).2.2.2.2
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hmemPlans i j hij)
  obtain ⟨w, π, θ, -, hw, hall⟩ := (hrun.2.1 j).1
  obtain ⟨hη, hdual⟩ := hall idx
  have hself := IsFeasibleTwoModePlan.projectTwoMode_eq_self_of_rational
    (z := (tr.iterates j).plans.get idx) hb (hidx.symm ▸ heq.symm ▸ (hrun.2.2.1 i).2.1) hw
  have hle : tr.responseObj i ≤ tr.masterObj j := by
    have hweak := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual
    change P.toRestructuringNetwork.maxFlowVal (tr.masterY j)
      (SplitRestHom.assignment (combinedRestPlan
        (projectPlan ((tr.iterates j).plans.get idx).1 w.1)
        (projectPlan ((tr.iterates j).plans.get idx).2 w.2))) ≤ P.splitDualObj (θ idx) at hweak
    have h1 : projectPlan ((tr.iterates j).plans.get idx).1 w.1 =
        ((tr.iterates j).plans.get idx).1 := congrArg Prod.fst hself
    have h2 : projectPlan ((tr.iterates j).plans.get idx).2 w.2 =
        ((tr.iterates j).plans.get idx).2 := congrArg Prod.snd hself
    rw [h1, h2, hidx, heq, (hrun.2.2.1 i).2.2.1] at hweak
    exact hweak.trans hη
  refine ⟨hle, ?_⟩; by_contra hjne
  let jFin : Fin tr.numUpdates :=
    ⟨j, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h ↦ hjne (Fin.ext h)⟩
  have hjEq : jFin.castSucc = j := Fin.ext rfl
  obtain ⟨u, hu, hule, -⟩ := hincInv j (by omega)
  have hnot := (hrun.2.2.1 jFin).1 u (hjEq.symm ▸ hu); rw [hjEq] at hnot
  linarith [hule i hij]

/-- Finite-termination bound for Section 4.1 rational shared-`w` C&CG. -/
theorem rationalCncg_terminates_le_card [Fintype (InterdictionPlan (SplitHom E₀))] {ε : ℝ}
    {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsRationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε tr)
    (hb : ∀ i, 1 ≤ b i) (hε : 0 ≤ ε) :
    tr.numIterations ≤ Fintype.card (InterdictionPlan (SplitHom E₀)) + 1 := by
  have hinj : Function.Injective (fun i : Fin tr.numUpdates ↦ tr.masterY i.castSucc) :=
    fun i₁ i₂ heq ↦ by
      rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | hEq | hgt
      · have h := congrArg Fin.val
          (hrun.duplicate_visit_terminates P hb hε (j := i₂.castSucc) hlt heq.symm).2
        change (i₂ : ℕ) = tr.numUpdates at h; omega
      · exact Fin.ext hEq
      · have h := congrArg Fin.val
          (hrun.duplicate_visit_terminates P hb hε (j := i₁.castSucc) hgt heq).2
        change (i₁ : ℕ) = tr.numUpdates at h; omega
  exact Nat.add_le_add_right (by simpa using Fintype.card_le_of_injective _ hinj) 1

/-- `ε`-optimality of Section 4.1 rational shared-`w` C&CG. -/
theorem IsRationalCncgRun.eps_optimal {ε : ℝ} {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsRationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε tr)
    (hb : ∀ i, 1 ≤ b i) (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty) :
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
        resBudget promoSet crossOrgSet tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) tr.optY = tr.optVal ∧
      0 ≤ tr.optVal - P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet
        crossOrgSet Y ∧
      tr.optVal - P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet
        crossOrgSet Y ≤ ε ∧
      (∃ i : Fin tr.numUpdates, tr.optY = tr.masterY i.castSucc) := by
  have hpos : 0 < tr.numUpdates := by
    by_contra h0; have hub := hrun.2.2.2.1
    rw [show Fin.last tr.numUpdates = 0 from Fin.ext (Nat.eq_zero_of_not_pos h0), hrun.1] at hub
    simp [initTwoModeCncgIterate] at hub
  obtain ⟨-, hincInv⟩ := twoModeCncgPrefix_invariants hrun.1 fun m ↦ (hrun.2.2.1 m).2.2.2.2
  let last := Fin.last tr.numUpdates
  obtain ⟨u, hu, -, iStar, -, hyStar, hzStar, huStar⟩ := hincInv last hpos
  have huOpt : u = tr.optVal := Option.some.inj (hu.symm.trans hrun.2.2.2.1)
  have hyEq : tr.optY = tr.masterY iStar.castSucc := hrun.2.2.2.2.2.1.trans hyStar
  have hzEq : tr.optZ = tr.responseZ iStar := hrun.2.2.2.2.2.2.trans hzStar
  obtain ⟨_, _, _, hfeasi⟩ := (hrun.2.1 iStar.castSucc).1
  have hyMem : tr.optY ∈ Y := hyEq ▸ hfeasi.1
  have hzMem : tr.optZ ∈ twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet tr.optY := by rw [hyEq, hzEq]; exact (hrun.2.2.1 iStar).2.1
  have hflowEq : P.toRestructuringNetwork.maxFlowVal tr.optY
      (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal := by
    rw [hyEq, hzEq, (hrun.2.2.1 iStar).2.2.1, ← huStar, huOpt]
  have hrespEq : P.toRestructuringNetwork.optResponseVal
      (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
        promoSet crossOrgSet) tr.optY = tr.optVal := by
    rw [hyEq, ← (hrun.2.2.1 iStar).2.2.2.1, ← huStar, huOpt]
  have hUpper : P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y ≤
      tr.optVal := by
    rw [P.rationalFEwPOptVal_eq_bilevelOptVal hY hb hout hin hCost hZ, ← hrespEq]
    exact P.toRestructuringNetwork.bilevelOptVal_le hyMem
  have hLower : tr.masterObj last ≤
      P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y := by
    rw [(hrun.2.1 last).2]
    exact P.rationalPEwPOptVal_le_rationalFEwPOptVal
      (fun k ↦ P.isRationalCncgRun_plans_subset_pool hrun hCost hY hZ last _ (List.get_mem _ _))
      hY hb
  exact ⟨hyMem, hzMem, hflowEq, hrespEq, by linarith, by linarith [hrun.2.2.2.2.1], ⟨iStar, hyEq⟩⟩

/-- Exact zero-tolerance convergence for Section 4.1 rational shared-`w` C&CG. -/
theorem IsRationalCncgRun.converges_zero_tol {tr : TwoModeCncgTrace V₀ E₀ ER₀}
    (hrun : P.IsRationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y 0 tr)
    (hb : ∀ i, 1 ≤ b i) (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty) :
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
        resBudget promoSet crossOrgSet tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) tr.optY = tr.optVal ∧
      tr.optVal = P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y ∧
      tr.optVal = P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) ∧
      (∃ i : Fin (tr.numUpdates + 1), ∃ w π θ,
        P.IsRationalFEwPFeasible outLim inLim a b resCost resBudget promoSet crossOrgSet Y
          (P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y)
          (tr.masterY i) w π θ) := by
  obtain ⟨hyMem, hzMem, hflow, hresp, hge, hle, iStar, hiStar⟩ :=
    hrun.eps_optimal P hb hout hin hCost hY hZ
  have hOptFE : tr.optVal =
      P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y := by linarith
  choose πStar θStar hdualStar using fun z : TwoModePlan ER₀ ↦
    P.exists_isTwoModeDualFeasible_eq_maxFlowVal tr.optY z.1 z.2
      (minRationalWIn a b tr.optY) (minRationalWOut a b tr.optY)
  refine ⟨hyMem, hzMem, hflow, hresp, hOptFE,
    hOptFE.trans (P.rationalFEwPOptVal_eq_bilevelOptVal hY hb hout hin hCost hZ),
    iStar.castSucc, minRationalW a b tr.optY, πStar, θStar, ?_⟩
  rw [← hiStar, ← hOptFE]
  refine ⟨hyMem, isRationalSharedWFeasible_min hb tr.optY, fun z hz ↦ ⟨?_, (hdualStar z).1⟩⟩
  obtain ⟨_, -, hf₀⟩ := mem_allTwoModePool_iff.1 hz
  rw [(hdualStar z).2, ← hresp]
  exact P.toRestructuringNetwork.maxFlowVal_le_optResponseVal
    ⟨_, _, hf₀.project_minRationalW tr.optY hb hout hin hCost, rfl⟩

private noncomputable def rationalStep1Choice (a : V₀ → ℕ) (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i) : InterdictionPlan (SplitHom E₀) :=
  Classical.choose (P.exists_opt_rationalPEwP (a := a) it.planPool hY hb)

private theorem rationalStep1Choice_spec (a : V₀ → ℕ) (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i) :
    ∃ w π θ, P.IsRationalPEwPFeasible a b Y it.planPool
      (P.rationalPEwPOptVal a b Y it.planPool) (P.rationalStep1Choice a it hY hb) w π θ :=
  Classical.choose_spec (P.exists_opt_rationalPEwP (a := a) it.planPool hY hb)

private theorem rationalStep1Choice_mem (a : V₀ → ℕ) (it : TwoModeCncgIterate V₀ E₀ ER₀)
    (hY : Y.Nonempty) (hb : ∀ i, 1 ≤ b i) : P.rationalStep1Choice a it hY hb ∈ Y := by
  obtain ⟨_, _, _, hf⟩ := P.rationalStep1Choice_spec a it hY hb; exact hf.1

private noncomputable def rationalCncgSeqIter (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) : ℕ → TwoModeCncgIterate V₀ E₀ ER₀ :=
  Nat.rec initTwoModeCncgIterate fun _ it ↦
    let y := P.rationalStep1Choice a it hY hb
    let z := Classical.choose
      (P.exists_isMaxOn_twoModeOptResponse (hZ y (P.rationalStep1Choice_mem a it hY hb)))
    twoModeCncgNextIterate it y (P.rationalPEwPOptVal a b Y it.planPool) z
      (P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) y)

private theorem exists_rationalCncgSeqIter_terminates {ε : ℝ} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) (hε : 0 ≤ ε) :
    ∃ t : ℕ, ∃ u : ℝ, (P.rationalCncgSeqIter hY hZ hb t).upperBound = some u ∧
      u - P.rationalPEwPOptVal a b Y (P.rationalCncgSeqIter hY hZ hb t).planPool ≤ ε := by
  classical
  let _instFintypeY : Fintype (InterdictionPlan (SplitHom E₀)) :=
    Fintype.ofEquiv ((s : Σ x y, SplitHom E₀ x y) → Bool) interdictionPlanEquivSigma.symm
  let seq := P.rationalCncgSeqIter hY hZ hb
  let ySeq := fun t ↦ P.rationalStep1Choice a (seq t) hY hb
  let zSeq := fun t ↦ Classical.choose
    (P.exists_isMaxOn_twoModeOptResponse (hZ (ySeq t) (P.rationalStep1Choice_mem a (seq t) hY hb)))
  let Z := illicitRestructuringSet (E₀ := E₀) (ER₀ := ER₀)
    outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget promoSet crossOrgSet
  let card := Fintype.card (InterdictionPlan (SplitHom E₀))
  obtain ⟨hmemPlans, hubInv⟩ := twoModeCncgPrefix_invariants (K := card)
    (iters := fun i ↦ seq i) (ySeq := fun i ↦ ySeq i)
    (ηSeq := fun i ↦ P.rationalPEwPOptVal a b Y (seq i).planPool)
    (zSeq := fun i ↦ zSeq i)
    (rSeq := fun i ↦ P.toRestructuringNetwork.optResponseVal Z (ySeq i)) rfl fun _ ↦ rfl
  obtain ⟨iA, iB, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (card + 1) ↦ ySeq k) (by simp [card])
  wlog hlt : (iA : ℕ) < (iB : ℕ) generalizing iA iB
  · exact this iB iA hab.symm heq.symm
      (Nat.lt_of_le_of_ne (le_of_not_gt hlt) fun h ↦ hab (Fin.ext h).symm)
  let aFin : Fin card := ⟨iA, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 iB.isLt)⟩
  obtain ⟨u, hu, hule, -⟩ := hubInv iB (by omega)
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hmemPlans aFin iB hlt)
  obtain ⟨w, π, θ, -, hw, hall⟩ := P.rationalStep1Choice_spec a (seq iB) hY hb
  obtain ⟨hza, hvala⟩ := Classical.choose_spec
    (P.exists_isMaxOn_twoModeOptResponse
      (hZ (ySeq iA) (P.rationalStep1Choice_mem a (seq iA) hY hb)))
  change zSeq iA ∈ twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
    resBudget promoSet crossOrgSet (ySeq iA) at hza
  change P.toRestructuringNetwork.maxFlowVal (ySeq iA)
    (SplitRestHom.assignment (combinedRestPlan (zSeq iA).1 (zSeq iA).2)) =
    P.toRestructuringNetwork.optResponseVal Z (ySeq iA) at hvala
  obtain ⟨hη, hdual⟩ := hall idx
  have hyEq : ySeq iB = ySeq iA := heq.symm
  change (seq iB).plans.get idx = zSeq iA at hidx
  have hself := IsFeasibleTwoModePlan.projectTwoMode_eq_self_of_rational
    (z := (seq iB).plans.get idx) hb (hidx.symm ▸ hyEq.symm ▸ hza) hw
  have hweak := P.maxFlowVal_le_splitDualObj_of_isTwoModeDualFeasible hdual
  change P.toRestructuringNetwork.maxFlowVal (ySeq iB)
    (SplitRestHom.assignment (combinedRestPlan
      (projectPlan ((seq iB).plans.get idx).1 w.1)
      (projectPlan ((seq iB).plans.get idx).2 w.2))) ≤ P.splitDualObj (θ idx) at hweak
  have h1 : projectPlan ((seq iB).plans.get idx).1 w.1 =
      ((seq iB).plans.get idx).1 := congrArg Prod.fst hself
  have h2 : projectPlan ((seq iB).plans.get idx).2 w.2 =
      ((seq iB).plans.get idx).2 := congrArg Prod.snd hself
  rw [h1, h2, hidx, hyEq, hvala] at hweak
  exact ⟨iB, u, hu, by linarith [hule aFin hlt, hweak.trans hη]⟩

private noncomputable def rationalCncgTermStep (ε : ℝ) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) (hε : 0 ≤ ε) : ℕ :=
  @Nat.find _ (Classical.decPred _) (P.exists_rationalCncgSeqIter_terminates hY hZ hb hε)

/-- Concrete execution of Algorithm 1 on Section 4.1's rational shared-`w` master Eqs. (25)–(26). -/
noncomputable def rationalCncgRun (outLim inLim : V₀ → ℝ) (a b : V₀ → ℕ)
    (resCost : TauCeti.Assignment ER₀ ℝ) (resBudget : ℝ) (promoSet crossOrgSet : Finset V₀)
    (Y : Set (InterdictionPlan (SplitHom E₀))) (ε : ℝ) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) (hε : 0 ≤ ε) : TwoModeCncgTrace V₀ E₀ ER₀ :=
  let K := P.rationalCncgTermStep ε hY hZ hb hε
  let seq := P.rationalCncgSeqIter hY hZ hb
  let hspec : ∃ u : ℝ, (seq K).upperBound = some u ∧
      u - P.rationalPEwPOptVal a b Y (seq K).planPool ≤ ε :=
    @Nat.find_spec _ (Classical.decPred _) (P.exists_rationalCncgSeqIter_terminates hY hZ hb hε)
  { numUpdates := K, iterates := fun i ↦ seq i,
    masterY := fun i ↦ P.rationalStep1Choice a (seq i) hY hb,
    masterObj := fun i ↦ P.rationalPEwPOptVal a b Y (seq i).planPool,
    responseZ := fun i ↦ Classical.choose (P.exists_isMaxOn_twoModeOptResponse
      (hZ _ (P.rationalStep1Choice_mem a (seq i) hY hb))),
    responseObj := fun i ↦ P.toRestructuringNetwork.optResponseVal
      (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
        promoSet crossOrgSet)
      (P.rationalStep1Choice a (seq i) hY hb),
    optY := (seq K).incumbentY, optZ := (seq K).incumbentZ, optVal := Classical.choose hspec }

/-- The concrete rational-master trace `P.rationalCncgRun` satisfies `P.IsRationalCncgRun`. -/
theorem rationalCncgRun_isRationalCncgRun {ε : ℝ} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) (hε : 0 ≤ ε) :
    P.IsRationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε
      (P.rationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε
        hY hZ hb hε) := by
  have hspec := Classical.choose_spec (@Nat.find_spec _ (Classical.decPred _)
    (P.exists_rationalCncgSeqIter_terminates hY hZ hb hε))
  refine ⟨rfl, fun i ↦ ⟨P.rationalStep1Choice_spec a _ hY hb, rfl⟩, fun i ↦ ?_,
    hspec.1, hspec.2, rfl, rfl⟩
  have hmin := @Nat.find_min _ (Classical.decPred _)
    (P.exists_rationalCncgSeqIter_terminates hY hZ hb hε) i i.isLt
  obtain ⟨hz, hval⟩ := Classical.choose_spec (P.exists_isMaxOn_twoModeOptResponse
    (hZ _ (P.rationalStep1Choice_mem a (P.rationalCncgSeqIter hY hZ hb i) hY hb)))
  exact ⟨fun u hu ↦ lt_of_not_ge fun hle ↦ hmin ⟨u, hu, hle⟩, hz, hval, rfl, rfl⟩

/-- `ε`-optimality of `P.rationalCncgRun`. -/
theorem rationalCncgRun_eps_optimal {ε : ℝ} (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) (hε : 0 ≤ ε) :
    let tr := P.rationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y ε
      hY hZ hb hε
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
        resBudget promoSet crossOrgSet tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) tr.optY = tr.optVal ∧
      0 ≤ tr.optVal - P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet
        crossOrgSet Y ∧
      tr.optVal - P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet
        crossOrgSet Y ≤ ε ∧
      (∃ i : Fin tr.numUpdates, tr.optY = tr.masterY i.castSucc) :=
  (P.rationalCncgRun_isRationalCncgRun hY hZ hb hε).eps_optimal P hb hout hin hCost hY hZ

/-- Exact zero-tolerance convergence of `P.rationalCncgRun`. -/
theorem rationalCncgRun_converges_zero_tol (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
      resBudget promoSet crossOrgSet y).Nonempty)
    (hb : ∀ i, 1 ≤ b i) (hout : ∀ i, outLim i ≤ 1) (hin : ∀ j, inLim j ≤ 1)
    (hCost : ∀ ⦃i j⦄ (e : ER₀ i j), 0 ≤ resCost e) :
    let tr := P.rationalCncgRun outLim inLim a b resCost resBudget promoSet crossOrgSet Y 0
      hY hZ hb le_rfl
    tr.optY ∈ Y ∧
      tr.optZ ∈ twoModeFeasibleSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost
        resBudget promoSet crossOrgSet tr.optY ∧
      P.toRestructuringNetwork.maxFlowVal tr.optY
        (SplitRestHom.assignment (combinedRestPlan tr.optZ.1 tr.optZ.2)) = tr.optVal ∧
      P.toRestructuringNetwork.optResponseVal
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) tr.optY = tr.optVal ∧
      tr.optVal = P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y ∧
      tr.optVal = P.toRestructuringNetwork.bilevelOptVal Y
        (illicitRestructuringSet outLim inLim (fun i ↦ (a i : ℝ) / (b i : ℝ)) resCost resBudget
          promoSet crossOrgSet) ∧
      (∃ i : Fin (tr.numUpdates + 1), ∃ w π θ,
        P.IsRationalFEwPFeasible outLim inLim a b resCost resBudget promoSet crossOrgSet Y
          (P.rationalFEwPOptVal outLim inLim a b resCost resBudget promoSet crossOrgSet Y)
          (tr.masterY i) w π θ) :=
  (P.rationalCncgRun_isRationalCncgRun hY hZ hb le_rfl).converges_zero_tol P hb hout hin hCost hY hZ

end TwoModeCncgProofs

end ParticipantNetwork

end Papers.arxiv_2011_07093
