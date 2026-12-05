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
public import Papers.arxiv_2011_07093.PartialInfo
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Generic Decision-Dependent Column-and-Constraint Generation and Convergence

Formalizes the generic single-mode decision-dependent column-and-constraint generation (C&CG)
procedure (Algorithm 1, `\label{alg:cncg}`, `main.tex:536-553`), duplicate-visit termination,
finite iteration bound, `ε`-optimality, and exact zero-tolerance convergence (Theorem 4,
`\label{thrm:correct}`, `main.tex:555-562`), together with a concrete decision-dependent
instantiation (`demoNetwork_nonvacuous`), from Kosmas, Sharkey, Mitchell, Maass, and Martin
(`arXiv:2011.07093v4`, updated 2022-12-02), under standard Lean axioms. For `v4`'s two-mode
per-plan master Eq. (23) and Section 4.1 rational shared-`w` master Eqs. (25)–(26), see
`Papers.arxiv_2011_07093.TwoModeAlgorithm`.

## Main declarations

- `CncgIterate`, `initCncgIterate`, `cncgNextIterate`, `CncgTrace`,
  `RestructuringNetwork.IsCncgRun`, `RestructuringNetwork.cncgRun`: relational and executable
  formalizations of generic single-mode decision-dependent C&CG.
- `RestructuringNetwork.IsCncgRun.duplicate_visit_terminates`,
  `RestructuringNetwork.cncg_terminates_le_card`, `RestructuringNetwork.IsCncgRun.eps_optimal`,
  `RestructuringNetwork.IsCncgRun.converges_zero_tol`,
  `RestructuringNetwork.cncgRun_eps_optimal`, `RestructuringNetwork.cncgRun_converges_zero_tol`:
  duplicate-visit termination, finite cardinality bound, `ε`-optimality, and zero-tolerance
  convergence.
- `budgetedTriggeredSet`, `demoNetwork`, `demoY`, `demoZ`, `demoNetwork_nonvacuous`:
  non-degenerate decision-dependent instantiation with optimal flow `2`.

## Source correspondence

- Algorithm 1 (`\label{alg:cncg}`, `main.tex:536-553`) and Theorem 4 (`\label{thrm:correct}`,
  `main.tex:555-562`), generic single-mode setting: `CncgIterate`, `CncgTrace`, `IsCncgRun`,
  `cncgRun`, `cncg_terminates_le_card`, `IsCncgRun.eps_optimal`, `IsCncgRun.converges_zero_tol`,
  `cncgRun_converges_zero_tol` (see `TwoModeAlgorithm.lean` for the `v4` two-mode and rational
  masters).
-/

public section

namespace Papers.arxiv_2011_07093

open Finset

universe u v w

/-! ### Decision-dependent column-and-constraint generation and convergence -/

section CncgAlgorithm

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}

/-- Canonical equivalence between `InterdictionPlan A` and Boolean functions on `Σ x y, A x y`. -/
def interdictionPlanEquivSigma : InterdictionPlan A ≃ ((s : Σ x y, A x y) → Bool) where
  toFun y s := y s.2.2
  invFun f _ _ e := f ⟨_, _, e⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Scoped finite-type instance on `InterdictionPlan A` over finite decidable vertex/arc types. -/
scoped instance instFintypeInterdictionPlan [Fintype V] [DecidableEq V]
    [∀ x x', Fintype (A x x')] [∀ x x', DecidableEq (A x x')] : Fintype (InterdictionPlan A) :=
  Fintype.ofEquiv ((s : Σ x y, A x y) → Bool) interdictionPlanEquivSigma.symm

/-- An outer-loop iterate of the decision-dependent C&CG procedure prior to executing Step 1. -/
structure CncgIterate (V : Type u) (A : V → V → Type v) (AR : V → V → Type w) where
  /-- Current lower bound `L` (`⊥` representing `-∞` at initialization). -/
  lowerBound : WithBot ℝ
  /-- Current upper bound `U` (`none` representing `+∞` at initialization, `some u` once finite). -/
  upperBound : Option ℝ
  /-- Current incumbent interdiction plan `y*`. -/
  incumbentY : InterdictionPlan A
  /-- Current incumbent restructuring plan `z*`. -/
  incumbentZ : RestructuringPlan AR
  /-- Enumerated list of restructuring plans included in the master problem. -/
  plans : List (RestructuringPlan AR)
  /-- The enumerated restructuring plan list is always nonempty. -/
  plans_ne_nil : plans ≠ []

/-- Indexed pool `Fin it.plans.length → RestructuringPlan AR` of enumerated restructuring plans. -/
def CncgIterate.planPool (it : CncgIterate V A AR) :
    Fin it.plans.length → RestructuringPlan AR := it.plans.get

/-- The enumerated plan pool length is always nonzero. -/
instance CncgIterate.instNeZeroPlansLength (it : CncgIterate V A AR) : NeZero it.plans.length :=
  ⟨List.length_pos_iff.2 it.plans_ne_nil |>.ne'⟩

/-- Initial C&CG iterate with `L = ⊥`, `U = none`, `y* = noInterdiction`, `z^1 = noRestructuring`.
-/
def initCncgIterate : CncgIterate V A AR where
  lowerBound := ⊥
  upperBound := none
  incumbentY := noInterdiction
  incumbentZ := noRestructuring
  plans := [noRestructuring]
  plans_ne_nil := List.cons_ne_nil _ _

/-- Pure state update for Steps 2 and 3 of C&CG given master decision `(y, η)` and optimal defender
response `(z, ηHat)`. -/
noncomputable def cncgNextIterate (it : CncgIterate V A AR)
    (y : InterdictionPlan A) (η : ℝ) (z : RestructuringPlan AR) (ηHat : ℝ) :
    CncgIterate V A AR :=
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

@[simp] theorem cncgNextIterate_plans (it : CncgIterate V A AR)
    (y : InterdictionPlan A) (η : ℝ) (z : RestructuringPlan AR) (ηHat : ℝ) :
    (cncgNextIterate it y η z ηHat).plans = it.plans ++ [z] := by
  dsimp [cncgNextIterate]; split_ifs <;> rfl

private theorem cncgNextIterate_none {it : CncgIterate V A AR} (h : it.upperBound = none)
    (y : InterdictionPlan A) (η : ℝ) (z : RestructuringPlan AR) (ηHat : ℝ) :
    (cncgNextIterate it y η z ηHat).upperBound = some ηHat ∧
      (cncgNextIterate it y η z ηHat).incumbentY = y ∧
      (cncgNextIterate it y η z ηHat).incumbentZ = z := by
  dsimp [cncgNextIterate]; rw [h]; split_ifs with ht
  · exact ⟨rfl, rfl, rfl⟩
  · exact False.elim (ht trivial)

private theorem cncgNextIterate_some {it : CncgIterate V A AR} {u : ℝ} (h : it.upperBound = some u)
    (y : InterdictionPlan A) (η : ℝ) (z : RestructuringPlan AR) (ηHat : ℝ) :
    (ηHat < u ∧ (cncgNextIterate it y η z ηHat).upperBound = some ηHat ∧
        (cncgNextIterate it y η z ηHat).incumbentY = y ∧
        (cncgNextIterate it y η z ηHat).incumbentZ = z) ∨
      (u ≤ ηHat ∧ (cncgNextIterate it y η z ηHat).upperBound = some u ∧
        (cncgNextIterate it y η z ηHat).incumbentY = it.incumbentY ∧
        (cncgNextIterate it y η z ηHat).incumbentZ = it.incumbentZ) := by
  dsimp [cncgNextIterate]; rw [h]; split_ifs with hlt
  · exact Or.inl ⟨hlt, rfl, rfl, rfl⟩
  · exact Or.inr ⟨le_of_not_gt hlt, rfl, rfl, rfl⟩

/-- Complete execution trace of a finite run of the C&CG procedure. -/
structure CncgTrace (V : Type u) (A : V → V → Type v) (AR : V → V → Type w) where
  /-- Number of completed Step 2-3 updates prior to termination. -/
  numUpdates : ℕ
  /-- Outer-loop iterates prior to Step 1 at each pass `0, ..., numUpdates`. -/
  iterates : Fin (numUpdates + 1) → CncgIterate V A AR
  /-- Optimal master interdiction plans chosen at Step 1. -/
  masterY : Fin (numUpdates + 1) → InterdictionPlan A
  /-- Optimal master objective values computed at Step 1. -/
  masterObj : Fin (numUpdates + 1) → ℝ
  /-- Optimal defender response plans chosen at Step 2. -/
  responseZ : Fin numUpdates → RestructuringPlan AR
  /-- Optimal defender response values computed at Step 2. -/
  responseObj : Fin numUpdates → ℝ
  /-- Returned optimal interdiction plan `y*`. -/
  optY : InterdictionPlan A
  /-- Returned optimal restructuring plan `z*`. -/
  optZ : RestructuringPlan AR
  /-- Returned objective value `U`. -/
  optVal : ℝ

/-- Total number of outer-loop master solves (`1`-indexed iteration counter at termination). -/
def CncgTrace.numIterations (tr : CncgTrace V A AR) : ℕ := tr.numUpdates + 1

private theorem cncgPrefix_invariants {K : ℕ} {iters : Fin (K + 1) → CncgIterate V A AR}
    {ySeq : Fin K → InterdictionPlan A} {ηSeq : Fin K → ℝ}
    {zSeq : Fin K → RestructuringPlan AR} {rSeq : Fin K → ℝ}
    (h0 : iters 0 = initCncgIterate)
    (hstep : ∀ i : Fin K,
      iters i.succ = cncgNextIterate (iters i.castSucc) (ySeq i) (ηSeq i) (zSeq i) (rSeq i)) :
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
      rw [hstep mFin, cncgNextIterate_plans, List.mem_append]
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
        obtain ⟨hu, hy, hz⟩ := cncgNextIterate_none hNone _ _ _ _
        refine ⟨rSeq mFin, hu, fun i hi ↦ ?_, mFin, Nat.zero_lt_one, hy, hz, rfl⟩
        change (i : ℕ) < 1 at hi; rw [show i = mFin from Fin.ext (Nat.lt_one_iff.1 hi)]
      · obtain ⟨uP, huP, hleP, iP, hiP, hyP, hzP, huEq⟩ := ih (by omega) hmpos
        rcases cncgNextIterate_some (it := iters mFin.castSucc) huP _ _ _ _ with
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

end CncgAlgorithm

namespace RestructuringNetwork

section CncgProofs

variable {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
  [Fintype V] [∀ x x', Fintype (A x x')] [∀ x x', Fintype (AR x x')]
  (N : RestructuringNetwork V A AR)

/-- Relational specification of a valid C&CG execution trace `tr` at tolerance `ε`, covering every
optimal solver tie-breaking choice in Step 1 and Step 2. -/
def IsCncgRun (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (ε : ℝ) (tr : CncgTrace V A AR) : Prop :=
  tr.iterates 0 = initCncgIterate ∧
    (∀ i : Fin (tr.numUpdates + 1),
      (∃ π θ w, N.IsTlfPEwPFeasible Y M B (tr.iterates i).planPool
        (tr.masterObj i) (tr.masterY i) π θ w) ∧
      tr.masterObj i = N.tlfPEwPOptVal Y M B (tr.iterates i).planPool) ∧
    (∀ i : Fin tr.numUpdates,
      (∀ u, (tr.iterates i.castSucc).upperBound = some u → ε < u - tr.masterObj i.castSucc) ∧
      tr.responseZ i ∈ Z (tr.masterY i.castSucc) ∧
      N.maxFlowVal (tr.masterY i.castSucc) (tr.responseZ i) = tr.responseObj i ∧
      tr.responseObj i = N.optResponseVal Z (tr.masterY i.castSucc) ∧
      tr.iterates i.succ = cncgNextIterate (tr.iterates i.castSucc)
        (tr.masterY i.castSucc) (tr.masterObj i.castSucc) (tr.responseZ i) (tr.responseObj i)) ∧
    (tr.iterates (Fin.last tr.numUpdates)).upperBound = some tr.optVal ∧
    tr.optVal - tr.masterObj (Fin.last tr.numUpdates) ≤ ε ∧
    tr.optY = (tr.iterates (Fin.last tr.numUpdates)).incumbentY ∧
    tr.optZ = (tr.iterates (Fin.last tr.numUpdates)).incumbentZ

theorem isCncgRun_def (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ)
    (ε : ℝ) (tr : CncgTrace V A AR) : N.IsCncgRun Y Z M B ε tr ↔
      tr.iterates 0 = initCncgIterate ∧
        (∀ i : Fin (tr.numUpdates + 1),
          (∃ π θ w, N.IsTlfPEwPFeasible Y M B (tr.iterates i).planPool
            (tr.masterObj i) (tr.masterY i) π θ w) ∧
          tr.masterObj i = N.tlfPEwPOptVal Y M B (tr.iterates i).planPool) ∧
        (∀ i : Fin tr.numUpdates,
          (∀ u, (tr.iterates i.castSucc).upperBound = some u → ε < u - tr.masterObj i.castSucc) ∧
          tr.responseZ i ∈ Z (tr.masterY i.castSucc) ∧
          N.maxFlowVal (tr.masterY i.castSucc) (tr.responseZ i) = tr.responseObj i ∧
          tr.responseObj i = N.optResponseVal Z (tr.masterY i.castSucc) ∧
          tr.iterates i.succ = cncgNextIterate (tr.iterates i.castSucc)
            (tr.masterY i.castSucc) (tr.masterObj i.castSucc) (tr.responseZ i) (tr.responseObj i)) ∧
        (tr.iterates (Fin.last tr.numUpdates)).upperBound = some tr.optVal ∧
        tr.optVal - tr.masterObj (Fin.last tr.numUpdates) ≤ ε ∧
        tr.optY = (tr.iterates (Fin.last tr.numUpdates)).incumbentY ∧
        tr.optZ = (tr.iterates (Fin.last tr.numUpdates)).incumbentZ := by rfl

variable {Y : Set (InterdictionPlan A)} {Z : InterdictionPlan A → Set (RestructuringPlan AR)}
  {M : TauCeti.Assignment AR ℝ} {B : InterdictionPlan A → TauCeti.Assignment AR ℝ}

private theorem isCncgRun_plans_subset_pool {ε : ℝ} {tr : CncgTrace V A AR}
    (hrun : N.IsCncgRun Y Z M B ε tr) (hMono : IsMonotonicRestructuring Y Z)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) (j : Fin (tr.numUpdates + 1)) :
    ∀ z ∈ (tr.iterates j).plans, z ∈ allVisitedPool Y Z := by
  cases j with | mk k hk =>
  induction k with
  | zero =>
    change ∀ z ∈ (tr.iterates 0).plans, z ∈ allVisitedPool Y Z
    rw [hrun.1]; intro z hz; simp only [initCncgIterate, List.mem_singleton] at hz; subst hz
    obtain ⟨y₀, hy₀⟩ := hY
    exact mem_allVisitedPool_iff.2 ⟨y₀, hy₀, hMono.noRestructuring_mem hy₀ (hZ y₀ hy₀)⟩
  | succ m ih =>
    let mFin : Fin tr.numUpdates := ⟨m, by omega⟩
    change ∀ z ∈ (tr.iterates mFin.succ).plans, z ∈ allVisitedPool Y Z
    rw [(hrun.2.2.1 mFin).2.2.2.2, cncgNextIterate_plans]
    intro z hz; rcases List.mem_append.1 hz with hl | hr
    · exact ih (by omega) z hl
    · rw [List.mem_singleton.1 hr]; obtain ⟨_, _, _, hfeas⟩ := (hrun.2.1 mFin.castSucc).1
      exact mem_allVisitedPool_iff.2 ⟨_, hfeas.1, (hrun.2.2.1 mFin).2.1⟩

/-- Duplicate-visit termination: if `tr.masterY j = tr.masterY i.castSucc` for `i < j`, then
`tr.responseObj i ≤ tr.masterObj j` and `j = Fin.last tr.numUpdates`. -/
theorem IsCncgRun.duplicate_visit_terminates {ε : ℝ} {tr : CncgTrace V A AR}
    (hrun : N.IsCncgRun Y Z M B ε tr) (hCompat : IsCompatibleBigM Y Z M B) (hε : 0 ≤ ε)
    {i : Fin tr.numUpdates} {j : Fin (tr.numUpdates + 1)}
    (hij : (i : ℕ) < (j : ℕ)) (heq : tr.masterY j = tr.masterY i.castSucc) :
    tr.responseObj i ≤ tr.masterObj j ∧ j = Fin.last tr.numUpdates := by
  obtain ⟨hmemPlans, hincInv⟩ := cncgPrefix_invariants hrun.1 fun m ↦ (hrun.2.2.1 m).2.2.2.2
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hmemPlans i j hij)
  obtain ⟨_, _, _, hfeasj⟩ := (hrun.2.1 j).1; obtain ⟨_, _, _, hfeasi⟩ := (hrun.2.1 i.castSucc).1
  have hle := N.maxFlowVal_projectPlan_le_of_isTlfPEwPFeasible hfeasj idx
  change N.maxFlowVal _ (projectPlan (List.get _ idx) _) ≤ _ at hle
  rw [hidx, heq, hCompat.projectPlan_minIndicatorPlan_eq_self hfeasi.1 (hrun.2.2.1 i).2.1,
    (hrun.2.2.1 i).2.2.1] at hle
  refine ⟨hle, ?_⟩; by_contra hjne
  let jFin : Fin tr.numUpdates :=
    ⟨j, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 j.isLt) fun h ↦ hjne (Fin.ext h)⟩
  have hjEq : jFin.castSucc = j := Fin.ext rfl
  obtain ⟨u, hu, hule, -⟩ := hincInv j (by omega)
  have hnot := (hrun.2.2.1 jFin).1 u (hjEq.symm ▸ hu); rw [hjEq] at hnot
  linarith [hule i hij]

/-- Non-terminating master decisions in any C&CG run are pairwise distinct. -/
theorem IsCncgRun.masterY_injective_before_last {ε : ℝ} {tr : CncgTrace V A AR}
    (hrun : N.IsCncgRun Y Z M B ε tr) (hCompat : IsCompatibleBigM Y Z M B) (hε : 0 ≤ ε) :
    Function.Injective (fun i : Fin tr.numUpdates ↦ tr.masterY i.castSucc) := fun i₁ i₂ heq ↦ by
  rcases lt_trichotomy (i₁ : ℕ) (i₂ : ℕ) with hlt | hEq | hgt
  · have h := congrArg Fin.val (hrun.duplicate_visit_terminates N hCompat hε
      (j := i₂.castSucc) hlt heq.symm).2
    change (i₂ : ℕ) = tr.numUpdates at h; omega
  · exact Fin.ext hEq
  · have h := congrArg Fin.val (hrun.duplicate_visit_terminates N hCompat hε
      (j := i₁.castSucc) hgt heq).2
    change (i₁ : ℕ) = tr.numUpdates at h; omega

/-- Finite convergence bound: every valid C&CG run with `0 ≤ ε` under `IsCompatibleBigM` terminates
in at most `Fintype.card (InterdictionPlan A) + 1` outer-loop master solves. -/
theorem cncg_terminates_le_card [Fintype (InterdictionPlan A)] {ε : ℝ} {tr : CncgTrace V A AR}
    (hrun : N.IsCncgRun Y Z M B ε tr) (hCompat : IsCompatibleBigM Y Z M B) (hε : 0 ≤ ε) :
    tr.numIterations ≤ Fintype.card (InterdictionPlan A) + 1 := by
  have hinj := hrun.masterY_injective_before_last N hCompat hε
  exact Nat.add_le_add_right (by simpa using Fintype.card_le_of_injective _ hinj) 1

/-- `ε`-optimality of C&CG: for any `0 ≤ ε`, upon termination `(optY, optZ, optVal)` is bilevel
feasible and satisfies `0 ≤ optVal - N.tlfFEwPOptVal Y Z M B ≤ ε`. -/
theorem IsCncgRun.eps_optimal {ε : ℝ} {tr : CncgTrace V A AR}
    (hrun : N.IsCncgRun Y Z M B ε tr) (hMono : IsMonotonicRestructuring Y Z)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    tr.optY ∈ Y ∧ tr.optZ ∈ Z tr.optY ∧ N.maxFlowVal tr.optY tr.optZ = tr.optVal ∧
      N.optResponseVal Z tr.optY = tr.optVal ∧ 0 ≤ tr.optVal - N.tlfFEwPOptVal Y Z M B ∧
      tr.optVal - N.tlfFEwPOptVal Y Z M B ≤ ε ∧
      (∃ i : Fin tr.numUpdates, tr.optY = tr.masterY i.castSucc) := by
  have hpos : 0 < tr.numUpdates := by
    by_contra h0; have hub := hrun.2.2.2.1
    rw [show Fin.last tr.numUpdates = 0 from Fin.ext (Nat.eq_zero_of_not_pos h0), hrun.1] at hub
    simp [initCncgIterate] at hub
  obtain ⟨-, hincInv⟩ := cncgPrefix_invariants hrun.1 fun m ↦ (hrun.2.2.1 m).2.2.2.2
  let last := Fin.last tr.numUpdates
  obtain ⟨u, hu, -, iStar, -, hyStar, hzStar, huStar⟩ := hincInv last hpos
  have huOpt : u = tr.optVal := Option.some.inj (hu.symm.trans hrun.2.2.2.1)
  have hyEq : tr.optY = tr.masterY iStar.castSucc := hrun.2.2.2.2.2.1.trans hyStar
  have hzEq : tr.optZ = tr.responseZ iStar := hrun.2.2.2.2.2.2.trans hzStar
  obtain ⟨_, _, _, hfeasi⟩ := (hrun.2.1 iStar.castSucc).1
  have hyMem : tr.optY ∈ Y := hyEq ▸ hfeasi.1
  have hzMem : tr.optZ ∈ Z tr.optY := by rw [hyEq, hzEq]; exact (hrun.2.2.1 iStar).2.1
  have hflowEq : N.maxFlowVal tr.optY tr.optZ = tr.optVal := by
    rw [hyEq, hzEq, (hrun.2.2.1 iStar).2.2.1, ← huStar, huOpt]
  have hrespEq : N.optResponseVal Z tr.optY = tr.optVal := by
    rw [hyEq, ← (hrun.2.2.1 iStar).2.2.2.1, ← huStar, huOpt]
  have hUpper : N.tlfFEwPOptVal Y Z M B ≤ tr.optVal := by
    rw [N.tlfFEwPOptVal_eq_bilevelOptVal hCompat hY hZ, ← hrespEq]; exact N.bilevelOptVal_le hyMem
  have hLower : tr.masterObj last ≤ N.tlfFEwPOptVal Y Z M B := by
    rw [(hrun.2.1 last).2]
    exact N.tlfPEwPOptVal_le_tlfFEwPOptVal
      (fun k ↦ N.isCncgRun_plans_subset_pool hrun hMono hY hZ last _ (List.get_mem _ _)) hY hZ
      fun y hy ↦ ⟨minIndicatorPlan B y, isBigMFeasible_minIndicatorPlan hCompat.1
        (hCompat.2.1 y hy)⟩
  exact ⟨hyMem, hzMem, hflowEq, hrespEq, by linarith, by linarith [hrun.2.2.2.2.1], ⟨iStar, hyEq⟩⟩

/-- Exact convergence at `ε = 0`: every valid C&CG run returns a bilevel-optimal pair `(optY, optZ)`
attaining `tlfFEwPOptVal = bilevelOptVal`, and visits an optimal first-stage solution of the
full-enumeration master problem. -/
theorem IsCncgRun.converges_zero_tol {tr : CncgTrace V A AR} (hrun : N.IsCncgRun Y Z M B 0 tr)
    (hMono : IsMonotonicRestructuring Y Z) (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    tr.optY ∈ Y ∧ tr.optZ ∈ Z tr.optY ∧ N.maxFlowVal tr.optY tr.optZ = tr.optVal ∧
      N.optResponseVal Z tr.optY = tr.optVal ∧ tr.optVal = N.tlfFEwPOptVal Y Z M B ∧
      tr.optVal = N.bilevelOptVal Y Z ∧ (∃ i : Fin (tr.numUpdates + 1), ∃ π θ w,
        N.IsTlfFEwPFeasible Y Z M B (N.tlfFEwPOptVal Y Z M B) (tr.masterY i) π θ w) := by
  obtain ⟨hyMem, hzMem, hflow, hresp, hge, hle, iStar, hiStar⟩ :=
    hrun.eps_optimal N hMono hCompat hY hZ
  have hOptFE : tr.optVal = N.tlfFEwPOptVal Y Z M B := by linarith
  obtain ⟨π, θ, w, hf⟩ := N.exists_isTlfFEwPFeasible_sSup (Z := Z) hyMem hCompat.1 hCompat.2.1
  refine ⟨hyMem, hzMem, hflow, hresp, hOptFE,
    hOptFE.trans (N.tlfFEwPOptVal_eq_bilevelOptVal hCompat hY hZ), iStar.castSucc, π, θ, w, ?_⟩
  rw [← hiStar, ← hOptFE]
  refine ⟨hf.1, hf.2.1, fun z hz ↦ ⟨(hf.2.2 z hz).1.trans ?_, (hf.2.2 z hz).2⟩⟩
  have ⟨y₀, hy₀⟩ := hY; have ⟨z₀, hz₀⟩ := hZ y₀ hy₀
  rw [← hresp]
  refine csSup_le (Set.Nonempty.image _ ⟨z₀, mem_allVisitedPool_iff.2 ⟨y₀, hy₀, hz₀⟩⟩) ?_
  rintro _ ⟨z', hz', rfl⟩
  obtain ⟨y₁, hy₁, hz₁⟩ := mem_allVisitedPool_iff.1 hz'
  exact N.maxFlowVal_le_optResponseVal (hCompat.2.2.2 y₁ hy₁ z' hz₁ tr.optY hyMem)

private noncomputable def step1Choice (it : CncgIterate V A AR)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty) : InterdictionPlan A :=
  Classical.choose (N.exists_opt_tlfPEwP it.planPool hY hCompat.1 hCompat.2.1)

private theorem step1Choice_spec (it : CncgIterate V A AR)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty) :
    ∃ π θ w, N.IsTlfPEwPFeasible Y M B it.planPool (N.tlfPEwPOptVal Y M B it.planPool)
      (N.step1Choice it hCompat hY) π θ w := by
  obtain ⟨π, θ, w, hf, _⟩ := Classical.choose_spec
    (N.exists_opt_tlfPEwP it.planPool hY hCompat.1 hCompat.2.1)
  exact ⟨π, θ, w, hf⟩

private theorem step1Choice_mem (it : CncgIterate V A AR)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty) : N.step1Choice it hCompat hY ∈ Y := by
  obtain ⟨_, _, _, hf⟩ := N.step1Choice_spec it hCompat hY; exact hf.1

private noncomputable def cncgSeqIter (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) : ℕ → CncgIterate V A AR :=
  Nat.rec initCncgIterate fun _ it ↦
    let y := N.step1Choice it hCompat hY
    let z := Classical.choose
      (N.exists_isMaxOn_optResponse (hZ y (N.step1Choice_mem it hCompat hY)))
    cncgNextIterate it y (N.tlfPEwPOptVal Y M B it.planPool) z (N.optResponseVal Z y)

private theorem exists_cncgSeqIter_terminates {ε : ℝ} (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) (hε : 0 ≤ ε) :
    ∃ t : ℕ, ∃ u : ℝ, (N.cncgSeqIter hCompat hY hZ t).upperBound = some u ∧
      u - N.tlfPEwPOptVal Y M B (N.cncgSeqIter hCompat hY hZ t).planPool ≤ ε := by
  classical
  let seq := N.cncgSeqIter hCompat hY hZ
  let ySeq := fun t ↦ N.step1Choice (seq t) hCompat hY
  let zSeq := fun t ↦ Classical.choose
    (N.exists_isMaxOn_optResponse (hZ (ySeq t) (N.step1Choice_mem (seq t) hCompat hY)))
  let card := Fintype.card (InterdictionPlan A)
  obtain ⟨hmemPlans, hubInv⟩ := cncgPrefix_invariants (K := card) (iters := fun i ↦ seq i)
    (ySeq := fun i ↦ ySeq i) (ηSeq := fun i ↦ N.tlfPEwPOptVal Y M B (seq i).planPool)
    (zSeq := fun i ↦ zSeq i) (rSeq := fun i ↦ N.optResponseVal Z (ySeq i)) rfl fun _ ↦ rfl
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (card + 1) ↦ ySeq k) (by simp [card])
  wlog hlt : (a : ℕ) < (b : ℕ) generalizing a b
  · exact this b a hab.symm heq.symm
      (Nat.lt_of_le_of_ne (le_of_not_gt hlt) fun h ↦ hab (Fin.ext h).symm)
  let aFin : Fin card := ⟨a, Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.1 b.isLt)⟩
  obtain ⟨u, hu, hule, -⟩ := hubInv b (by omega)
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 (hmemPlans aFin b hlt)
  obtain ⟨_, _, _, hfeasb⟩ := N.step1Choice_spec (seq b) hCompat hY
  obtain ⟨hza, -, hvala⟩ := Classical.choose_spec
    (N.exists_isMaxOn_optResponse (hZ (ySeq a) (N.step1Choice_mem (seq a) hCompat hY)))
  have hleObj : N.maxFlowVal (ySeq b)
      (projectPlan ((seq b).plans.get idx) (minIndicatorPlan B (ySeq b))) ≤
      N.tlfPEwPOptVal Y M B (seq b).planPool :=
    N.maxFlowVal_projectPlan_le_of_isTlfPEwPFeasible hfeasb idx
  have hyEq : ySeq b = ySeq a := heq.symm
  change (seq b).plans.get idx = zSeq a at hidx
  rw [hidx, hyEq, hCompat.projectPlan_minIndicatorPlan_eq_self
    (N.step1Choice_mem (seq a) hCompat hY) hza, hvala] at hleObj
  exact ⟨b, u, hu, by linarith [hule aFin hlt]⟩

private noncomputable def cncgTermStep (ε : ℝ) (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) (hε : 0 ≤ ε) : ℕ :=
  @Nat.find _ (Classical.decPred _) (N.exists_cncgSeqIter_terminates hCompat hY hZ hε)

private theorem cncgTermStep_spec {ε : ℝ} (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) (hε : 0 ≤ ε) :
    ∃ u : ℝ, (N.cncgSeqIter hCompat hY hZ (N.cncgTermStep ε hCompat hY hZ hε)).upperBound = some u ∧
      u - N.tlfPEwPOptVal Y M B
        (N.cncgSeqIter hCompat hY hZ (N.cncgTermStep ε hCompat hY hZ hε)).planPool ≤ ε :=
  @Nat.find_spec _ (Classical.decPred _) (N.exists_cncgSeqIter_terminates hCompat hY hZ hε)

private theorem cncgTermStep_min {ε : ℝ} (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) (hε : 0 ≤ ε) {m : ℕ}
    (hm : m < N.cncgTermStep ε hCompat hY hZ hε) :
    ¬∃ u : ℝ, (N.cncgSeqIter hCompat hY hZ m).upperBound = some u ∧
      u - N.tlfPEwPOptVal Y M B (N.cncgSeqIter hCompat hY hZ m).planPool ≤ ε :=
  @Nat.find_min _ (Classical.decPred _) (N.exists_cncgSeqIter_terminates hCompat hY hZ hε) m hm

/-- Concrete execution of the C&CG procedure, returning a complete finite `CncgTrace`. -/
noncomputable def cncgRun (Y : Set (InterdictionPlan A))
    (Z : InterdictionPlan A → Set (RestructuringPlan AR))
    (M : TauCeti.Assignment AR ℝ) (B : InterdictionPlan A → TauCeti.Assignment AR ℝ) (ε : ℝ)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty)
    (hZ : ∀ y ∈ Y, (Z y).Nonempty) (hε : 0 ≤ ε) : CncgTrace V A AR :=
  let K := N.cncgTermStep ε hCompat hY hZ hε
  let seq := N.cncgSeqIter hCompat hY hZ
  { numUpdates := K, iterates := fun i ↦ seq i,
    masterY := fun i ↦ N.step1Choice (seq i) hCompat hY,
    masterObj := fun i ↦ N.tlfPEwPOptVal Y M B (seq i).planPool,
    responseZ := fun i ↦ Classical.choose (N.exists_isMaxOn_optResponse
      (hZ _ (N.step1Choice_mem (seq i) hCompat hY))),
    responseObj := fun i ↦ N.optResponseVal Z (N.step1Choice (seq i) hCompat hY),
    optY := (seq K).incumbentY, optZ := (seq K).incumbentZ,
    optVal := Classical.choose (N.cncgTermStep_spec hCompat hY hZ hε) }

/-- The concrete trace `N.cncgRun` satisfies `N.IsCncgRun`. -/
theorem cncgRun_isCncgRun {ε : ℝ} (hCompat : IsCompatibleBigM Y Z M B)
    (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) (hε : 0 ≤ ε) :
    N.IsCncgRun Y Z M B ε (N.cncgRun Y Z M B ε hCompat hY hZ hε) := by
  have hspec := Classical.choose_spec (N.cncgTermStep_spec hCompat hY hZ hε)
  refine ⟨rfl, fun i ↦ ⟨N.step1Choice_spec _ hCompat hY, rfl⟩, fun i ↦ ?_,
    hspec.1, hspec.2, rfl, rfl⟩
  have hmin := N.cncgTermStep_min hCompat hY hZ hε i.isLt
  obtain ⟨hz, -, hval⟩ := Classical.choose_spec (N.exists_isMaxOn_optResponse
    (hZ _ (N.step1Choice_mem (N.cncgSeqIter hCompat hY hZ i) hCompat hY)))
  exact ⟨fun u hu ↦ lt_of_not_ge fun hle ↦ hmin ⟨u, hu, hle⟩, hz, hval, rfl, rfl⟩

/-- `ε`-optimality of the concrete C&CG procedure `N.cncgRun` for any `0 ≤ ε`. -/
theorem cncgRun_eps_optimal {ε : ℝ} (hMono : IsMonotonicRestructuring Y Z)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty)
    (hε : 0 ≤ ε) :
    let tr := N.cncgRun Y Z M B ε hCompat hY hZ hε
    tr.optY ∈ Y ∧ tr.optZ ∈ Z tr.optY ∧ N.maxFlowVal tr.optY tr.optZ = tr.optVal ∧
      N.optResponseVal Z tr.optY = tr.optVal ∧
      0 ≤ tr.optVal - N.tlfFEwPOptVal Y Z M B ∧ tr.optVal - N.tlfFEwPOptVal Y Z M B ≤ ε ∧
      (∃ i : Fin tr.numUpdates, tr.optY = tr.masterY i.castSucc) :=
  (N.cncgRun_isCncgRun hCompat hY hZ hε).eps_optimal N hMono hCompat hY hZ

/-- Exact convergence of the concrete C&CG procedure `N.cncgRun` at zero tolerance (`ε = 0`). -/
theorem cncgRun_converges_zero_tol (hMono : IsMonotonicRestructuring Y Z)
    (hCompat : IsCompatibleBigM Y Z M B) (hY : Y.Nonempty) (hZ : ∀ y ∈ Y, (Z y).Nonempty) :
    let tr := N.cncgRun Y Z M B 0 hCompat hY hZ le_rfl
    tr.optY ∈ Y ∧ tr.optZ ∈ Z tr.optY ∧ N.maxFlowVal tr.optY tr.optZ = tr.optVal ∧
      N.optResponseVal Z tr.optY = tr.optVal ∧ tr.optVal = N.tlfFEwPOptVal Y Z M B ∧
      tr.optVal = N.bilevelOptVal Y Z ∧ (∃ i : Fin (tr.numUpdates + 1), ∃ π θ w,
        N.IsTlfFEwPFeasible Y Z M B (N.tlfFEwPOptVal Y Z M B) (tr.masterY i) π θ w) :=
  (N.cncgRun_isCncgRun hCompat hY hZ le_rfl).converges_zero_tol N hMono hCompat hY hZ

end CncgProofs

end RestructuringNetwork

/-! ### Budget-triggered restructuring families and non-degenerate instantiation -/

section ConcreteInstantiation

/-- Decision-dependent restructuring family constrained by a nonnegative knapsack budget `budget`
and arc-level eligibility triggers `0 < B y e`. -/
def budgetedTriggeredSet {V : Type u} {A : V → V → Type v} {AR : V → V → Type w}
    [Fintype V] [∀ x x', Fintype (AR x x')] (cost : TauCeti.Assignment AR ℝ) (budget : ℝ)
    (B : InterdictionPlan A → TauCeti.Assignment AR ℝ) (y : InterdictionPlan A) :
    Set (RestructuringPlan AR) :=
  {z | (∑ i, ∑ j, ∑ e : AR i j, cost e * indicator (z e) ≤ budget) ∧
    ∀ ⦃i j⦄ (e : AR i j), z e = true → 0 < B y e}

/-- For nonnegative costs, `budgetedTriggeredSet` is monotonic and compatible with `(M, B)`. -/
theorem budgetedTriggeredSet_monotonic_and_compatible
    {V : Type u} {A : V → V → Type v} {AR : V → V → Type w} [Fintype V] [∀ x x', Fintype (AR x x')]
    {Y : Set (InterdictionPlan A)} {cost M : TauCeti.Assignment AR ℝ} {budget : ℝ}
    {B : InterdictionPlan A → TauCeti.Assignment AR ℝ}
    (hcost : ∀ ⦃i j⦄ (e : AR i j), 0 ≤ cost e) (hbudget : 0 ≤ budget)
    (hM : ∀ ⦃i j⦄ (e : AR i j), 0 < M e)
    (hBM : ∀ y ∈ Y, ∀ ⦃i j⦄ (e : AR i j), B y e ≤ M e) :
    (∀ y, noRestructuring ∈ budgetedTriggeredSet cost budget B y) ∧
      IsMonotonicRestructuring Y (budgetedTriggeredSet cost budget B) ∧
      IsCompatibleBigM Y (budgetedTriggeredSet cost budget B) M B := by
  refine ⟨fun y ↦ ⟨by simp [hbudget], fun _ _ _ h ↦ by simp at h⟩, ?_, hM, hBM,
    fun _ _ _ hz _ _ e he ↦ hz.2 e he, fun _ _ z hz _ _ ↦ ⟨?_, fun _ _ e he ↦ ?_⟩⟩
  · rw [isMonotonicRestructuring_iff]; intro y _ z hz z' hle
    refine ⟨(Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (indicator_mono (hle e)) (hcost e)).trans hz.1, fun _ _ e he ↦ ?_⟩
    have h := hle e; rw [he] at h; exact hz.2 e (Bool.eq_true_of_true_le h)
  · exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun e _ ↦
      mul_le_mul_of_nonneg_left (indicator_mono (projectPlan_le_left z _ i j e))
        (hcost e)).trans hz.1
  · rw [projectPlan_apply, Bool.and_eq_true] at he
    exact (minIndicatorPlan_eq_true_iff B _ e).1 he.2

/-- Original arc family of the three-vertex demonstration network: `0 → 1` and `1 → 2`. -/
abbrev DemoOrigArc (i j : Fin 3) : Type := PLift ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))

/-- Restructurable arc family of the three-vertex demonstration network: bypass arc `0 → 2`. -/
abbrev DemoRestArc (i j : Fin 3) : Type := PLift (i = 0 ∧ j = 2)

/-- Three-vertex `RestructuringNetwork` with capacity-`5` path `0 → 1 → 2` and capacity-`2`
restructurable bypass `0 → 2`. -/
def demoNetwork : RestructuringNetwork (Fin 3) DemoOrigArc DemoRestArc where
  origCap _ _ _ := 5
  restCap _ _ _ := 2
  origCap_nonneg _ _ _ := by norm_num
  restCap_nonneg _ _ _ := by norm_num
  source := 0
  sink := 2
  source_ne_sink := by decide

/-- Feasible interdiction plans interdicting at most one arc on `demoNetwork`. -/
def demoY : Set (InterdictionPlan DemoOrigArc) :=
  {y | ∑ i, ∑ j, ∑ e : DemoOrigArc i j, indicator (y e) ≤ 1}

/-- Decision-dependent trigger counting interdicted original arcs on `demoNetwork`. -/
def demoB (y : InterdictionPlan DemoOrigArc) : TauCeti.Assignment DemoRestArc ℝ :=
  fun _ _ _ ↦ ∑ i, ∑ j, ∑ e : DemoOrigArc i j, indicator (y e)

/-- Unit Big-`M` bound matching the attacker budget on `demoNetwork`. -/
def demoM : TauCeti.Assignment DemoRestArc ℝ := fun _ _ _ ↦ 1

/-- Decision-dependent defender restructuring family on `demoNetwork`. -/
def demoZ : InterdictionPlan DemoOrigArc → Set (RestructuringPlan DemoRestArc) :=
  budgetedTriggeredSet (fun _ _ _ ↦ 1) 1 demoB

/-- Joint non-vacuity and positive-flow check: `(demoNetwork, demoY, demoZ, demoM, demoB)`
inhabits `IsMonotonicRestructuring` and `IsCompatibleBigM` with `demoZ` strictly depending on `y`
and strictly positive bilevel optimum `2 ≤ demoNetwork.bilevelOptVal demoY demoZ`. -/
theorem demoNetwork_nonvacuous :
    demoY.Nonempty ∧ (∀ y ∈ demoY, (demoZ y).Nonempty) ∧
      IsMonotonicRestructuring demoY demoZ ∧ IsCompatibleBigM demoY demoZ demoM demoB ∧
      demoZ noInterdiction ≠ demoZ (fun i j _ ↦ decide (i = 0 ∧ j = 1)) ∧
      2 ≤ demoNetwork.bilevelOptVal demoY demoZ := by
  have ⟨h0, hMono, hCompat⟩ := budgetedTriggeredSet_monotonic_and_compatible
    (Y := demoY) (cost := fun _ _ _ ↦ 1) (M := demoM) (budget := 1) (B := demoB)
    (fun _ _ _ ↦ by norm_num) (by norm_num) (fun _ _ _ ↦ by dsimp [demoM]; norm_num)
    (fun _ hy _ _ _ ↦ hy)
  have hy0 : (noInterdiction : InterdictionPlan DemoOrigArc) ∈ demoY := by simp [demoY]
  let a01 : DemoOrigArc 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let a12 : DemoOrigArc 1 2 := ⟨Or.inr ⟨rfl, rfl⟩⟩
  let r02 : DemoRestArc 0 2 := ⟨⟨rfl, rfl⟩⟩
  let y₁ : InterdictionPlan DemoOrigArc := fun i j _ ↦ decide (i = 0 ∧ j = 1)
  let zFull : RestructuringPlan DemoRestArc := fun _ _ _ ↦ true
  have hzNot : zFull ∉ demoZ noInterdiction := fun hz ↦ by
    have hpos := hz.2 r02 rfl; simp [demoB] at hpos
  have hzBudget : ∑ i, ∑ j, ∑ e : DemoRestArc i j, (1 : ℝ) * indicator (zFull e) ≤ 1 := by
    rw [Fintype.sum_eq_single 0 fun i hi ↦ sum_eq_zero fun _ _ ↦ sum_eq_zero fun e _ ↦
        False.elim (hi e.down.1),
      Fintype.sum_eq_single 2 fun j hj ↦ sum_eq_zero fun e _ ↦ False.elim (hj e.down.2),
      Fintype.sum_eq_single r02 fun e he ↦ False.elim (he (Subsingleton.elim _ _))]
    simp [zFull]
  have hTrigOfTrue : ∀ {y : InterdictionPlan DemoOrigArc} {i j : Fin 3} (e : DemoOrigArc i j),
      y e = true → ∀ ⦃u v⦄ (r : DemoRestArc u v), 0 < demoB y r := fun {y i j} e hye _ _ _ ↦ by
    dsimp [demoB]
    have h1 : indicator (y e) ≤ ∑ a : DemoOrigArc i j, indicator (y a) :=
      single_le_sum (fun a _ ↦ indicator_nonneg (y a)) (mem_univ e)
    have h2 : ∑ a : DemoOrigArc i j, indicator (y a) ≤
        ∑ b : Fin 3, ∑ a : DemoOrigArc i b, indicator (y a) :=
      single_le_sum (f := fun b ↦ ∑ a : DemoOrigArc i b, indicator (y a))
        (fun _ _ ↦ sum_nonneg fun a _ ↦ indicator_nonneg (y a)) (mem_univ j)
    have h3 : ∑ b : Fin 3, ∑ a : DemoOrigArc i b, indicator (y a) ≤
        ∑ c : Fin 3, ∑ b : Fin 3, ∑ a : DemoOrigArc c b, indicator (y a) :=
      single_le_sum (f := fun c ↦ ∑ b : Fin 3, ∑ a : DemoOrigArc c b, indicator (y a))
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun a _ ↦ indicator_nonneg (y a)) (mem_univ i)
    rw [hye, indicator_true] at h1; exact lt_of_lt_of_le zero_lt_one (h1.trans (h2.trans h3))
  have hzMem : zFull ∈ demoZ y₁ := ⟨hzBudget, fun _ _ r _ ↦ hTrigOfTrue a01 (by decide) r⟩
  refine ⟨⟨noInterdiction, hy0⟩, fun y _ ↦ ⟨noRestructuring, h0 y⟩, hMono, hCompat,
    fun hEq ↦ hzNot (hEq ▸ hzMem), demoNetwork.le_bilevelOptVal ⟨_, hy0⟩ fun y _ ↦ ?_⟩
  by_cases hboth : y a01 = false ∧ y a12 = false
  · obtain ⟨S, hs, ht, hcut⟩ := demoNetwork.exists_minCut_eq_maxFlowVal y noRestructuring
    change (0 : Fin 3) ∈ S at hs; change (2 : Fin 3) ∉ S at ht
    refine le_trans ?_ (demoNetwork.maxFlowVal_le_optResponseVal (h0 y))
    rw [hcut]; by_cases h1 : (1 : Fin 3) ∈ S
    · have hcap : (2 : ℝ) ≤ demoNetwork.effectiveCap y noRestructuring (Sum.inl a12) := by
        simp [demoNetwork, hboth.2]; norm_num
      refine hcap.trans ?_
      convert TauCeti.apply_le_arrowSum (demoNetwork.effectiveCap_nonneg y noRestructuring)
        h1 (mem_compl.2 ht) (Sum.inl a12)
    · have hcap : (2 : ℝ) ≤ demoNetwork.effectiveCap y noRestructuring (Sum.inl a01) := by
        simp [demoNetwork, hboth.1]; norm_num
      refine hcap.trans ?_
      convert TauCeti.apply_le_arrowSum (demoNetwork.effectiveCap_nonneg y noRestructuring)
        hs (mem_compl.2 h1) (Sum.inl a01)
  · have hzY : zFull ∈ demoZ y := ⟨hzBudget, fun _ _ r _ ↦ by
      cases h1 : y a01
      · cases h2 : y a12
        · exact False.elim (hboth ⟨h1, h2⟩)
        · exact hTrigOfTrue a12 h2 r
      · exact hTrigOfTrue a01 h1 r⟩
    obtain ⟨S, hs, ht, hcut⟩ := demoNetwork.exists_minCut_eq_maxFlowVal y zFull
    change (0 : Fin 3) ∈ S at hs; change (2 : Fin 3) ∉ S at ht
    refine le_trans ?_ (demoNetwork.maxFlowVal_le_optResponseVal hzY); rw [hcut]
    have hcap : (2 : ℝ) ≤ demoNetwork.effectiveCap y zFull (Sum.inr r02) := by
      simp [demoNetwork, zFull]
    refine hcap.trans ?_
    convert TauCeti.apply_le_arrowSum (demoNetwork.effectiveCap_nonneg y zFull)
      hs (mem_compl.2 ht) (Sum.inr r02)

end ConcreteInstantiation

end Papers.arxiv_2011_07093
