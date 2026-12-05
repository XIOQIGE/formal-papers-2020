/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo, Adriano Festa, Luciano
   Marzufero, "A hybrid control framework for an optimal visiting problem", arXiv:2012.07705v1,
   https://arxiv.org/abs/2012.07705, DOI: https://doi.org/10.1016/j.ifacol.2021.08.505. Original
   paper copyright (c) 2020 Fabio Bagagiolo, Adriano Festa, Luciano Marzufero, licensed under CC BY
   4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2012_07705.OptimalStopping

/-!
# Hybrid Switching Relaxation and Hierarchical Optimal Stopping (Propositions 3 and 4)

Formalization of Sections 2.1, 2.2, and 2.4 (`arXiv:2012.07705`) connecting the hybrid switching
relaxation of the optimal visiting problem with the backward family of time-dependent optimal
stopping problems:
1. **Discrete modes & target-distance switching cost (Section 2.1, lines 208–278)**:
   `terminalMode`, `switchingSuccessors` (`\mathcal{I}_p`), `remainingTargets`,
   `targetSwitchIndicator` (`\chi_j(p, p')`), and `targetDistanceSwitchingCost`.
2. **Admissible switching schedules and value functions (`\mathcal{U}_{(p, t)}`,
   `\eqref{eq:V-switching}`)**:
   `SwitchingSchedule`, `SwitchingSchedule.IsStrict`, `switchingCost`, `switchingValue`, and
   `strictSwitchingValue`, together with strict-vs-weak schedule comparison.
3. **Hierarchical optimal stopping family (`\eqref{primocosto}`–`\eqref{funzionivaloritimep}`)**:
   `hierarchicalStoppingValue` (`V_p`) defined by backward well-founded recursion on
   `remainingTargets p`, and `switchingObstacle` (`\psi_p`, `\eqref{costopsi}`).
4. **Equivalence (`Proposition 4`) without `C`-boundedness, Repaired Regularity
   (`Proposition 3`), and Unbounded-Cost Counterexample**:
   `hierarchicalStoppingValue_nonneg`, `switchingObstacle_nonneg`, `switchingValue_eq_sInf_step`,
   and `switchingValue_eq_hierarchicalStoppingValue` (`V(x, t, p) = V_p(x, t)` for general
   nonnegative `C`, including `targetDistanceSwitchingCost`), repaired `BUC` regularity under
   explicit `hC_bdd` (`isBoundedUniformContinuousOn_hierarchicalStoppingValue`,
   `isBoundedUniformContinuousOn_switchingValue`), and formal disproofs of Proposition 3 for
   `targetDistanceSwitchingCost` (`switchingValue_targetDistanceSwitchingCost_ge`,
   `not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost`,
   `not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost`).

## Main declarations

* `terminalMode`, `switchingSuccessors`, `remainingTargets`,
  `remainingTargets_lt_of_mem_switchingSuccessors`,
  `nonempty_switchingSuccessors_of_ne_terminalMode`
* `targetSwitchIndicator`, `targetDistanceSwitchingCost`, `targetDistanceSwitchingCost_nonneg`,
  `lipschitzWith_targetDistanceSwitchingCost`
* `SwitchingSchedule`, `SwitchingSchedule.numSwitches`, `SwitchingSchedule.IsStrict`,
  `switchingCost`, `switchingValue`, `strictSwitchingValue`
* `hierarchicalStoppingValue`, `switchingObstacle`, `hierarchicalStoppingValue_nonneg`,
  `switchingObstacle_nonneg`
* `isBoundedUniformContinuousOn_hierarchicalStoppingValue`,
  `isBoundedUniformContinuousOn_switchingValue`
* `switchingValue_eq_sInf_step`, `switchingValue_eq_hierarchicalStoppingValue`
* `modeDriftBound`, `switchingValue_targetDistanceSwitchingCost_ge`,
  `infDist_le_switchingObstacle_terminal`,
  `not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost`,
  `not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost`

## Source correspondence

From `IFACProc_definitiva.tex` (`arXiv:2012.07705`, Sections 2.1,
2.2, and 2.4):
* Discrete state space `\mathcal{I} = \{0, 1\}^N`, `\bar{p}`, `\mathcal{I}_p`, switching cost
  `C(x, p, p')`, and value function `V(x, t, p)` (`\eqref{eq:V-switching}`, lines 208–278):
  `terminalMode`, `switchingSuccessors`, `targetDistanceSwitchingCost`, `SwitchingSchedule`,
  `switchingCost`, `switchingValue`.
* Hierarchical optimal stopping family `V_p(x, t)` and obstacle `\psi_p(x, t)`
  (`\eqref{primocosto}`–`\eqref{funzionivaloritimep}`, `\eqref{costopsi}`, lines 280–305,
  1036–1047): `hierarchicalStoppingValue`, `switchingObstacle`.
* Proposition 3 (`\label{cont1}`, lines 1026–1047): repaired under bounded `C` as
  `isBoundedUniformContinuousOn_hierarchicalStoppingValue` and
  `isBoundedUniformContinuousOn_switchingValue`; refuted without bounded `C` by
  `not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost` and
  `not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost`.
* Proposition 4 (`\label{dynprog}`, lines 1049–1107):
  `switchingValue_eq_sInf_step` and `switchingValue_eq_hierarchicalStoppingValue` (proved without
  boundedness or uniform continuity of `C`).

## Formalization Notes

Section 2.1 (`IFACProc_definitiva.tex`, lines 267–273) assumes `C \ge 0` is uniformly continuous
in `x \in \mathbb{R}^d` without assuming `C` is bounded, and illustrates it with the unbounded
target-distance switching cost `C(x, p, p') = \sum_{j=1}^N \chi_j(p, p') d(x, \mathcal{T}_j)`
(line 268). For any `d \ge 1`, nonempty compact targets `\mathcal{T}_j`, and `p \neq \bar{p}`,
both `V(\cdot, \cdot, p)` and `V_p` grow at least linearly as `\|x\| \to \infty` and therefore do
not belong to `\mathrm{BUC}(\mathbb{R}^d \times [0, T])`, contrary to Proposition 3
(`\label{cont1}`, lines 1026–1047). Proposition 3 holds once spatial boundedness `hC_bdd` of `C` is
added, whereas Proposition 4 (`\label{dynprog}`, lines 1049–1107) holds for general nonnegative
`C` without `hC_bdd`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2012_07705

local notation "Euc " n:max => EuclideanSpace ℝ (Fin n)

/-! ### Section 1: Discrete Modes, Successors, and Target-Distance Switching Cost -/

section DiscreteModes

/-- Terminal all-targets-visited discrete state `\bar{p} = (1, \dots, 1) \in \{0, 1\}^N`. -/
def terminalMode (N : ℕ) : Fin N → Fin 2 := fun _ ↦ 1

theorem terminalMode_def (N : ℕ) : terminalMode N = fun _ ↦ (1 : Fin 2) := rfl

@[simp] theorem terminalMode_apply (N : ℕ) (i : Fin N) : terminalMode N i = 1 := rfl

/-- Admissible switching destinations `\mathcal{I}_p` from discrete state `p \in \{0, 1\}^N`
(lines 245–248): entries equal to `1` are preserved and at least one `0` becomes `1`. -/
def switchingSuccessors {N : ℕ} (p : Fin N → Fin 2) : Set (Fin N → Fin 2) :=
  {p' | (∀ i, p i = 1 → p' i = 1) ∧ ∃ l, p l = 0 ∧ p' l = 1}

theorem switchingSuccessors_def {N : ℕ} (p : Fin N → Fin 2) :
    switchingSuccessors p = {p' | (∀ i, p i = 1 → p' i = 1) ∧ ∃ l, p l = 0 ∧ p' l = 1} := rfl

/-- Number of unvisited targets `N - \sum_i p^i` remaining in discrete state `p`. -/
def remainingTargets {N : ℕ} (p : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ p i = 0).card

@[simp] theorem switchingSuccessors_terminalMode (N : ℕ) :
    switchingSuccessors (terminalMode N) = ∅ := by
  ext p'; simp [switchingSuccessors_def]

@[simp] theorem remainingTargets_terminalMode (N : ℕ) :
    remainingTargets (terminalMode N) = 0 := by
  simp [remainingTargets]

theorem remainingTargets_eq_zero_iff {N : ℕ} (p : Fin N → Fin 2) :
    remainingTargets p = 0 ↔ p = terminalMode N := by
  rw [remainingTargets, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; ext i; have hi := h (Finset.mem_univ i)
    match hpi : p i with
    | 0 => exact absurd hpi hi
    | 1 => rfl
  · rintro rfl i _; simp

theorem remainingTargets_lt_of_mem_switchingSuccessors {N : ℕ} {p p' : Fin N → Fin 2}
    (hp' : p' ∈ switchingSuccessors p) : remainingTargets p' < remainingTargets p := by
  obtain ⟨hpres, l, hpl, hp'l⟩ := hp'
  refine Finset.card_lt_card ⟨fun i hi ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    match hpi : p i with
    | 0 => rfl
    | 1 =>
      have := hpres i hpi; rw [hi] at this; exact absurd this (by decide)
  · have hl_mem : l ∈ Finset.univ.filter (fun i : Fin N ↦ p i = 0) := by simp [hpl]
    have hl_mem' := hsub hl_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp'l] at hl_mem'
    exact absurd hl_mem' (by decide)

theorem terminalMode_mem_switchingSuccessors {N : ℕ} {p : Fin N → Fin 2}
    (hp : p ≠ terminalMode N) : terminalMode N ∈ switchingSuccessors p := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  by_contra hall; push Not at hall
  apply hp; ext i
  match hpi : p i with
  | 0 => exact absurd rfl (hall i hpi)
  | 1 => rfl

theorem nonempty_switchingSuccessors_of_ne_terminalMode {N : ℕ} {p : Fin N → Fin 2}
    (hp : p ≠ terminalMode N) : (switchingSuccessors p).Nonempty :=
  ⟨terminalMode N, terminalMode_mem_switchingSuccessors hp⟩

/-- Indicator `\chi_j(p, p')` equal to `1` when target `j` is newly discarded (`p^j \neq p'^j`)
and `0` otherwise (lines 269–273). -/
def targetSwitchIndicator {N : ℕ} (p p' : Fin N → Fin 2) (j : Fin N) : ℝ :=
  if p j = p' j then 0 else 1

/-- Example target-distance switching cost
`C(x, p, p') = \sum_{j=1}^N \chi_j(p, p') d(x, \mathcal{T}_j)` (line 268). -/
noncomputable def targetDistanceSwitchingCost {d N : ℕ}
    (targets : Fin N → Set (Euc d)) (x : Euc d) (p p' : Fin N → Fin 2) : ℝ :=
  ∑ j : Fin N, targetSwitchIndicator p p' j * Metric.infDist x (targets j)

theorem targetDistanceSwitchingCost_nonneg {d N : ℕ}
    (targets : Fin N → Set (Euc d)) (x : Euc d) (p p' : Fin N → Fin 2) :
    0 ≤ targetDistanceSwitchingCost targets x p p' := by
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ Metric.infDist_nonneg
  dsimp [targetSwitchIndicator]; split_ifs <;> norm_num

theorem lipschitzWith_targetDistanceSwitchingCost {d N : ℕ}
    {targets : Fin N → Set (Euc d)} (_hne : ∀ j, (targets j).Nonempty)
    (p p' : Fin N → Fin 2) :
    LipschitzWith (N : NNReal) (fun x : Euc d ↦ targetDistanceSwitchingCost targets x p p') := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc dist (targetDistanceSwitchingCost targets x p p')
        (targetDistanceSwitchingCost targets y p p')
      = |∑ j : Fin N, targetSwitchIndicator p p' j *
          (Metric.infDist x (targets j) - Metric.infDist y (targets j))| := by
        rw [Real.dist_eq, targetDistanceSwitchingCost, targetDistanceSwitchingCost,
          ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin N, |targetSwitchIndicator p p' j *
          (Metric.infDist x (targets j) - Metric.infDist y (targets j))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin N, dist x y := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hind : |targetSwitchIndicator p p' j| ≤ 1 := by
          dsimp [targetSwitchIndicator]; split_ifs <;> norm_num
        have hdist : |Metric.infDist x (targets j) - Metric.infDist y (targets j)| ≤ dist x y :=
          abs_sub_le_iff.mpr
            ⟨by linarith only [Metric.infDist_le_infDist_add_dist
                  (x := x) (y := y) (s := targets j)],
             by linarith only [Metric.infDist_le_infDist_add_dist
                  (x := y) (y := x) (s := targets j), dist_comm x y]⟩
        exact (mul_le_mul hind hdist (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = (N : ℝ) * dist x y := by simp

end DiscreteModes

/-! ### Section 2: Admissible Switching Schedules, Costs, and Value Functions -/

section SwitchingControl

/-- Discrete switching schedule `(m, t_1, \dots, t_m, p_1, \dots, p_{m-1})` from `(p, t)` to
`\bar{p} = terminalMode N` on `[t, T]` with monotone switching times
`t \le t_1 \le \dots \le t_m \le T` and `p_{j+1} \in \mathcal{I}_{p_j}` (lines 251–259, 1076). -/
inductive SwitchingSchedule (N : ℕ) : (Fin N → Fin 2) → ℝ → ℝ → Type
  | done {t T : ℝ} (htT : t ≤ T) : SwitchingSchedule N (terminalMode N) t T
  | step {p p₁ : Fin N → Fin 2} {t t₁ T : ℝ}
      (hp₁ : p₁ ∈ switchingSuccessors p) (htt₁ : t ≤ t₁)
      (rest : SwitchingSchedule N p₁ t₁ T) : SwitchingSchedule N p t T

/-- Number of mode switches `m` in a `SwitchingSchedule`. -/
def SwitchingSchedule.numSwitches {N : ℕ} {p : Fin N → Fin 2} {t T : ℝ} :
    SwitchingSchedule N p t T → ℕ
  | .done _ => 0
  | .step _ _ rest => rest.numSwitches + 1

/-- Every `SwitchingSchedule` starts at a time `t ≤ T`. -/
theorem SwitchingSchedule.le_horizon {N : ℕ} {p : Fin N → Fin 2} {t T : ℝ} :
    SwitchingSchedule N p t T → t ≤ T
  | .done htT => htT
  | .step _ htt₁ rest => htt₁.trans rest.le_horizon

/-- The number of switches in any schedule from `p` is bounded by `remainingTargets p`. -/
theorem SwitchingSchedule.numSwitches_le_remainingTargets {N : ℕ} {p : Fin N → Fin 2} {t T : ℝ} :
    ∀ sched : SwitchingSchedule N p t T, sched.numSwitches ≤ remainingTargets p
  | .done _ => Nat.zero_le _
  | .step hp₁ _ rest =>
    Nat.succ_le_of_lt
      (lt_of_le_of_lt rest.numSwitches_le_remainingTargets
        (remainingTargets_lt_of_mem_switchingSuccessors hp₁))

/-- Strict-time switching schedule `t \le t_1 < t_2 < \dots < t_m \le T` (line 251). -/
def SwitchingSchedule.IsStrict {N : ℕ} {p : Fin N → Fin 2} {t T : ℝ} :
    SwitchingSchedule N p t T → Prop
  | .done _ => True
  | .step _ _ (.done _) => True
  | .step (t₁ := t₁) _ _ (rest@(.step (t₁ := t₂) _ _ _)) => t₁ < t₂ ∧ rest.IsStrict

/-- Total discounted hybrid switching cost `J(x, t, p, (\alpha, q))` along a controlled
piecewise-ODE trajectory `\eqref{eq_stato}` (lines 262–265). -/
noncomputable def switchingCost {d m N : ℕ}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (x : Euc d) (t : ℝ) {p : Fin N → Fin 2}
    (α : ℝ → Euc m) : SwitchingSchedule N p t T → ℝ
  | .done _ => 0
  | .step (p := p) (p₁ := p₁) (t := t) (t₁ := t₁) _ _ rest =>
    (∫ s in t..t₁, Real.exp (-«λ» * (s - t)) *
        ℓ (trajectory (fun z a ↦ f z a p) T x t α s) (α s) p s) +
      Real.exp (-«λ» * (t₁ - t)) *
        (C (trajectory (fun z a ↦ f z a p) T x t α t₁) p p₁ +
          switchingCost f ℓ C T «λ» (trajectory (fun z a ↦ f z a p) T x t α t₁) t₁ α rest)

/-- Optimal switching value function `V(x, t, p) = \inf_{u \in \mathcal{U}_{(p, t)}} J(x, t, p, u)`
(`\eqref{eq:V-switching}`). -/
noncomputable def switchingValue {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (x : Euc d) (t : ℝ) (p : Fin N → Fin 2) : ℝ :=
  sInf {v : ℝ | ∃ (α : ℝ → Euc m) (sched : SwitchingSchedule N p t T),
    α ∈ admissibleControls A ∧ v = switchingCost f ℓ C T «λ» x t α sched}

/-- Strict-instant switching value function over schedules with
`t \le t_1 < t_2 < \dots < t_m \le T`. -/
noncomputable def strictSwitchingValue {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (x : Euc d) (t : ℝ) (p : Fin N → Fin 2) : ℝ :=
  sInf {v : ℝ | ∃ (α : ℝ → Euc m) (sched : SwitchingSchedule N p t T),
    α ∈ admissibleControls A ∧ sched.IsStrict ∧ v = switchingCost f ℓ C T «λ» x t α sched}

/-- At the terminal horizon `t = T` with `N = 2` and `p = (0, 0)`, no two-switch strict schedule
`T \le t_1 < t_2 \le T` exists, whereas weak two-switch schedules `T \le t_1 \le t_2 \le T` exist.
-/
theorem not_exists_strictSchedule_terminal_two {T : ℝ} :
    ¬ ∃ sched : SwitchingSchedule 2 (fun _ : Fin 2 ↦ (0 : Fin 2)) T T,
      sched.numSwitches = 2 ∧ sched.IsStrict := by
  suffices h : ∀ (p₀ : Fin 2 → Fin 2) (sched : SwitchingSchedule 2 p₀ T T),
      p₀ = (fun _ : Fin 2 ↦ (0 : Fin 2)) → sched.numSwitches = 2 → ¬ sched.IsStrict from
    fun ⟨sched, hnum, hs⟩ ↦ h _ sched rfl hnum hs
  intro p₀ sched hp₀ hnum hstrict
  cases sched with
  | done _ => simp [SwitchingSchedule.numSwitches] at hnum
  | @step _ p₁ _ t₁ _ hp₁ htt₁ rest =>
    cases rest with
    | done _ => simp [SwitchingSchedule.numSwitches] at hnum
    | @step _ p₂ _ t₂ _ hp₂ htt₂ rest₂ =>
      have ht₁T := rest₂.le_horizon
      rw [SwitchingSchedule.IsStrict.eq_def] at hstrict
      simp only at hstrict
      linarith only [htt₁, htt₂, ht₁T, hstrict.1]

/-- For `t ≤ T` and `p ≠ terminalMode N`, a single-step strict schedule jumping directly to
`terminalMode N` at time `t` always exists. -/
noncomputable def directTerminalSchedule {N : ℕ} {p : Fin N → Fin 2}
    (hp : p ≠ terminalMode N) {t T : ℝ} (htT : t ≤ T) : SwitchingSchedule N p t T :=
  .step (terminalMode_mem_switchingSuccessors hp) le_rfl (.done htT)

theorem directTerminalSchedule_isStrict {N : ℕ} {p : Fin N → Fin 2}
    (hp : p ≠ terminalMode N) {t T : ℝ} (htT : t ≤ T) :
    (directTerminalSchedule hp htT).IsStrict := by
  rw [directTerminalSchedule, SwitchingSchedule.IsStrict.eq_def]
  trivial

/-- Nonnegativity of `switchingCost` when `ℓ ≥ 0` and `C ≥ 0`. -/
theorem switchingCost_nonneg {d m N : ℕ} {A : Set (Euc m)}
    {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
    {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
    {C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ}
    {T «λ» : ℝ}
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nn : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    {x : Euc d} {t : ℝ} (ht0 : 0 ≤ t) {p : Fin N → Fin 2}
    {α : ℝ → Euc m} (hα : α ∈ admissibleControls A) :
    ∀ sched : SwitchingSchedule N p t T, 0 ≤ switchingCost f ℓ C T «λ» x t α sched
  | .done _ => le_rfl
  | .step (p := p) (p₁ := p₁) (t := t) (t₁ := t₁) hp₁ htt₁ rest => by
    simp only [switchingCost]
    have ht₁T := rest.le_horizon
    refine add_nonneg (intervalIntegral.integral_nonneg htt₁ fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hℓ_nn _ _ (hα.2 (ht0.trans hs.1)) p _
        ⟨ht0.trans hs.1, hs.2.trans ht₁T⟩))
      (mul_nonneg (Real.exp_nonneg _) (add_nonneg (hC_nn _ p p₁ hp₁)
        (switchingCost_nonneg hℓ_nn hC_nn (ht0.trans htt₁) hα rest)))

/-- Nonemptiness of the admissible switching cost set for any `t ≤ T`. -/
theorem nonempty_switchingCost {d m N : ℕ} {A : Set (Euc m)}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (hA_ne : A.Nonempty) (x : Euc d) {t : ℝ} (htT : t ≤ T) (p : Fin N → Fin 2) :
    {v : ℝ | ∃ (α : ℝ → Euc m) (sched : SwitchingSchedule N p t T),
      α ∈ admissibleControls A ∧ v = switchingCost f ℓ C T «λ» x t α sched}.Nonempty := by
  obtain ⟨a₀, ha₀⟩ := hA_ne
  by_cases hp : p = terminalMode N
  · subst hp
    exact ⟨0, constControl a₀, .done htT, constControl_mem_admissibleControls ha₀, rfl⟩
  · exact ⟨_, constControl a₀, directTerminalSchedule hp htT,
      constControl_mem_admissibleControls ha₀, rfl⟩

/-- Boundedness below of the admissible switching cost set when `ℓ ≥ 0` and `C ≥ 0`. -/
theorem bddBelow_switchingCost {d m N : ℕ} {A : Set (Euc m)}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ)
    (hℓ_nn : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nn : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    (x : Euc d) {t : ℝ} (ht0 : 0 ≤ t) (p : Fin N → Fin 2) :
    BddBelow {v : ℝ | ∃ (α : ℝ → Euc m) (sched : SwitchingSchedule N p t T),
      α ∈ admissibleControls A ∧ v = switchingCost f ℓ C T «λ» x t α sched} :=
  ⟨0, by rintro _ ⟨α, sched, hα, rfl⟩; exact switchingCost_nonneg hℓ_nn hC_nn ht0 hα sched⟩

/-- At `p = terminalMode N` with `t ≤ T`, the switching value function vanishes identically. -/
@[simp] theorem switchingValue_terminalMode {d m N : ℕ} {A : Set (Euc m)}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (hA_ne : A.Nonempty) (x : Euc d) {t : ℝ} (htT : t ≤ T) :
    switchingValue A f ℓ C T «λ» x t (terminalMode N) = 0 := by
  rw [switchingValue]
  have hne := nonempty_switchingCost f ℓ C T «λ» hA_ne x htT (terminalMode N)
  have hbdd : BddBelow {v : ℝ | ∃ (α : ℝ → Euc m)
      (sched : SwitchingSchedule N (terminalMode N) t T),
      α ∈ admissibleControls A ∧ v = switchingCost f ℓ C T «λ» x t α sched} :=
    ⟨0, by
      rintro _ ⟨_, sched, _, rfl⟩
      rcases sched with ⟨_⟩ | ⟨hp₁, _, _⟩
      · exact le_rfl
      · rw [switchingSuccessors_terminalMode] at hp₁; exact absurd hp₁ (Set.notMem_empty _)⟩
  refine le_antisymm ?_ (le_csInf hne fun _ ⟨_, sched, _, hv⟩ ↦ ?_)
  · obtain ⟨a₀, ha₀⟩ := hA_ne
    exact csInf_le hbdd ⟨constControl a₀, .done htT, constControl_mem_admissibleControls ha₀, rfl⟩
  · rcases sched with ⟨_⟩ | ⟨hp₁, _, _⟩
    · simp [hv, switchingCost]
    · rw [switchingSuccessors_terminalMode] at hp₁; exact absurd hp₁ (Set.notMem_empty _)

end SwitchingControl

/-! ### Section 3: Backward Optimal Stopping Family (`V_p` and `\psi_p`) -/

section HierarchicalStopping

/-- Hierarchical optimal stopping value function `V_p(x, t)` (`\eqref{funzionivaloritimep}`),
defined by backward well-founded recursion on `remainingTargets p` with `V_{\bar{p}} \equiv 0`. -/
noncomputable def hierarchicalStoppingValue {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (p : Fin N → Fin 2) (x : Euc d) (t : ℝ) : ℝ :=
  if _hp : p = terminalMode N then 0
  else
    stoppingValue A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
      (fun z s ↦ sInf {v : ℝ | ∃ (p' : Fin N → Fin 2) (hp' : p' ∈ switchingSuccessors p),
        let _ := hp'
        v = C z p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' z s})
      T «λ» x t
termination_by remainingTargets p
decreasing_by
  exact remainingTargets_lt_of_mem_switchingSuccessors hp'

/-- Coupled switching obstacle
`\psi_p(x, t) = \inf_{p' \in \mathcal{I}_p} (C(x, p, p') + V_{p'}(x, t))` (`\eqref{costopsi}`). -/
noncomputable def switchingObstacle {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (p : Fin N → Fin 2) (x : Euc d) (t : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ p' ∈ switchingSuccessors p,
    v = C x p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' x t}

@[simp] theorem hierarchicalStoppingValue_terminalMode {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) (x : Euc d) (t : ℝ) :
    hierarchicalStoppingValue A f ℓ C T «λ» (terminalMode N) x t = 0 := by
  rw [hierarchicalStoppingValue]; simp

theorem hierarchicalStoppingValue_of_ne {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) (x : Euc d) (t : ℝ) :
    hierarchicalStoppingValue A f ℓ C T «λ» p x t =
      stoppingValue A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
        (switchingObstacle A f ℓ C T «λ» p) T «λ» x t := by
  rw [hierarchicalStoppingValue, dite_eq_right hp]
  congr 1; ext z s; simp only [switchingObstacle, exists_prop]

theorem switchingObstacle_eq_finsetInf' {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ)
    (T «λ» : ℝ) {p : Fin N → Fin 2} (hp : p ≠ terminalMode N)
    [DecidablePred (· ∈ switchingSuccessors p)] (x : Euc d) (t : ℝ) :
    switchingObstacle A f ℓ C T «λ» p x t =
      (Finset.univ.filter (· ∈ switchingSuccessors p)).inf'
        (by
          obtain ⟨p', hp'⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
          exact ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'⟩⟩)
        (fun p' ↦ C x p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' x t) := by
  classical
  let F : Finset (Fin N → Fin 2) := Finset.univ.filter (· ∈ switchingSuccessors p)
  have hF_ne : F.Nonempty := by
    obtain ⟨p', hp'⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
    exact ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'⟩⟩
  rw [switchingObstacle]
  refine le_antisymm ?_ (le_csInf ?_ ?_)
  · obtain ⟨p', hp', heq⟩ := Finset.exists_mem_eq_inf' hF_ne
      (fun q ↦ C x p q + hierarchicalStoppingValue A f ℓ C T «λ» q x t)
    rw [heq]
    refine csInf_le ⟨(Finset.inf' F hF_ne fun q ↦
        C x p q + hierarchicalStoppingValue A f ℓ C T «λ» q x t), ?_⟩ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)
    · exact ⟨p', (Finset.mem_filter.mp hp').2, rfl⟩
  · obtain ⟨p', hp'⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
    exact ⟨_, p', hp', rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩)

end HierarchicalStopping

/-! ### Section 4: Regularity (Proposition 3) and Equivalence (Proposition 4) -/

section RegularityAndEquivalence

variable {d m N : ℕ} {A : Set (Euc m)}
  {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
  {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
  {C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ}
  {T «λ» : ℝ}

private lemma hierarchicalStoppingValue_and_obstacle_nonneg
    (hA_ne : A.Nonempty)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p') :
    ∀ p : Fin N → Fin 2,
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x t) ∧
      (p ≠ terminalMode N →
        ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p x t) := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ p : Fin N → Fin 2, remainingTargets p = k →
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x t) ∧
      (p ≠ terminalMode N →
        ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p x t) from
    fun p ↦ hmain (remainingTargets p) p rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hrem
    by_cases hp : p = terminalMode N
    · subst hp
      exact ⟨fun _ _ _ ↦ by simp, fun hne ↦ absurd rfl hne⟩
    · have hψ_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p x t := by
        intro x t ht
        rw [switchingObstacle_eq_finsetInf' A f ℓ C T «λ» hp x t, Finset.le_inf'_iff]
        intro p' hp'F
        have hp'_succ : p' ∈ switchingSuccessors p := (Finset.mem_filter.mp hp'F).2
        have hlt_k : remainingTargets p' < k :=
          hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp'_succ
        exact add_nonneg (hC_nonneg x p p' hp'_succ)
          ((ih (remainingTargets p') hlt_k p' rfl).1 x t ht)
      refine ⟨fun x t ht ↦ ?_, fun _ ↦ hψ_nn⟩
      rw [hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t]
      exact stoppingValue_nonneg hA_ne ht.1 ht.2
        (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs) hψ_nn

/-- Nonnegativity of `V_p(x, t)` on `\mathbb{R}^d \times [0, T]` when `\ell \ge 0` and `C \ge 0`
(without any boundedness or continuity assumption on `C` or `\ell`). -/
theorem hierarchicalStoppingValue_nonneg
    (hA_ne : A.Nonempty)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    (p : Fin N → Fin 2) (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x t :=
  (hierarchicalStoppingValue_and_obstacle_nonneg hA_ne hℓ_nonneg hC_nonneg p).1 x t ht

/-- Nonnegativity of `\psi_p(x, t)` on `\mathbb{R}^d \times [0, T]` for `p \neq \bar{p}` when
`\ell \ge 0` and `C \ge 0` (without any boundedness or continuity assumption on `C` or `\ell`). -/
theorem switchingObstacle_nonneg
    (hA_ne : A.Nonempty)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    0 ≤ switchingObstacle A f ℓ C T «λ» p x t :=
  (hierarchicalStoppingValue_and_obstacle_nonneg hA_ne hℓ_nonneg hC_nonneg p).2 hp x t ht

/-- Repaired joint inductive invariant for Proposition 3 `(ii)`: under explicit
spatial boundedness `hC_bdd` of the switching cost `C`, for every `p`, both `V_p` and (for
`p ≠ terminalMode N`) `ψ_p` are nonnegative and belong to `BUC(\mathbb{R}^d \times [0, T])`. -/
theorem isBoundedUniformContinuousOn_hierarchicalStoppingValue
    (hT : 0 ≤ T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : ∀ p, Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, |ℓ x a p s - ℓ y a p s| < ε)
    (hC_bdd : ∀ p, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc d ↦ C x p p') '' Set.univ))
    (hC_uc : ∀ p, ∀ p' ∈ switchingSuccessors p, UniformContinuous (fun x : Euc d ↦ C x p p'))
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p') :
    ∀ p : Fin N → Fin 2,
      IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
        (Function.uncurry (hierarchicalStoppingValue A f ℓ C T «λ» p)) ∧
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x t) ∧
      (p ≠ terminalMode N →
        IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
          (Function.uncurry (switchingObstacle A f ℓ C T «λ» p)) ∧
        ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p x t) := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ p : Fin N → Fin 2, remainingTargets p = k →
      IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
        (Function.uncurry (hierarchicalStoppingValue A f ℓ C T «λ» p)) ∧
      (∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x t) ∧
      (p ≠ terminalMode N →
        IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
          (Function.uncurry (switchingObstacle A f ℓ C T «λ» p)) ∧
        ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p x t) from
    fun p ↦ hmain (remainingTargets p) p rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hrem
    by_cases hp : p = terminalMode N
    · subst hp
      have h0 : Function.uncurry (hierarchicalStoppingValue A f ℓ C T «λ» (terminalMode N)) =
          fun _ : Euc d × ℝ ↦ (0 : ℝ) := by
        ext ⟨x, t⟩; simp [Function.uncurry]
      refine ⟨⟨?_, ?_⟩, fun _ _ _ ↦ by simp, fun hne ↦ absurd rfl hne⟩
      · rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
        refine ⟨0, by rintro _ ⟨⟨x, t⟩, _, rfl⟩; simp [Function.uncurry]⟩
      · rw [h0]; exact uniformContinuous_const.uniformContinuousOn
    · have hψ_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
          (Function.uncurry (switchingObstacle A f ℓ C T «λ» p)) := by
        let F : Finset (Fin N → Fin 2) := Finset.univ.filter (· ∈ switchingSuccessors p)
        have hF_ne : F.Nonempty := by
          obtain ⟨p', hp'⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
          exact ⟨p', Finset.mem_filter.mpr ⟨Finset.mem_univ p', hp'⟩⟩
        have heq_fn : Function.uncurry (switchingObstacle A f ℓ C T «λ» p) =
            fun q : Euc d × ℝ ↦ F.inf' hF_ne
              (fun p' ↦ C q.1 p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' q.1 q.2) := by
          ext ⟨x, t⟩; exact switchingObstacle_eq_finsetInf' A f ℓ C T «λ» hp x t
        rw [heq_fn]
        refine isBoundedUniformContinuousOn_finsetInf' hF_ne fun p' hp'F ↦ ?_
        have hp'_succ : p' ∈ switchingSuccessors p := (Finset.mem_filter.mp hp'F).2
        have hlt_k : remainingTargets p' < k :=
          hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp'_succ
        have hVp'_buc := (ih (remainingTargets p') hlt_k p' rfl).1
        have hCp'_buc : IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
            (fun q : Euc d × ℝ ↦ C q.1 p p') := by
          refine ⟨?_, (hC_uc p p' hp'_succ).comp_uniformContinuousOn
            uniformContinuous_fst.uniformContinuousOn⟩
          obtain ⟨R, hR⟩ := (hC_bdd p p' hp'_succ).subset_closedBall 0
          rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
          refine ⟨R, by rintro _ ⟨⟨x, t⟩, _, rfl⟩; exact hR ⟨x, trivial, rfl⟩⟩
        exact hCp'_buc.add hVp'_buc
      have hψ_nn : ∀ x, ∀ t ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p x t := by
        intro x t ht
        rw [switchingObstacle_eq_finsetInf' A f ℓ C T «λ» hp x t]
        rw [Finset.le_inf'_iff]
        intro p' hp'F
        have hp'_succ : p' ∈ switchingSuccessors p := (Finset.mem_filter.mp hp'F).2
        have hlt_k : remainingTargets p' < k :=
          hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp'_succ
        exact add_nonneg (hC_nonneg x p p' hp'_succ)
          ((ih (remainingTargets p') hlt_k p' rfl).2.1 x t ht)
      have hVp_eq : Function.uncurry (hierarchicalStoppingValue A f ℓ C T «λ» p) =
          Function.uncurry (stoppingValue A (fun z a ↦ f z a p) (fun z a s ↦ ℓ z a p s)
            (switchingObstacle A f ℓ C T «λ» p) T «λ») := by
        ext ⟨x, t⟩; exact hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t
      refine ⟨?_, ?_, fun _ ↦ ⟨hψ_buc, hψ_nn⟩⟩
      · rw [hVp_eq]
        exact isBoundedUniformContinuousOn_stoppingValue hT hlam hA_comp hA_ne
          (hf_cont p) (hf_bdd p) (hf_lip p) (hℓ_cont p) (hℓ_bdd p)
          (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs)
          (fun ε hε ↦ by
            obtain ⟨δ, hδ, hδ_uc⟩ := hℓ_uc_x ε hε
            exact ⟨δ, hδ, fun x y hxy a ha s hs ↦ hδ_uc x y hxy a ha p s hs⟩)
          hψ_buc hψ_nn
      · intro x t ht
        rw [hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t]
        exact stoppingValue_nonneg hA_ne ht.1 ht.2
          (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs) hψ_nn

private theorem switchingCost_concatControl_right
    {d m N : ℕ} {A : Set (Euc m)} {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
    {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
    {C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ}
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {α α' : ℝ → Euc m}
    (hα_cat : concatControl t₁ α α' ∈ admissibleControls A)
    (hα' : α' ∈ admissibleControls A)
    {T «λ» : ℝ} {q : Fin N → Fin 2} {w : Euc d} {s₀ : ℝ}
    (rs : SwitchingSchedule N q s₀ T) (hs₀_ge : t₁ ≤ s₀) :
    switchingCost f ℓ C T «λ» w s₀ (concatControl t₁ α α') rs =
      switchingCost f ℓ C T «λ» w s₀ α' rs := by
  induction rs generalizing w with
  | done _ => rfl
  | @step q q₁ s₀ s₁ T hq₁ hs₀₁ rs' ih_rs =>
    simp only [switchingCost]
    have hs₁T := rs'.le_horizon
    have hs₀ : 0 ≤ s₀ := ht₁.trans hs₀_ge
    have hy_eq : ∀ r ∈ Set.Icc s₀ s₁,
        trajectory (fun u a ↦ f u a q) T w s₀ (concatControl t₁ α α') r =
          trajectory (fun u a ↦ f u a q) T w s₀ α' r := by
      intro r hr
      rw [← trajectory_horizon_congr (hf_cont q) (hf_bdd q) (hf_lip q)
          hs₀ hs₀₁ hs₁T hα_cat hr,
        ← trajectory_horizon_congr (hf_cont q) (hf_bdd q) (hf_lip q)
          hs₀ hs₀₁ hs₁T hα' hr]
      exact trajectory_congr_Ico (hf_cont q) (hf_bdd q) (hf_lip q) hs₀ hs₀₁ hα_cat hα'
        (fun u hu ↦ concatControl_of_ge α α' (hs₀_ge.trans hu.1)) hr
    congr 1
    · refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le hs₀₁] at hr
      rw [hy_eq r hr, concatControl_of_ge α α' (hs₀_ge.trans hr.1)]
    · rw [hy_eq s₁ ⟨hs₀₁, le_rfl⟩,
        ih_rs (w := trajectory (fun u a ↦ f u a q) T w s₀ α' s₁) (hs₀_ge.trans hs₀₁)]

/-- **Proposition 4**: For every
`(x, t, p) \in \mathbb{R}^d \times [0, T] \times \mathcal{I}`, the optimal switching value function
`V(x, t, p)` coincides with the backward optimal stopping value function `V_p(x, t)`. Holds for
general nonnegative `\ell` and `C` without requiring `C` to be bounded or uniformly continuous. -/
theorem switchingValue_eq_hierarchicalStoppingValue
    (hlam : 0 ≤ «λ») (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p') :
    ∀ (p : Fin N → Fin 2) (x : Euc d), ∀ t ∈ Set.Icc 0 T,
      switchingValue A f ℓ C T «λ» x t p = hierarchicalStoppingValue A f ℓ C T «λ» p x t := by
  have hVp_nn := hierarchicalStoppingValue_nonneg (f := f) (T := T) («λ» := «λ»)
    hA_ne hℓ_nonneg hC_nonneg
  suffices hmain : ∀ k : ℕ, ∀ (p : Fin N → Fin 2), remainingTargets p = k →
      ∀ (x : Euc d), ∀ t ∈ Set.Icc 0 T,
        switchingValue A f ℓ C T «λ» x t p = hierarchicalStoppingValue A f ℓ C T «λ» p x t from
    fun p x t ht ↦ hmain (remainingTargets p) p rfl x t ht
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hrem x t ht
    by_cases hp : p = terminalMode N
    · subst hp
      rw [switchingValue_terminalMode f ℓ C T «λ» hA_ne x ht.2,
        hierarchicalStoppingValue_terminalMode]
    · rw [hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t, switchingValue, stoppingValue_def]
      have hV_ne := nonempty_switchingCost f ℓ C T «λ» hA_ne x ht.2 p
      have hV_bdd := bddBelow_switchingCost f ℓ C T «λ» hℓ_nonneg hC_nonneg x ht.1 p
      have hψ_nn : ∀ z, ∀ s ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p z s :=
        fun z s hs ↦ switchingObstacle_nonneg hA_ne hℓ_nonneg hC_nonneg hp z hs
      have hJ_ne := nonempty_stoppingCost (f := fun z a ↦ f z a p) (ℓ := fun z a s ↦ ℓ z a p s)
        (ψ := switchingObstacle A f ℓ C T «λ» p) («λ» := «λ») (x := x) (t := t) (T := T)
        hA_ne ht.2
      have hJ_bdd := bddBelow_stoppingCost (f := fun z a ↦ f z a p) (ℓ := fun z a s ↦ ℓ z a p s)
        (ψ := switchingObstacle A f ℓ C T «λ» p) («λ» := «λ») (x := x) (t := t) (T := T)
        ht.1 ht.2 (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs) hψ_nn
      refine le_antisymm ?_ (le_csInf hV_ne ?_)
      · refine le_csInf hJ_ne ?_
        rintro _ ⟨α, hα, t₁, ht₁, rfl⟩
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [stoppingCost_def]
        let z := trajectory (fun w a ↦ f w a p) T x t α t₁
        have hψ_lt : switchingObstacle A f ℓ C T «λ» p z t₁ <
            switchingObstacle A f ℓ C T «λ» p z t₁ + ε / 2 := by linarith only [hε]
        have hψ_ne : {v : ℝ | ∃ p' ∈ switchingSuccessors p,
            v = C z p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' z t₁}.Nonempty := by
          obtain ⟨p', hp'⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
          exact ⟨_, p', hp', rfl⟩
        have hψ_bdd : BddBelow {v : ℝ | ∃ p' ∈ switchingSuccessors p,
            v = C z p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' z t₁} :=
          ⟨0, by
            rintro _ ⟨p', hp', rfl⟩
            exact add_nonneg (hC_nonneg z p p' hp')
              (hVp_nn p' z ⟨ht.1.trans ht₁.1, ht₁.2⟩)⟩
        obtain ⟨_, ⟨p₁, hp₁, rfl⟩, hp₁_near⟩ := (csInf_lt_iff hψ_bdd hψ_ne).mp hψ_lt
        have hlt_k : remainingTargets p₁ < k :=
          hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp₁
        have hih := ih (remainingTargets p₁) hlt_k p₁ rfl z t₁ ⟨ht.1.trans ht₁.1, ht₁.2⟩
        have hexp_pos : 0 < Real.exp (-«λ» * (t₁ - t)) := Real.exp_pos _
        obtain ⟨_, ⟨α', rest, hα', rfl⟩, hrest_near⟩ :=
          (csInf_lt_iff (bddBelow_switchingCost f ℓ C T «λ» hℓ_nonneg hC_nonneg z
            (ht.1.trans ht₁.1) p₁) (nonempty_switchingCost f ℓ C T «λ» hA_ne z ht₁.2 p₁)).mp
            (by
              change switchingValue A f ℓ C T «λ» z t₁ p₁ <
                hierarchicalStoppingValue A f ℓ C T «λ» p₁ z t₁ +
                  (ε / 2) / Real.exp (-«λ» * (t₁ - t))
              rw [hih]; linarith only [div_pos (half_pos hε) hexp_pos])
        let α_cat := concatControl t₁ α α'
        have hα_cat := concatControl_mem_admissibleControls t₁ hα hα'
        let sched_cat : SwitchingSchedule N p t T := .step hp₁ ht₁.1 rest
        have hcost_cat : switchingCost f ℓ C T «λ» x t α_cat sched_cat =
            (∫ s in t..t₁, Real.exp (-«λ» * (s - t)) *
              ℓ (trajectory (fun w a ↦ f w a p) T x t α s) (α s) p s) +
            Real.exp (-«λ» * (t₁ - t)) *
              (C z p p₁ + switchingCost f ℓ C T «λ» z t₁ α' rest) := by
          simp only [sched_cat, switchingCost]
          have hz_eq : trajectory (fun w a ↦ f w a p) T x t α_cat t₁ = z :=
            trajectory_concatControl_left (hf_cont p) (hf_bdd p) (hf_lip p)
              ht.1 ht₁.1 ht₁.2 hα hα' ⟨ht₁.1, le_rfl⟩
          rw [hz_eq]
          congr 1
          · refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [show ∀ᵐ s : ℝ, s ≠ t₁ by simp [ae_iff, measure_singleton]] with
              s hne hs
            rw [uIoc_of_le ht₁.1] at hs
            have hslt : s < t₁ := hs.2.lt_of_ne hne
            rw [trajectory_concatControl_left (hf_cont p) (hf_bdd p) (hf_lip p)
              ht.1 ht₁.1 ht₁.2 hα hα' ⟨hs.1.le, hslt.le⟩]
            dsimp [α_cat]; rw [concatControl_of_lt α α' hslt]
          · congr 2
            exact switchingCost_concatControl_right hf_cont hf_bdd hf_lip
              (ht.1.trans ht₁.1) hα_cat hα' rest le_rfl
        have hle_sInf := csInf_le hV_bdd ⟨α_cat, sched_cat, hα_cat, rfl⟩
        have hexp_le1 : Real.exp (-«λ» * (t₁ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
          rw [neg_mul, neg_nonpos]; exact mul_nonneg hlam (sub_nonneg.mpr ht₁.1))
        have hmul1 : Real.exp (-«λ» * (t₁ - t)) *
            (C z p p₁ + switchingCost f ℓ C T «λ» z t₁ α' rest) ≤
            Real.exp (-«λ» * (t₁ - t)) *
              (C z p p₁ + hierarchicalStoppingValue A f ℓ C T «λ» p₁ z t₁) + ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hrest_near.le (C z p p₁))
            hexp_pos.le
          rw [mul_add, mul_add, mul_add] at h1
          rw [mul_div_cancel₀ _ hexp_pos.ne'] at h1
          linarith only [h1]
        have hmul2 : Real.exp (-«λ» * (t₁ - t)) *
            (C z p p₁ + hierarchicalStoppingValue A f ℓ C T «λ» p₁ z t₁) ≤
            Real.exp (-«λ» * (t₁ - t)) * switchingObstacle A f ℓ C T «λ» p z t₁ + ε / 2 := by
          have h1 := mul_le_mul_of_nonneg_left hp₁_near.le hexp_pos.le
          have h2 : Real.exp (-«λ» * (t₁ - t)) * (ε / 2) ≤ ε / 2 :=
            (mul_le_mul_of_nonneg_right hexp_le1 (by positivity)).trans_eq (one_mul _)
          rw [mul_add] at h1
          linarith only [h1, h2]
        linarith only [hle_sInf, hcost_cat, hmul1, hmul2]
      · rintro _ ⟨α, sched, hα, rfl⟩
        match sched with
        | .done _ => exact absurd rfl hp
        | @SwitchingSchedule.step _ _ p₁ _ t₁ _ hp₁ htt₁ rest =>
          simp only [switchingCost]
          have ht₁T := rest.le_horizon
          let z := trajectory (fun w a ↦ f w a p) T x t α t₁
          have hlt_k : remainingTargets p₁ < k :=
            hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp₁
          have hih := ih (remainingTargets p₁) hlt_k p₁ rfl z t₁ ⟨ht.1.trans htt₁, ht₁T⟩
          have hrest_ge : hierarchicalStoppingValue A f ℓ C T «λ» p₁ z t₁ ≤
              switchingCost f ℓ C T «λ» z t₁ α rest := by
            rw [← hih, switchingValue]
            exact csInf_le (bddBelow_switchingCost f ℓ C T «λ» hℓ_nonneg hC_nonneg z
              (ht.1.trans htt₁) p₁) ⟨α, rest, hα, rfl⟩
          have hψ_bdd : BddBelow {v : ℝ | ∃ p' ∈ switchingSuccessors p,
              v = C z p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' z t₁} :=
            ⟨0, by
              rintro _ ⟨p', hp', rfl⟩
              exact add_nonneg (hC_nonneg z p p' hp')
                (hVp_nn p' z ⟨ht.1.trans htt₁, ht₁T⟩)⟩
          have hψ_le : switchingObstacle A f ℓ C T «λ» p z t₁ ≤
              C z p p₁ + hierarchicalStoppingValue A f ℓ C T «λ» p₁ z t₁ :=
            csInf_le hψ_bdd ⟨p₁, hp₁, rfl⟩
          have hJ_le : stoppingCost (fun w a ↦ f w a p) (fun w a s ↦ ℓ w a p s)
              (switchingObstacle A f ℓ C T «λ» p) T «λ» x t α t₁ ≤
              (∫ s in t..t₁, Real.exp (-«λ» * (s - t)) *
                ℓ (trajectory (fun w a ↦ f w a p) T x t α s) (α s) p s) +
              Real.exp (-«λ» * (t₁ - t)) *
                (C z p p₁ + switchingCost f ℓ C T «λ» z t₁ α rest) := by
            rw [stoppingCost_def]
            have hmul := mul_le_mul_of_nonneg_left (hψ_le.trans (add_le_add_right hrest_ge _))
              (Real.exp_nonneg (-«λ» * (t₁ - t)))
            linarith only [hmul]
          exact (csInf_le hJ_bdd ⟨α, hα, t₁, ⟨htt₁, ht₁T⟩, rfl⟩).trans hJ_le

/-- **Proposition 4 (`\label{dynprog}`, one-step Bellman form)**: For every non-terminal mode
`p ≠ terminalMode N`, `V(x, t, p)` satisfies the one-step switching dynamic programming
equation without requiring boundedness or uniform continuity of `C`. -/
theorem switchingValue_eq_sInf_step
    (hlam : 0 ≤ «λ») (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    switchingValue A f ℓ C T «λ» x t p =
      sInf {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
        ∃ p' ∈ switchingSuccessors p,
        v = (∫ s in t..τ, Real.exp (-«λ» * (s - t)) *
              ℓ (trajectory (fun z a ↦ f z a p) T x t α s) (α s) p s) +
            Real.exp (-«λ» * (τ - t)) *
              (C (trajectory (fun z a ↦ f z a p) T x t α τ) p p' +
                hierarchicalStoppingValue A f ℓ C T «λ» p'
                  (trajectory (fun z a ↦ f z a p) T x t α τ) τ)} := by
  have heq := switchingValue_eq_hierarchicalStoppingValue hlam hA_ne
    hf_cont hf_bdd hf_lip hℓ_nonneg hC_nonneg p x t ht
  have hVp_nn := hierarchicalStoppingValue_nonneg (f := f) (T := T) («λ» := «λ»)
    hA_ne hℓ_nonneg hC_nonneg
  rw [heq, hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x t, stoppingValue_def]
  have hψ_nn : ∀ z, ∀ s ∈ Set.Icc 0 T, 0 ≤ switchingObstacle A f ℓ C T «λ» p z s :=
    fun z s hs ↦ switchingObstacle_nonneg hA_ne hℓ_nonneg hC_nonneg hp z hs
  have hS_ne : {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
      ∃ p' ∈ switchingSuccessors p,
      v = (∫ s in t..τ, Real.exp (-«λ» * (s - t)) *
            ℓ (trajectory (fun z a ↦ f z a p) T x t α s) (α s) p s) +
          Real.exp (-«λ» * (τ - t)) *
            (C (trajectory (fun z a ↦ f z a p) T x t α τ) p p' +
              hierarchicalStoppingValue A f ℓ C T «λ» p'
                (trajectory (fun z a ↦ f z a p) T x t α τ) τ)}.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hA_ne
    obtain ⟨p', hp'⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
    exact ⟨_, constControl a₀, constControl_mem_admissibleControls ha₀, t, ⟨le_rfl, ht.2⟩,
      p', hp', rfl⟩
  have hS_bdd : BddBelow {v : ℝ | ∃ α ∈ admissibleControls A, ∃ τ ∈ Set.Icc t T,
      ∃ p' ∈ switchingSuccessors p,
      v = (∫ s in t..τ, Real.exp (-«λ» * (s - t)) *
            ℓ (trajectory (fun z a ↦ f z a p) T x t α s) (α s) p s) +
          Real.exp (-«λ» * (τ - t)) *
            (C (trajectory (fun z a ↦ f z a p) T x t α τ) p p' +
              hierarchicalStoppingValue A f ℓ C T «λ» p'
                (trajectory (fun z a ↦ f z a p) T x t α τ) τ)} := ⟨0, by
    rintro _ ⟨α, hα, τ, hτ, p', hp', rfl⟩
    exact add_nonneg (intervalIntegral.integral_nonneg hτ.1 fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (ht.1.trans hs.1)) p _
        ⟨ht.1.trans hs.1, hs.2.trans hτ.2⟩))
      (mul_nonneg (Real.exp_nonneg _) (add_nonneg (hC_nonneg _ p p' hp')
        (hVp_nn p' _ ⟨ht.1.trans hτ.1, hτ.2⟩)))⟩
  have hJ_ne := nonempty_stoppingCost (f := fun z a ↦ f z a p) (ℓ := fun z a s ↦ ℓ z a p s)
    (ψ := switchingObstacle A f ℓ C T «λ» p) («λ» := «λ») (x := x) (t := t) (T := T)
    hA_ne ht.2
  have hJ_bdd := bddBelow_stoppingCost (f := fun z a ↦ f z a p) (ℓ := fun z a s ↦ ℓ z a p s)
    (ψ := switchingObstacle A f ℓ C T «λ» p) («λ» := «λ») (x := x) (t := t) (T := T)
    ht.1 ht.2 (fun z a ha s hs ↦ hℓ_nonneg z a ha p s hs) hψ_nn
  refine le_antisymm (le_csInf hS_ne ?_) (le_csInf hJ_ne ?_)
  · rintro _ ⟨α, hα, τ, hτ, p', hp', rfl⟩
    let z := trajectory (fun w a ↦ f w a p) T x t α τ
    have hψ_bdd : BddBelow {v : ℝ | ∃ q ∈ switchingSuccessors p,
        v = C z p q + hierarchicalStoppingValue A f ℓ C T «λ» q z τ} :=
      ⟨0, by
        rintro _ ⟨q, hq, rfl⟩
        exact add_nonneg (hC_nonneg z p q hq) (hVp_nn q z ⟨ht.1.trans hτ.1, hτ.2⟩)⟩
    have hψ_le : switchingObstacle A f ℓ C T «λ» p z τ ≤
        C z p p' + hierarchicalStoppingValue A f ℓ C T «λ» p' z τ :=
      csInf_le hψ_bdd ⟨p', hp', rfl⟩
    have hle := csInf_le hJ_bdd ⟨α, hα, τ, hτ, rfl⟩
    rw [stoppingCost_def] at hle
    have hmul := mul_le_mul_of_nonneg_left hψ_le (Real.exp_nonneg (-«λ» * (τ - t)))
    linarith only [hle, hmul]
  · rintro _ ⟨α, hα, τ, hτ, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [stoppingCost_def]
    let z := trajectory (fun w a ↦ f w a p) T x t α τ
    have hψ_ne : {v : ℝ | ∃ q ∈ switchingSuccessors p,
        v = C z p q + hierarchicalStoppingValue A f ℓ C T «λ» q z τ}.Nonempty := by
      obtain ⟨q, hq⟩ := nonempty_switchingSuccessors_of_ne_terminalMode hp
      exact ⟨_, q, hq, rfl⟩
    have hψ_bdd : BddBelow {v : ℝ | ∃ q ∈ switchingSuccessors p,
        v = C z p q + hierarchicalStoppingValue A f ℓ C T «λ» q z τ} :=
      ⟨0, by
        rintro _ ⟨q, hq, rfl⟩
        exact add_nonneg (hC_nonneg z p q hq) (hVp_nn q z ⟨ht.1.trans hτ.1, hτ.2⟩)⟩
    obtain ⟨_, ⟨p', hp', rfl⟩, hp'_near⟩ := (csInf_lt_iff hψ_bdd hψ_ne).mp
      (by linarith only [hε] : switchingObstacle A f ℓ C T «λ» p z τ <
        switchingObstacle A f ℓ C T «λ» p z τ + ε)
    have hle := csInf_le hS_bdd ⟨α, hα, τ, hτ, p', hp', rfl⟩
    have hexp_le1 : Real.exp (-«λ» * (τ - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      rw [neg_mul, neg_nonpos]; exact mul_nonneg hlam (sub_nonneg.mpr hτ.1))
    have hmul := mul_le_mul_of_nonneg_left hp'_near.le (Real.exp_nonneg (-«λ» * (τ - t)))
    have hexp_ε : Real.exp (-«λ» * (τ - t)) * ε ≤ ε :=
      (mul_le_mul_of_nonneg_right hexp_le1 hε.le).trans_eq (one_mul _)
    rw [mul_add] at hmul
    linarith only [hle, hmul, hexp_ε]

/-- **Proposition 3 (`\label{cont1}`, Part `(i)`, repaired under bounded `C`)**: Under explicit
spatial boundedness `hC_bdd` of `C`, for every mode `p \in \mathcal{I}`, the optimal switching
value function `(x, t) \mapsto V(x, t, p)` is bounded and uniformly continuous on
`\mathbb{R}^d \times [0, T]`. -/
theorem isBoundedUniformContinuousOn_switchingValue
    (hT : 0 ≤ T) (hlam : 0 ≤ «λ») (hA_comp : IsCompact A) (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2)
      (Set.univ ×ˢ A ×ˢ Set.Icc 0 T))
    (hℓ_bdd : ∀ p, Bornology.IsBounded
      ((fun q : Euc d × Euc m × ℝ ↦ ℓ q.1 q.2.1 p q.2.2) '' (Set.univ ×ˢ A ×ˢ Set.Icc 0 T)))
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (hℓ_uc_x : ∀ ε > 0, ∃ δ > 0, ∀ x y, ‖x - y‖ < δ →
      ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, |ℓ x a p s - ℓ y a p s| < ε)
    (hC_bdd : ∀ p, ∀ p' ∈ switchingSuccessors p,
      Bornology.IsBounded ((fun x : Euc d ↦ C x p p') '' Set.univ))
    (hC_uc : ∀ p, ∀ p' ∈ switchingSuccessors p, UniformContinuous (fun x : Euc d ↦ C x p p'))
    (hC_nonneg : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p')
    (p : Fin N → Fin 2) :
    IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
      (fun q : Euc d × ℝ ↦ switchingValue A f ℓ C T «λ» q.1 q.2 p) := by
  have hreg := isBoundedUniformContinuousOn_hierarchicalStoppingValue hT hlam hA_comp hA_ne
    hf_cont hf_bdd hf_lip hℓ_cont hℓ_bdd hℓ_nonneg hℓ_uc_x hC_bdd hC_uc hC_nonneg p
  have heq := switchingValue_eq_hierarchicalStoppingValue hlam hA_ne
    hf_cont hf_bdd hf_lip hℓ_nonneg hC_nonneg p
  refine ⟨?_, ?_⟩
  · refine hreg.1.1.subset ?_
    rintro _ ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    exact ⟨(x, t), ⟨trivial, ht⟩, (heq x t ht).symm⟩
  · exact hreg.1.2.congr fun q hq ↦ (heq q.1 q.2 hq.2).symm

end RegularityAndEquivalence

/-! ### Section 5: Unbounded Switching Cost Counterexample to Proposition 3 -/

section UnboundedSwitchingCounterexample

/-- Uniform drift speed bound
`M = \max_{q \in \mathcal{I}} \sup_{(x, a) \in \mathbb{R}^d \times A} \|f(x, a, q)\|` across all
discrete switching modes `q \in \{0, 1\}^N`. -/
noncomputable def modeDriftBound {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d) : ℝ :=
  (Finset.univ : Finset (Fin N → Fin 2)).sup'
    ⟨terminalMode N, Finset.mem_univ _⟩
    (fun q ↦ driftBound A (fun z a ↦ f z a q))

theorem driftBound_le_modeDriftBound {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d) (q : Fin N → Fin 2) :
    driftBound A (fun z a ↦ f z a q) ≤ modeDriftBound A f :=
  Finset.le_sup' (f := fun r ↦ driftBound A (fun z a ↦ f z a r)) (Finset.mem_univ q)

theorem modeDriftBound_nonneg {d m N : ℕ} (A : Set (Euc m))
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d) :
    0 ≤ modeDriftBound A f :=
  (driftBound_nonneg A (fun z a ↦ f z a (terminalMode N))).trans
    (driftBound_le_modeDriftBound A f (terminalMode N))

private lemma infDist_le_targetDistanceSwitchingCost {d N : ℕ}
    (targets : Fin N → Set (Euc d)) (x : Euc d) {p p' : Fin N → Fin 2} {l : Fin N}
    (hpl : p l = 0) (hp'l : p' l = 1) :
    Metric.infDist x (targets l) ≤ targetDistanceSwitchingCost targets x p p' := by
  have hind : targetSwitchIndicator p p' l = 1 := by
    simp [targetSwitchIndicator, hpl, hp'l]
  calc Metric.infDist x (targets l)
      = targetSwitchIndicator p p' l * Metric.infDist x (targets l) := by rw [hind, one_mul]
    _ ≤ ∑ j : Fin N, targetSwitchIndicator p p' j * Metric.infDist x (targets j) :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg
        (by dsimp [targetSwitchIndicator]; split_ifs <;> norm_num) Metric.infDist_nonneg)
        (Finset.mem_univ l)

private lemma switchingCost_targetDistanceSwitchingCost_ge {d m N : ℕ} {A : Set (Euc m)}
    {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
    {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
    {T «λ» : ℝ} (hlam : 0 ≤ «λ»)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (targets : Fin N → Set (Euc d)) {l : Fin N} {α : ℝ → Euc m} (hα : α ∈ admissibleControls A) :
    ∀ {p : Fin N → Fin 2} {t : ℝ}, 0 ≤ t → p l = 0 → (x : Euc d) →
      (sched : SwitchingSchedule N p t T) →
      Real.exp (-«λ» * (T - t)) *
          (Metric.infDist x (targets l) - modeDriftBound A f * (T - t)) ≤
        switchingCost f ℓ (targetDistanceSwitchingCost targets) T «λ» x t α sched
  | _, _, _, hpl, _, .done _ => by simp at hpl
  | p, t, ht0, hpl, x, .step (p₁ := p₁) (t₁ := t₁) _ htt₁ rest => by
    simp only [switchingCost]
    have ht₁T : t₁ ≤ T := rest.le_horizon
    have hM_nn : 0 ≤ modeDriftBound A f := modeDriftBound_nonneg A f
    have hint_nn : 0 ≤ ∫ s in t..t₁, Real.exp (-«λ» * (s - t)) *
        ℓ (trajectory (fun z a ↦ f z a p) T x t α s) (α s) p s :=
      intervalIntegral.integral_nonneg htt₁ fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (hℓ_nonneg _ _ (hα.2 (ht0.trans hs.1)) p _
          ⟨ht0.trans hs.1, hs.2.trans ht₁T⟩)
    let z := trajectory (fun y a ↦ f y a p) T x t α t₁
    have hdisp : dist x z ≤ modeDriftBound A f * (t₁ - t) := by
      rw [dist_comm, dist_eq_norm]
      exact (norm_trajectory_sub_le (hf_cont p) (hf_bdd p) (hf_lip p)
        ht0 (htt₁.trans ht₁T) hα ⟨htt₁, ht₁T⟩).trans
        (mul_le_mul_of_nonneg_right (driftBound_le_modeDriftBound A f p) (sub_nonneg.mpr htt₁))
    have htri : Metric.infDist x (targets l) - modeDriftBound A f * (t₁ - t) ≤
        Metric.infDist z (targets l) := by
      linarith only [Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := targets l), hdisp]
    match hp₁l : p₁ l with
    | 0 =>
      have hih := switchingCost_targetDistanceSwitchingCost_ge hlam hf_cont hf_bdd hf_lip
        hℓ_nonneg targets hα (ht0.trans htt₁) hp₁l z rest
      have hC_nn := targetDistanceSwitchingCost_nonneg targets z p p₁
      have hmul := mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le hC_nn hih)
        (Real.exp_nonneg (-«λ» * (t₁ - t)))
      have hexp_eq : Real.exp (-«λ» * (t₁ - t)) * Real.exp (-«λ» * (T - t₁)) =
          Real.exp (-«λ» * (T - t)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hstep_z : Real.exp (-«λ» * (T - t)) *
          (Metric.infDist x (targets l) - modeDriftBound A f * (T - t)) ≤
          Real.exp (-«λ» * (T - t)) *
            (Metric.infDist z (targets l) - modeDriftBound A f * (T - t₁)) :=
        mul_le_mul_of_nonneg_left (by linarith only [htri]) (Real.exp_nonneg _)
      rw [← mul_assoc, hexp_eq] at hmul
      linarith only [hint_nn, hmul, hstep_z]
    | 1 =>
      have hC_ge := infDist_le_targetDistanceSwitchingCost targets z hpl hp₁l
      have hrest_nn := switchingCost_nonneg (f := f) («λ» := «λ») (x := z) hℓ_nonneg
        (fun y q q' _ ↦ targetDistanceSwitchingCost_nonneg targets y q q')
        (ht0.trans htt₁) hα rest
      have hexp_le : Real.exp (-«λ» * (T - t)) ≤ Real.exp (-«λ» * (t₁ - t)) :=
        Real.exp_le_exp.mpr (by nlinarith only [hlam, ht₁T])
      have h1 : Real.exp (-«λ» * (T - t)) *
          (Metric.infDist x (targets l) - modeDriftBound A f * (T - t)) ≤
          Real.exp (-«λ» * (T - t)) * Metric.infDist z (targets l) :=
        mul_le_mul_of_nonneg_left
          (by nlinarith only [htri, hM_nn, ht₁T]) (Real.exp_nonneg _)
      have h2 : Real.exp (-«λ» * (T - t)) * Metric.infDist z (targets l) ≤
          Real.exp (-«λ» * (t₁ - t)) *
            (targetDistanceSwitchingCost targets z p p₁ +
              switchingCost f ℓ (targetDistanceSwitchingCost targets) T «λ» z t₁ α rest) :=
        (mul_le_mul_of_nonneg_right hexp_le Metric.infDist_nonneg).trans
          (mul_le_mul_of_nonneg_left (by linarith only [hC_ge, hrest_nn]) (Real.exp_nonneg _))
      linarith only [hint_nn, h1, h2]

/-- Coercive lower bound for `switchingValue` under Section 2.1's target-distance switching cost
`C(x, p, p') = \sum_j \chi_j(p, p') d(x, \mathcal{T}_j)` (line 268): whenever target `l` has not
yet been visited (`p^l = 0`),
`V(x, t, p) \ge e^{-\lambda (T - t)} (d(x, \mathcal{T}_l) - M(T - t))`. -/
theorem switchingValue_targetDistanceSwitchingCost_ge {d m N : ℕ} {A : Set (Euc m)}
    {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
    {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
    {T «λ» : ℝ} (hlam : 0 ≤ «λ») (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    (targets : Fin N → Set (Euc d)) {p : Fin N → Fin 2} {l : Fin N} (hpl : p l = 0)
    (x : Euc d) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Real.exp (-«λ» * (T - t)) *
        (Metric.infDist x (targets l) - modeDriftBound A f * (T - t)) ≤
      switchingValue A f ℓ (targetDistanceSwitchingCost targets) T «λ» x t p := by
  rw [switchingValue]
  refine le_csInf (nonempty_switchingCost f ℓ (targetDistanceSwitchingCost targets) T «λ»
    hA_ne x ht.2 p) ?_
  rintro _ ⟨α, sched, hα, rfl⟩
  exact switchingCost_targetDistanceSwitchingCost_ge hlam hf_cont hf_bdd hf_lip hℓ_nonneg
    targets hα ht.1 hpl x sched

private lemma hierarchicalStoppingValue_terminal_nonneg {d m N : ℕ} {A : Set (Euc m)}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    {C : Euc d → (Fin N → Fin 2) → (Fin N → Fin 2) → ℝ}
    (T «λ» : ℝ) (hA_ne : A.Nonempty)
    (hC_nn : ∀ x p, ∀ p' ∈ switchingSuccessors p, 0 ≤ C x p p') :
    ∀ (p : Fin N → Fin 2) (x : Euc d), 0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x T := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ p : Fin N → Fin 2, remainingTargets p = k →
      ∀ x : Euc d, 0 ≤ hierarchicalStoppingValue A f ℓ C T «λ» p x T from
    fun p x ↦ hmain (remainingTargets p) p rfl x
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p hrem x
    by_cases hp : p = terminalMode N
    · subst hp; simp
    · rw [hierarchicalStoppingValue_of_ne A f ℓ C T «λ» hp x T, stoppingValue_terminal hA_ne x,
        switchingObstacle_eq_finsetInf' A f ℓ C T «λ» hp x T, Finset.le_inf'_iff]
      intro p' hp'F
      have hp'_succ : p' ∈ switchingSuccessors p := (Finset.mem_filter.mp hp'F).2
      have hlt_k : remainingTargets p' < k :=
        hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hp'_succ
      exact add_nonneg (hC_nn x p p' hp'_succ) (ih (remainingTargets p') hlt_k p' rfl x)

/-- At the terminal horizon `t = T`, for any target `l` with `p^l = 0`, the obstacle `\psi_p(x, T)`
under `targetDistanceSwitchingCost` dominates `d(x, \mathcal{T}_l)`. -/
theorem infDist_le_switchingObstacle_terminal {d m N : ℕ} {A : Set (Euc m)}
    (f : Euc d → Euc m → (Fin N → Fin 2) → Euc d)
    (ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ)
    (T «λ» : ℝ) (hA_ne : A.Nonempty) (targets : Fin N → Set (Euc d))
    {p : Fin N → Fin 2} {l : Fin N} (hpl : p l = 0) (x : Euc d) :
    Metric.infDist x (targets l) ≤
      switchingObstacle A f ℓ (targetDistanceSwitchingCost targets) T «λ» p x T := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ q : Fin N → Fin 2, remainingTargets q = k → q l = 0 →
      Metric.infDist x (targets l) ≤
        switchingObstacle A f ℓ (targetDistanceSwitchingCost targets) T «λ» q x T from
    hmain (remainingTargets p) p rfl hpl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q hrem hql
    have hq_ne : q ≠ terminalMode N := fun h ↦ by simp [h] at hql
    rw [switchingObstacle_eq_finsetInf' A f ℓ (targetDistanceSwitchingCost targets) T «λ» hq_ne x T,
      Finset.le_inf'_iff]
    intro q' hq'F
    have hq'_succ : q' ∈ switchingSuccessors q := (Finset.mem_filter.mp hq'F).2
    have hlt_k : remainingTargets q' < k :=
      hrem ▸ remainingTargets_lt_of_mem_switchingSuccessors hq'_succ
    match hq'l : q' l with
    | 0 =>
      have hq'_ne : q' ≠ terminalMode N := fun h ↦ by simp [h] at hq'l
      have hih := ih (remainingTargets q') hlt_k q' rfl hq'l
      rw [hierarchicalStoppingValue_of_ne A f ℓ (targetDistanceSwitchingCost targets) T «λ»
        hq'_ne x T, stoppingValue_terminal hA_ne x]
      exact le_add_of_nonneg_of_le (targetDistanceSwitchingCost_nonneg targets x q q') hih
    | 1 =>
      exact le_add_of_le_of_nonneg (infDist_le_targetDistanceSwitchingCost targets x hql hq'l)
        (hierarchicalStoppingValue_terminal_nonneg f ℓ T «λ» hA_ne
          (fun y r r' _ ↦ targetDistanceSwitchingCost_nonneg targets y r r') q' x)

/-- For `d \ge 1` and any nonempty bounded target set `S \subseteq \mathbb{R}^d`, `d(x, S)` takes
arbitrarily large values on `\mathbb{R}^d`. -/
theorem exists_infDist_gt_of_isBounded {d : ℕ} (hd : 0 < d) {S : Set (Euc d)}
    (hS_bdd : Bornology.IsBounded S) (hS_ne : S.Nonempty) (K : ℝ) :
    ∃ x : Euc d, K < Metric.infDist x S := by
  obtain ⟨B, hB⟩ := hS_bdd.subset_closedBall 0
  let v : Euc d := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
  have hv_ne : v ≠ 0 := fun h0 ↦
    one_ne_zero (congr_fun (congrArg WithLp.ofLp h0) ⟨0, hd⟩)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let R : ℝ := max (K + max B 0 + 1) 0
  have hR_nn : 0 ≤ R := le_max_right _ _
  let x : Euc d := (R / ‖v‖) • v
  have hx_norm : ‖x‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_nn hv_pos.le), div_mul_cancel₀ R hv_pos.ne']
  refine ⟨x, lt_of_lt_of_le (b := R - max B 0) ?_ ?_⟩
  · have hR_ge : K + max B 0 + 1 ≤ R := le_max_left _ _
    linarith only [hR_ge]
  · refine (Metric.le_infDist hS_ne).mpr fun y hy ↦ ?_
    have hy_norm : ‖y‖ ≤ max B 0 := by
      have hm := hB hy
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left B 0)
    have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - y) y
    rw [dist_eq_norm]
    linarith only [hx_norm, hy_norm, htri]

/-- **Counterexample to Proposition 3 `(i)` (`\label{cont1}`, lines 1026–1033)**: Under Section
2.1's hypotheses with the paper's unbounded target-distance switching cost
`C(x, p, p') = \sum_j \chi_j(p, p') d(x, \mathcal{T}_j)` (line 268), for every `d \ge 1`, nonempty
compact targets `\mathcal{T}_j \subset \mathbb{R}^d`, and non-terminal mode `p \neq \bar{p}`, the
optimal switching value function `(x, t) \mapsto V(x, t, p)` is unbounded and hence does **not**
belong to `\mathrm{BUC}(\mathbb{R}^d \times [0, T])`. -/
theorem not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost
    {d m N : ℕ} {A : Set (Euc m)}
    {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
    {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
    {T «λ» : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (hlam : 0 ≤ «λ») (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    {targets : Fin N → Set (Euc d)}
    (htargets_comp : ∀ j, IsCompact (targets j))
    (htargets_ne : ∀ j, (targets j).Nonempty)
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) :
    ¬ IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
      (fun q : Euc d × ℝ ↦
        switchingValue A f ℓ (targetDistanceSwitchingCost targets) T «λ» q.1 q.2 p) := by
  intro hbuc
  obtain ⟨l, hpl, _⟩ := terminalMode_mem_switchingSuccessors hp |>.2
  obtain ⟨R, hR⟩ := hbuc.isBounded.subset_closedBall 0
  have hexp_pos : 0 < Real.exp (-«λ» * T) := Real.exp_pos _
  obtain ⟨x, hx⟩ := exists_infDist_gt_of_isBounded hd (htargets_comp l).isBounded (htargets_ne l)
    ((max R 0 + 1) / Real.exp (-«λ» * T) + modeDriftBound A f * T)
  have hge := switchingValue_targetDistanceSwitchingCost_ge hlam hA_ne hf_cont hf_bdd hf_lip
    hℓ_nonneg targets hpl x (t := 0) ⟨le_rfl, hT⟩
  rw [sub_zero] at hge
  have hgt : max R 0 + 1 <
      switchingValue A f ℓ (targetDistanceSwitchingCost targets) T «λ» x 0 p := by
    have hmul : max R 0 + 1 <
        Real.exp (-«λ» * T) * (Metric.infDist x (targets l) - modeDriftBound A f * T) := by
      have hsub : (max R 0 + 1) / Real.exp (-«λ» * T) <
          Metric.infDist x (targets l) - modeDriftBound A f * T := by linarith only [hx]
      have hm := mul_lt_mul_of_pos_left hsub hexp_pos
      rwa [mul_div_cancel₀ _ hexp_pos.ne'] at hm
    exact hmul.trans_le hge
  have hmem := hR ⟨(x, 0), ⟨trivial, le_rfl, hT⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hle : switchingValue A f ℓ (targetDistanceSwitchingCost targets) T «λ» x 0 p ≤ max R 0 :=
    (le_abs_self _).trans (hmem.trans (le_max_left R 0))
  linarith only [hgt, hle]

/-- **Counterexample to Proposition 3 `(ii)` (`\label{cont1}`, lines 1026–1033)**: Under Section
2.1's hypotheses with `C = targetDistanceSwitchingCost targets`, for every `d \ge 1`, nonempty
compact targets `\mathcal{T}_j \subset \mathbb{R}^d`, and `p \neq \bar{p}`, the backward optimal
stopping value function `V_p` does **not** belong to `\mathrm{BUC}(\mathbb{R}^d \times [0, T])`. -/
theorem not_isBoundedUniformContinuousOn_hierarchicalStoppingValue_targetDistanceSwitchingCost
    {d m N : ℕ} {A : Set (Euc m)}
    {f : Euc d → Euc m → (Fin N → Fin 2) → Euc d}
    {ℓ : Euc d → Euc m → (Fin N → Fin 2) → ℝ → ℝ}
    {T «λ» : ℝ} (hd : 0 < d) (hT : 0 ≤ T) (hlam : 0 ≤ «λ») (hA_ne : A.Nonempty)
    (hf_cont : ∀ p, ContinuousOn (fun q : Euc d × Euc m ↦ f q.1 q.2 p) (Set.univ ×ˢ A))
    (hf_bdd : ∀ p, Bornology.IsBounded ((fun q : Euc d × Euc m ↦ f q.1 q.2 p) '' (Set.univ ×ˢ A)))
    (hf_lip : ∀ p, ∃ L > 0, ∀ x y, ∀ a ∈ A, ‖f x a p - f y a p‖ ≤ L * ‖x - y‖)
    (hℓ_nonneg : ∀ x, ∀ a ∈ A, ∀ p, ∀ s ∈ Set.Icc 0 T, 0 ≤ ℓ x a p s)
    {targets : Fin N → Set (Euc d)}
    (htargets_comp : ∀ j, IsCompact (targets j))
    (htargets_ne : ∀ j, (targets j).Nonempty)
    {p : Fin N → Fin 2} (hp : p ≠ terminalMode N) :
    ¬ IsBoundedUniformContinuousOn (Set.univ ×ˢ Set.Icc 0 T)
      (Function.uncurry
        (hierarchicalStoppingValue A f ℓ (targetDistanceSwitchingCost targets) T «λ» p)) := by
  intro hbuc
  have heq := switchingValue_eq_hierarchicalStoppingValue hlam hA_ne hf_cont hf_bdd hf_lip
    hℓ_nonneg (fun x q q' _ ↦ targetDistanceSwitchingCost_nonneg targets x q q') p
  apply not_isBoundedUniformContinuousOn_switchingValue_targetDistanceSwitchingCost
    hd hT hlam hA_ne hf_cont hf_bdd hf_lip hℓ_nonneg htargets_comp htargets_ne hp
  exact hbuc.congr fun q hq ↦ (heq q.1 q.2 hq.2).symm

end UnboundedSwitchingCounterexample

end Papers.arxiv_2012_07705
