module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vartika Singh, Veeraruna Kavitha,
   "Asymmetric Information Acquisition Games", arXiv:2009.02053v1,
   https://arxiv.org/abs/2009.02053. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2009_02053.HamiltonJacobiComparison
public import Papers.arxiv_2009_02053.TrajectoryPayoff

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.ProjIcc

/-!
# Multi-Stage Dynamic Programming Equations and Bellman Verification

This module formalizes the $M$-stage dynamic programming value functions, stage weights, and
stage-0 Bellman equation of `arXiv:2009.02053v1`.

## Main declarations

- `dpStageValue`, `dpValueFun` ($v_k^i(z; \pi^j)$), and `dpWeight` ($h_k^i(s; \pi^j)$).
- Backward-induction regularity (`lipschitzOnWith_dpWeight`, `continuousOn_dpWeight`) and
  monotonicity (`antitoneOn_dpWeight`, `dpValueFun_antitoneOn`).
- Single-stage HJB existence, uniqueness, Lipschitz regularity, and control attainment on each
  dynamic programming stage (`dpStage_thm3`).
- Stagewise optimality (`IsStageOptimalStrategy`) and stage-0 Bellman inequality/equality
  (`single_stage_dp_bellman_zero`).

## Source correspondence

- `CDC_Partial_2M_Locks.tex` Section 3 (Eqs. (8)–(10), `CDC_Partial_2M_Locks.tex:323-350`),
  Theorem 3 (`CDC_Partial_2M_Locks.tex:387-395`), and Lemma 2
  (`CDC_Partial_2M_Locks.tex:424-430`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped Topology Interval NNReal ENNReal

namespace Papers.arxiv_2009_02053

/-! ### Backward-Recursive DP Value Functions and Stage Weights -/

/-- Backward-recursive DP continuation value $v_k^i((1, s); \pi^{-i})$ parameterized by the
number `rem` of remaining locks (`rem = p.numLocks - k`). -/
noncomputable def dpStageValue (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | rem + 1, s =>
    let k := p.numLocks - (rem + 1)
    closedFormReducedValue
      (fun t ↦ (lockReward p i k + dpStageValue p i π rem t) * opponentSurvival p i k π t)
      p.tradeoff (p.maxRate i) p.horizon s

/-- Definitional unfolding of `dpStageValue` at base `0`. -/
@[simp]
theorem dpStageValue_zero (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (s : ℝ) :
    dpStageValue p i π 0 s = 0 :=
  rfl

/-- Definitional unfolding of `dpStageValue` at successor `rem + 1`. -/
theorem dpStageValue_succ (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (rem : ℕ) (s : ℝ) :
    dpStageValue p i π (rem + 1) s =
      closedFormReducedValue
        (fun t ↦ (lockReward p i (p.numLocks - (rem + 1)) + dpStageValue p i π rem t) *
          opponentSurvival p i (p.numLocks - (rem + 1)) π t)
        p.tradeoff (p.maxRate i) p.horizon s :=
  rfl

/-- Multi-stage dynamic programming value function $v_k^i(z; \pi^{-i})$ (vanishing outside
reachable states with `z.successful = true` and `0 ≤ z.prevContact ≤ p.horizon`). -/
noncomputable def dpValueFun (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (z : DecisionState) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) : ℝ :=
  if z.successful ∧ 0 ≤ z.prevContact ∧ z.prevContact ≤ p.horizon then
    dpStageValue p i π (p.numLocks - k) z.prevContact
  else
    0

/-- Definitional unfolding of `dpValueFun`. -/
theorem dpValueFun_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (z : DecisionState) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpValueFun p i k z π =
      if z.successful ∧ 0 ≤ z.prevContact ∧ z.prevContact ≤ p.horizon then
        dpStageValue p i π (p.numLocks - k) z.prevContact
      else
        0 :=
  rfl

@[simp]
theorem dpValueFun_of_ge (p : AcquisitionGameParams) (i : Fin p.numPlayers) {k : ℕ}
    (hk : p.numLocks ≤ k) (z : DecisionState)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpValueFun p i k z π = 0 := by
  rw [dpValueFun_def, Nat.sub_eq_zero_of_le hk, dpStageValue_zero]
  split_ifs <;> rfl

@[simp]
theorem dpValueFun_of_false (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (s : ℝ) (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpValueFun p i k ⟨false, s⟩ π = 0 := by
  rw [dpValueFun_def]
  simp

theorem dpValueFun_of_horizon_lt (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    {z : DecisionState} (hz : p.horizon < z.prevContact)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpValueFun p i k z π = 0 := by
  rw [dpValueFun_def, ite_eq_right]
  rintro ⟨_, _, hle⟩
  linarith only [hz, hle]

theorem dpValueFun_true_of_mem {p : AcquisitionGameParams} (i : Fin p.numPlayers) (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc 0 p.horizon)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpValueFun p i k ⟨true, s⟩ π = dpStageValue p i π (p.numLocks - k) s := by
  rw [dpValueFun_def, ite_eq_left ⟨rfl, hs.1, hs.2⟩]

/-- Stage-$k$ optimal control weight function
$$h_k^i(s; \pi^{-i}) := \big(c_k^i + v_{k+1}^i((1, s); \pi^{-i})\big)\,\eta_k^i(s; \pi^{-i}).$$ -/
noncomputable def dpWeight (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (s : ℝ) : ℝ :=
  (lockReward p i k + dpValueFun p i (k + 1) ⟨true, s⟩ π) * opponentSurvival p i k π s

/-- Definitional unfolding of `dpWeight`. -/
theorem dpWeight_def (p : AcquisitionGameParams) (i : Fin p.numPlayers) (k : ℕ)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) (s : ℝ) :
    dpWeight p i k π s =
      (lockReward p i k + dpValueFun p i (k + 1) ⟨true, s⟩ π) * opponentSurvival p i k π s :=
  rfl

/-- Congruence of `optimalStageThreshold` under equality of weight functions on $[0, T]$. -/
theorem optimalStageThreshold_congr {h₁ h₂ : ℝ → ℝ} {ν T : ℝ}
    (heq : Set.EqOn h₁ h₂ (Set.Icc 0 T)) :
    optimalStageThreshold h₁ ν T = optimalStageThreshold h₂ ν T := by
  rw [optimalStageThreshold_def, optimalStageThreshold_def]
  congr 1
  ext t
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (⟨ht, hle⟩ | rfl)
    · exact Or.inl ⟨ht, heq ht ▸ hle⟩
    · exact Or.inr rfl
  · rintro (⟨ht, hle⟩ | rfl)
    · exact Or.inl ⟨ht, heq ht ▸ hle⟩
    · exact Or.inr rfl

/-- Congruence of `closedFormReducedValue` under equality of weight functions on $[0, T]$. -/
theorem closedFormReducedValue_congr {h₁ h₂ : ℝ → ℝ} {ν β T : ℝ} (hT : 0 ≤ T)
    (heq : Set.EqOn h₁ h₂ (Set.Icc 0 T)) {s : ℝ} (hs : 0 ≤ s) :
    closedFormReducedValue h₁ ν β T s = closedFormReducedValue h₂ ν β T s := by
  rw [closedFormReducedValue_def, closedFormReducedValue_def, optimalStageThreshold_congr heq]
  split_ifs with hlt
  · congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hlt.le] at ht
    have ht0T : t ∈ Set.Icc 0 T :=
      ⟨hs.trans ht.1, ht.2.trans (optimalStageThreshold_mem_Icc hT).2⟩
    rw [heq ht0T]
  · rfl

private lemma lipschitzOnWith_mul_of_bdd {f g : ℝ → ℝ} {s : Set ℝ} {Kf Kg Mf Mg : ℝ≥0}
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hfb : ∀ x ∈ s, |f x| ≤ Mf) (hgb : ∀ x ∈ s, |g x| ≤ Mg) :
    LipschitzOnWith (Kf * Mg + Mf * Kg) (fun x ↦ f x * g x) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have h1 : |f x - f y| ≤ Kf * |x - y| := by
    simpa [Real.dist_eq] using hf.dist_le_mul x hx y hy
  have h2 : |g x - g y| ≤ Kg * |x - y| := by
    simpa [Real.dist_eq] using hg.dist_le_mul x hx y hy
  have hsplit : f x * g x - f y * g y = (f x - f y) * g y + f x * (g x - g y) := by ring
  rw [Real.dist_eq, hsplit, Real.dist_eq]
  calc |(f x - f y) * g y + f x * (g x - g y)|
      ≤ |(f x - f y) * g y| + |f x * (g x - g y)| := abs_add_le _ _
    _ = |f x - f y| * |g y| + |f x| * |g x - g y| := by rw [abs_mul, abs_mul]
    _ ≤ (Kf * |x - y|) * Mg + Mf * (Kg * |x - y|) :=
        add_le_add (mul_le_mul h1 (hgb y hy) (abs_nonneg _) (by positivity))
          (mul_le_mul (hfb x hx) h2 (abs_nonneg _) (by positivity))
    _ = ((Kf * Mg + Mf * Kg : ℝ≥0) : ℝ) * |x - y| := by push_cast; ring

private lemma antitoneOn_mul_of_nonneg {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : AntitoneOn f s) (hg : AntitoneOn g s)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    AntitoneOn (fun x ↦ f x * g x) s := fun x hx y hy hxy ↦
  mul_le_mul (hf hx hy hxy) (hg hx hy hxy) (hg0 y hy) (hf0 x hx)

/-! ### Backward Induction for Regularity and Monotonicity of `dpStageValue` and `dpWeight` -/

private lemma dpStageValue_props {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) (rem : ℕ) :
    (∀ s ∈ Set.Icc 0 p.horizon, 0 ≤ dpStageValue p i π rem s) ∧
      AntitoneOn (dpStageValue p i π rem) (Set.Icc 0 p.horizon) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (dpStageValue p i π rem) (Set.Icc 0 p.horizon) := by
  induction rem with
  | zero =>
    refine ⟨fun _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ le_rfl, 0, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp
  | succ rem ih =>
    set k := p.numLocks - (rem + 1)
    let h : ℝ → ℝ := fun t ↦ (lockReward p i k + dpStageValue p i π rem t) *
      opponentSurvival p i k π t
    have hh_nonneg : ∀ t ∈ Set.Icc 0 p.horizon, 0 ≤ lockReward p i k + dpStageValue p i π rem t :=
      fun t ht ↦ add_nonneg (lockReward_nonneg hp i k) (ih.1 t ht)
    have hh_anti : AntitoneOn h (Set.Icc 0 p.horizon) := by
      refine antitoneOn_mul_of_nonneg (fun x hx y hy hxy ↦ ?_)
        (fun x hx y hy hxy ↦ opponentSurvival_antitone hp i k hπ hx.1 hxy hy.2)
        hh_nonneg (fun t _ ↦ (opponentSurvival_pos p i k π t).le)
      exact add_le_add le_rfl (ih.2.1 hx hy hxy)
    obtain ⟨Kv, hKv⟩ := ih.2.2
    obtain ⟨Ks, hKs⟩ := lipschitzOnWith_opponentSurvival hp i k hπ
    have hsum_lip : LipschitzOnWith Kv (fun t ↦ lockReward p i k + dpStageValue p i π rem t)
        (Set.Icc 0 p.horizon) := by
      simpa using (LipschitzWith.const (lockReward p i k)).lipschitzOnWith.add hKv
    obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum_lip.continuousOn
    have hMv_nn : 0 ≤ Mv := (abs_nonneg _).trans (hMv 0 ⟨le_rfl, hp.horizon_nonneg⟩)
    have hh_lip : LipschitzOnWith (Kv * 1 + ⟨Mv, hMv_nn⟩ * Ks) h (Set.Icc 0 p.horizon) :=
      lipschitzOnWith_mul_of_bdd (Mf := ⟨Mv, hMv_nn⟩) (Mg := 1) hsum_lip hKs
        (fun t ht ↦ (Real.norm_eq_abs _).symm.trans_le (hMv t ht))
        (fun t ht ↦ by
          rw [abs_of_nonneg (opponentSurvival_pos p i k π t).le]
          exact opponentSurvival_le_one hp i k hπ ht.1 ht.2)
    have hh_cont : ContinuousOn h (Set.Icc 0 p.horizon) := hh_lip.continuousOn
    refine ⟨fun s hs ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [dpStageValue_succ]
      exact closedFormReducedValue_nonneg hp.horizon_nonneg (hp.maxRate_pos i).le hs.1
    · rw [dpStageValue_succ, dpStageValue_succ]
      exact closedFormReducedValue_antitoneOn hp.horizon_nonneg (hp.maxRate_pos i).le hh_cont
        hh_anti hx.1 hy.1 hxy
    · exact lipschitzOnWith_closedFormReducedValue hp.horizon_nonneg (hp.maxRate_pos i).le hh_cont

theorem dpWeight_nonneg {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) {s : ℝ} (hs : s ∈ Set.Icc 0 p.horizon) :
    0 ≤ dpWeight p i k π s := by
  rw [dpWeight_def, dpValueFun_true_of_mem i (k + 1) hs π]
  exact mul_nonneg
    (add_nonneg (lockReward_nonneg hp i k)
      ((dpStageValue_props hp i hπ (p.numLocks - (k + 1))).1 s hs))
    (opponentSurvival_pos p i k π s).le

theorem antitoneOn_dpWeight {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    AntitoneOn (dpWeight p i k π) (Set.Icc 0 p.horizon) := by
  have hprops := dpStageValue_props hp i hπ (p.numLocks - (k + 1))
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  rw [dpWeight_def, dpWeight_def, dpValueFun_true_of_mem i (k + 1) hs₁ π,
    dpValueFun_true_of_mem i (k + 1) hs₂ π]
  refine mul_le_mul (add_le_add le_rfl (hprops.2.1 hs₁ hs₂ hs₁₂))
    (opponentSurvival_antitone hp i k hπ hs₁.1 hs₁₂ hs₂.2)
    (opponentSurvival_pos p i k π s₂).le
    (add_nonneg (lockReward_nonneg hp i k) (hprops.1 s₁ hs₁))

theorem lipschitzOnWith_dpWeight {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (dpWeight p i k π) (Set.Icc 0 p.horizon) := by
  have hprops := dpStageValue_props hp i hπ (p.numLocks - (k + 1))
  obtain ⟨Kv, hKv⟩ := hprops.2.2
  obtain ⟨Ks, hKs⟩ := lipschitzOnWith_opponentSurvival hp i k hπ
  have hsum_lip : LipschitzOnWith Kv
      (fun t ↦ lockReward p i k + dpStageValue p i π (p.numLocks - (k + 1)) t)
      (Set.Icc 0 p.horizon) := by
    simpa using (LipschitzWith.const (lockReward p i k)).lipschitzOnWith.add hKv
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum_lip.continuousOn
  have hMv_nn : 0 ≤ Mv := (abs_nonneg _).trans (hMv 0 ⟨le_rfl, hp.horizon_nonneg⟩)
  have hprod := lipschitzOnWith_mul_of_bdd (Mf := ⟨Mv, hMv_nn⟩) (Mg := 1) hsum_lip hKs
    (fun t ht ↦ (Real.norm_eq_abs _).symm.trans_le (hMv t ht))
    (fun t ht ↦ by
      rw [abs_of_nonneg (opponentSurvival_pos p i k π t).le]
      exact opponentSurvival_le_one hp i k hπ ht.1 ht.2)
  refine ⟨Kv * 1 + ⟨Mv, hMv_nn⟩ * Ks, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul] at hprod ⊢
  intro x hx y hy
  rw [dpWeight_def, dpWeight_def, dpValueFun_true_of_mem i (k + 1) hx π,
    dpValueFun_true_of_mem i (k + 1) hy π]
  exact hprod x hx y hy

theorem continuousOn_dpWeight {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ContinuousOn (dpWeight p i k π) (Set.Icc 0 p.horizon) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_dpWeight hp i k hπ
  exact hK.continuousOn

theorem lipschitzOnWith_dpStageValue {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (dpStageValue p i π (p.numLocks - k)) (Set.Icc 0 p.horizon) :=
  (dpStageValue_props hp i hπ (p.numLocks - k)).2.2

theorem dpValueFun_eq_closedFormReducedValue {p : AcquisitionGameParams}
    (i : Fin p.numPlayers) {k : ℕ} (hk : k < p.numLocks)
    {s : ℝ} (hs : s ∈ Set.Icc 0 p.horizon)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks) :
    dpValueFun p i k ⟨true, s⟩ π =
      closedFormReducedValue (dpWeight p i k π) p.tradeoff (p.maxRate i) p.horizon s := by
  rw [dpValueFun_true_of_mem i k hs π]
  set rem := p.numLocks - (k + 1)
  have hsub_eq : p.numLocks - k = rem + 1 := by omega
  have hk_eq : p.numLocks - (rem + 1) = k := by omega
  rw [hsub_eq, dpStageValue_succ, hk_eq]
  refine closedFormReducedValue_congr (hs.1.trans hs.2) (fun t ht ↦ ?_) hs.1
  rw [dpWeight_def, dpValueFun_true_of_mem i (k + 1) ht π]

theorem dpValueFun_eq_stageValueFun {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) {k : ℕ} (hk : k < p.numLocks)
    {s : ℝ} (hs : s ∈ Set.Icc 0 p.horizon)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    dpValueFun p i k ⟨true, s⟩ π =
      stageValueFun (dpWeight p i k π) p.tradeoff (p.maxRate i) s p.horizon 0 := by
  rw [dpValueFun_eq_closedFormReducedValue i hk hs π,
    ← stageValueFun_zero_eq_closedFormReducedValue hs.1 hs.2 (hp.maxRate_pos i).le
      (continuousOn_dpWeight hp i k hπ) (antitoneOn_dpWeight hp i k hπ)]

/-- Single-stage HJB characterization instantiated on dynamic programming stage `k`:
for any admissible strategy profile $\pi$, the $k$-th stage DP optimal control problem with weight
`dpWeight p i k π` admits a unique continuous viscosity solution, is Lipschitz on `[0, T] × [-R, R]`
and locally Lipschitz on `[0, T] × ℝ`, and attains its optimum via an admissible threshold control
for every starting time `s ∈ [0, T]` and all `x ∈ ℝ`. -/
theorem dpStage_thm3 {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    IsStageHJBSolution (dpWeight p i k π) p.tradeoff (p.maxRate i) p.horizon
      (fun s x ↦ stageValueFun (dpWeight p i k π) p.tradeoff (p.maxRate i) s p.horizon x) ∧
    (∀ u' : ℝ → ℝ → ℝ,
      IsStageHJBSolution (dpWeight p i k π) p.tradeoff (p.maxRate i) p.horizon u' →
      ∀ s ∈ Set.Icc 0 p.horizon, ∀ x : ℝ,
        u' s x = stageValueFun (dpWeight p i k π) p.tradeoff (p.maxRate i) s p.horizon x) ∧
    ((∀ R : ℝ≥0, ∃ K : ℝ≥0, LipschitzOnWith K
      (fun q : ℝ × ℝ ↦ stageValueFun (dpWeight p i k π) p.tradeoff (p.maxRate i) q.1 p.horizon q.2)
      (Set.Icc 0 p.horizon ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ))) ∧
      LocallyLipschitzOn (Set.Icc 0 p.horizon ×ˢ Set.univ)
        (fun q : ℝ × ℝ ↦
          stageValueFun (dpWeight p i k π) p.tradeoff (p.maxRate i) q.1 p.horizon q.2)) ∧
    (∀ s ∈ Set.Icc 0 p.horizon, ∃ aOpt : OpenLoopPolicy,
      (∀ t, 0 ≤ aOpt t ∧ aOpt t ≤ p.maxRate i) ∧
      ∀ x : ℝ, IsOptimalStageControl (dpWeight p i k π) p.tradeoff (p.maxRate i) s p.horizon x
        aOpt) :=
  thm_existance hp.horizon_nonneg (hp.maxRate_pos i).le
    (continuousOn_dpWeight hp i k hπ) (antitoneOn_dpWeight hp i k hπ)

/-! ### Stagewise Optimality Predicate and Multi-Stage DP Verification -/

/-- Stagewise optimality of strategy $\sigma$ against opponent strategies $\pi^{-i}$:
for every lock `k` and decision state `z = ⟨true, s⟩` with `0 ≤ s ≤ T`, $\sigma_k(z)$ solves the
stage-`k` optimal control problem from initial state `0`. -/
def IsStageOptimalStrategy (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (σ : PlayerStrategy p.numLocks) : Prop :=
  IsAdmissibleStrategy p i σ ∧
    ∀ (k : Fin p.numLocks) (s : ℝ), s ∈ Set.Icc 0 p.horizon →
      IsOptimalStageControl (dpWeight p i k.1 π) p.tradeoff (p.maxRate i) s p.horizon 0
        (σ k ⟨true, s⟩)

/-- Definitional unfolding of `IsStageOptimalStrategy`. -/
theorem isStageOptimalStrategy_def (p : AcquisitionGameParams) (i : Fin p.numPlayers)
    (π : Fin p.numPlayers → PlayerStrategy p.numLocks)
    (σ : PlayerStrategy p.numLocks) :
    IsStageOptimalStrategy p i π σ =
      (IsAdmissibleStrategy p i σ ∧
        ∀ (k : Fin p.numLocks) (s : ℝ), s ∈ Set.Icc 0 p.horizon →
          IsOptimalStageControl (dpWeight p i k.1 π) p.tradeoff (p.maxRate i) s p.horizon 0
            (σ k ⟨true, s⟩)) :=
  rfl

/-- Measurability and uniform bound of the dynamic programming value process along `π'`. -/
theorem measurable_and_bound_dpValueProcess {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π π' : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    (hπ' : ∀ m, IsAdmissibleStrategy p m (π' m)) (k : ℕ) :
    Measurable (fun ω ↦ dpValueFun p i k (decisionStateProcess p i π' k ω) π) ∧
      ∃ B : ℝ, ∀ ω, ‖dpValueFun p i k (decisionStateProcess p i π' k ω) π‖ ≤ B := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_dpStageValue hp i k hπ
  have hcont_proj : Continuous (fun t : ℝ ↦
      dpStageValue p i π (p.numLocks - k) (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
    (continuousOn_iff_continuous_domRestrict.mp hK.continuousOn).comp continuous_projIcc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hK.continuousOn
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hp.horizon_nonneg⟩)
  have hm_z := measurable_decisionStateProcess hp i hπ' k
  have hcond : MeasurableSet { ω : GameSampleSpace p.numPlayers p.numLocks |
      (decisionStateProcess p i π' k ω).successful = true ∧
      0 ≤ (decisionStateProcess p i π' k ω).prevContact ∧
      (decisionStateProcess p i π' k ω).prevContact ≤ p.horizon } := by
    rw [Set.ofPred_and, Set.ofPred_and]
    exact (hm_z.1 (measurableSet_singleton true)).inter
      ((measurableSet_le measurable_const hm_z.2).inter
        (measurableSet_le hm_z.2 measurable_const))
  have heq : (fun ω ↦ dpValueFun p i k (decisionStateProcess p i π' k ω) π) =
      fun ω ↦ if (decisionStateProcess p i π' k ω).successful = true ∧
          0 ≤ (decisionStateProcess p i π' k ω).prevContact ∧
          (decisionStateProcess p i π' k ω).prevContact ≤ p.horizon then
        dpStageValue p i π (p.numLocks - k)
          (Set.projIcc 0 p.horizon hp.horizon_nonneg (decisionStateProcess p i π' k ω).prevContact)
      else 0 := by
    ext ω
    rw [dpValueFun_def]
    split_ifs with hok
    · rw [Set.projIcc_of_mem hp.horizon_nonneg ⟨hok.2.1, hok.2.2⟩]
    · rfl
  refine ⟨?_, B, fun ω ↦ ?_⟩
  · rw [heq]
    exact Measurable.ite hcond (hcont_proj.measurable.comp hm_z.2) measurable_const
  · rw [congrFun heq ω]
    split_ifs
    · exact hB _ (Set.projIcc 0 p.horizon hp.horizon_nonneg _).2
    · rw [norm_zero]; exact hB_nn

/-- Monotonicity of dynamic programming value functions: for every stage $k \in \mathbb{N}$ and
admissible opponent strategy profile $\pi$, the value function
$s \mapsto v_k^i((1, s); \pi^{-i})$ is antitone on $[0, T]$. -/
theorem dpValueFun_antitoneOn {p : AcquisitionGameParams} (hp : IsValidGameParams p)
    (i : Fin p.numPlayers) (k : ℕ) {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m)) :
    AntitoneOn (fun s ↦ dpValueFun p i k ⟨true, s⟩ π) (Set.Icc 0 p.horizon) := by
  intro s₁ hs₁ s₂ hs₂ hs₁₂
  dsimp only
  rw [dpValueFun_true_of_mem i k hs₁ π, dpValueFun_true_of_mem i k hs₂ π]
  exact (dpStageValue_props hp i hπ (p.numLocks - k)).2.1 hs₁ hs₂ hs₁₂

/-- **Stage-0 Bellman Integral Identity**:
integrating out all players' stage-0 exponential clocks evaluates stage-0 payoff plus
continuation `dpValueFun p i 1` to `stageControlObjective (dpWeight p i 0 π)` at
`σ ⟨0, hp.numLocks_pos⟩ initialState`. -/
theorem stage_zero_bellman_identity {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {σ : PlayerStrategy p.numLocks} (hσ : IsAdmissibleStrategy p i σ) :
    let π' := Function.update π i σ
    (∫ ω, (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
        dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
      ∂(gameMeasure p.numPlayers p.numLocks)) =
      stageControlObjective (dpWeight p i 0 π) p.tradeoff (p.maxRate i) 0 p.horizon 0
        (σ ⟨0, hp.numLocks_pos⟩ initialState) := by
  intro π'
  have hπ' : ∀ m, IsAdmissibleStrategy p m (π' m) := fun m ↦ by
    by_cases hm : m = i
    · subst hm; simpa [π'] using hσ
    · simpa [π', hm] using hπ m
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  set a0 := σ ⟨0, hp.numLocks_pos⟩ initialState
  have ha0_adm : IsAdmissibleControl p i 0 a0 := hσ.control ⟨0, hp.numLocks_pos⟩ initialState
  have ha0_stage : IsStageAdmissibleControl (p.maxRate i) 0 p.horizon a0 :=
    (isStageAdmissibleControl_iff_isAdmissibleControl i 0 a0).mpr ha0_adm
  have ha0_eq : π' i ⟨0, hp.numLocks_pos⟩ initialState = a0 := by simp [π', a0]
  set P : Fin p.numPlayers × Fin p.numLocks → Prop := fun q ↦ q.2 = ⟨0, hp.numLocks_pos⟩
  have hmp := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ (expMeasure 1 : Measure ℝ)) P
  set e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin p.numPlayers × Fin p.numLocks ↦ ℝ) P
  let e0 : (Fin p.numPlayers → ℝ) ≃ᵐ ({ q : Fin p.numPlayers × Fin p.numLocks // P q } → ℝ) :=
    { toFun := fun x q ↦ x q.1.1
      invFun := fun y m ↦ y ⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext ⟨⟨m, l⟩, hl⟩; cases (hl : l = _); rfl
      measurable_toFun := Measurable.of_eval
        fun (q : { q : Fin p.numPlayers × Fin p.numLocks // P q }) ↦ measurable_pi_apply q.1.1
      measurable_invFun := Measurable.of_eval fun (m : Fin p.numPlayers) ↦
        measurable_pi_apply _ }
  have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin p.numPlayers ↦ expMeasure 1)
      (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // P q } ↦ expMeasure 1) := by
    refine ⟨e0.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have hpre : e0 ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ fun m : Fin p.numPlayers ↦ s ⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, e0, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h m ↦ h ⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩,
        fun h ⟨⟨m, l⟩, hl⟩ ↦ by cases (hl : l = _); exact h m⟩
    rw [e0.map_apply, hpre, Measure.pi_pi]
    refine Finset.prod_bij
      (fun (m : Fin p.numPlayers) _ ↦
        (⟨(m, ⟨0, hp.numLocks_pos⟩), rfl⟩ : { q : Fin p.numPlayers × Fin p.numLocks // P q }))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ hab ↦ congrArg (Prod.fst ∘ Subtype.val) hab)
      (fun ⟨⟨m, l⟩, hl⟩ _ ↦ ⟨m, Finset.mem_univ _, Subtype.ext (Prod.ext rfl hl.symm)⟩)
      (fun _ _ ↦ rfl)
  let f0 : (Fin p.numPlayers → ℝ) → ℝ := fun x ↦
    let τi := contactTime p.horizon 0 a0 (x i)
    let ok := decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
      τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (x m))
    (if ok then lockReward p i 0 + dpValueFun p i 1 ⟨true, τi⟩ π else 0) -
      p.tradeoff * cumRate a0 0 (min p.horizon τi)
  have hf0_eq : ∀ ω, realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
      dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π = f0 (e0.symm (e ω).1) := by
    intro ω
    have hτ_opp : ∀ m ∈ Finset.univ.erase i,
        stageZeroContact p m π' ω =
        contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
          (e0.symm (e ω).1 m) := fun m hm ↦ by
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      have hx_m : e0.symm (e ω).1 m = ω (m, ⟨0, hp.numLocks_pos⟩) := rfl
      rw [hx_m, stageZeroContact_def, dite_eq_left hp.numLocks_pos]
      dsimp only [π']
      rw [Function.update_of_ne hmi]
    have hτ_self : stageZeroContact p i π' ω = contactTime p.horizon 0 a0 (e0.symm (e ω).1 i) := by
      have hx_i : e0.symm (e ω).1 i = ω (i, ⟨0, hp.numLocks_pos⟩) := rfl
      rw [hx_i, stageZeroContact_def, dite_eq_left hp.numLocks_pos, ha0_eq]
    rw [realizedStagePayoff_def, decisionStateProcess_zero, decisionStateProcess_one]
    dsimp only [f0]
    rw [initialState_successful, initialState_prevContact, ite_eq_left rfl, hτ_self]
    set τi := contactTime p.horizon 0 a0 (e0.symm (e ω).1 i)
    set ok := decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
      τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) (e0.symm (e ω).1 m))
    have hdec_eq : decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
        τi < stageZeroContact p m π' ω) = ok := by
      congr 1; apply propext; constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm ↦ (hτ_opp m hm) ▸ h2 m hm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun m hm ↦ (hτ_opp m hm).symm ▸ h2 m hm⟩
    rw [hdec_eq, ha0_eq]
    by_cases hok : ok = true
    · rw [hok, ite_eq_left rfl, ite_eq_left rfl, lockReward_of_lt p i hp.numLocks_pos]
      ring
    · have hok_f : ok = false := Bool.eq_false_iff.mpr hok
      rw [hok_f, ite_eq_right (by decide), ite_eq_right (by decide), dpValueFun_of_false]
      ring
  have hsplit_int : ∫ ω, (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
      dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
      ∂(gameMeasure p.numPlayers p.numLocks) =
      ∫ x : Fin p.numPlayers → ℝ, f0 x ∂(Measure.pi fun _ ↦ expMeasure 1) := by
    have h1 : (fun ω ↦ realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
        dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π) =
        fun ω ↦ f0 (e0.symm (e ω).1) := funext hf0_eq
    rw [gameMeasure_def, h1, ← (hmp.integral_comp' (fun z ↦ f0 (e0.symm z.1))).symm]
    have _ : IsProbabilityMeasure
        (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦ expMeasure 1) :=
      Measure.pi.instIsProbabilityMeasure _
    have hint0_prod : Integrable (fun z : ({ q // P q } → ℝ) × ({ q // ¬P q } → ℝ) ↦
        f0 (e0.symm z.1))
        ((Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // P q } ↦
            expMeasure 1).prod
          (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦
            expMeasure 1)) := by
      have hm_r := measurable_and_bound_realizedStagePayoff hp i ⟨0, hp.numLocks_pos⟩ hπ'
      have hm_v := measurable_and_bound_dpValueProcess hp i hπ hπ' 1
      have hint0 : Integrable (fun ω ↦ realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
          dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
          (gameMeasure p.numPlayers p.numLocks) :=
        (Integrable.of_bound hm_r.1.aestronglyMeasurable _ (ae_of_all _ hm_r.2)).add
          (Integrable.of_bound hm_v.1.aestronglyMeasurable _ (ae_of_all _ hm_v.2.choose_spec))
      have heq_f : (fun ω ↦ realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
          dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π) ∘ e.symm =
          fun z ↦ f0 (e0.symm z.1) := by
        ext z
        simp only [Function.comp_apply, hf0_eq, MeasurableEquiv.apply_symm_apply]
      rw [← heq_f]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by simpa [gameMeasure_def] using hint0)
    rw [integral_prod _ hint0_prod]
    simp only [integral_const, probReal_univ, one_smul]
    have hcomp0 := (hmp0.integral_comp' (fun z : { q // P q } → ℝ ↦ f0 (e0.symm z))).symm
    have hid0 : (fun x : Fin p.numPlayers → ℝ ↦ f0 (e0.symm (e0 x))) = f0 := by
      ext x
      rw [e0.symm_apply_apply]
    rwa [hid0] at hcomp0
  set P_i : Fin p.numPlayers → Prop := fun m ↦ m ≠ i
  have hmp_i := measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin p.numPlayers ↦ (expMeasure 1 : Measure ℝ)) P_i
  set e_i := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin p.numPlayers ↦ ℝ) P_i
  have htau_meas : ∀ m, Measurable (fun y : ℝ ↦
      contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState) y) := fun _ ↦
    measurable_contactTime p.horizon 0 _
  have hf0_int : Integrable f0 (Measure.pi fun _ ↦ expMeasure 1) := by
    have hm_r := measurable_and_bound_realizedStagePayoff hp i ⟨0, hp.numLocks_pos⟩ hπ'
    have hm_v := measurable_and_bound_dpValueProcess hp i hπ hπ' 1
    have hint0 : Integrable (fun ω ↦ realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
        dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
        (gameMeasure p.numPlayers p.numLocks) :=
      (Integrable.of_bound hm_r.1.aestronglyMeasurable _ (ae_of_all _ hm_r.2)).add
        (Integrable.of_bound hm_v.1.aestronglyMeasurable _ (ae_of_all _ hm_v.2.choose_spec))
    have hcomp1 : Integrable (fun z ↦ f0 (e0.symm z.1))
        ((Measure.pi fun _ : { q // P q } ↦ expMeasure 1).prod
          (Measure.pi fun _ : { q // ¬P q } ↦ expMeasure 1)) := by
      have heq_f : (fun ω ↦ realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
          dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π) ∘ e.symm =
          fun z ↦ f0 (e0.symm z.1) := by
        ext z
        simp only [Function.comp_apply, hf0_eq, MeasurableEquiv.apply_symm_apply]
      rw [← heq_f]
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
        (by simpa [gameMeasure_def] using hint0)
    have _ : IsProbabilityMeasure
        (Measure.pi fun _ : { q : Fin p.numPlayers × Fin p.numLocks // ¬P q } ↦ expMeasure 1) :=
      Measure.pi.instIsProbabilityMeasure _
    have hcomp2 : Integrable (fun z : { q // P q } → ℝ ↦ f0 (e0.symm z))
        (Measure.pi fun _ : { q // P q } ↦ expMeasure 1) :=
      hcomp1.integral_prod_left.congr (ae_of_all _ fun z ↦ by
        simp [integral_const, probReal_univ])
    have heq_f0 : (fun z : { q // P q } → ℝ ↦ f0 (e0.symm z)) ∘ e0 = f0 := by
      ext x; simp [e0.symm_apply_apply]
    rw [← heq_f0]
    exact (hmp0.integrable_comp_emb e0.measurableEmbedding).mpr hcomp2
  have hf0_prod : Integrable (fun z ↦ f0 (e_i.symm z))
      ((Measure.pi fun _ : { m : Fin p.numPlayers // P_i m } ↦ expMeasure 1).prod
        (Measure.pi fun _ : { m : Fin p.numPlayers // ¬P_i m } ↦ expMeasure 1)) :=
    (hmp_i.symm.integrable_comp_emb e_i.symm.measurableEmbedding).mpr hf0_int
  let e_self : ℝ ≃ᵐ ({ m : Fin p.numPlayers // ¬P_i m } → ℝ) :=
    { toFun := fun ωi _ ↦ ωi
      invFun := fun y ↦ y ⟨i, not_not.mpr rfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by ext ⟨m, hm⟩; have hmi : m = i := not_not.mp hm; subst hmi; rfl
      measurable_toFun := Measurable.of_eval fun _ ↦ measurable_id
      measurable_invFun := measurable_pi_apply _ }
  have hmp_self : MeasurePreserving e_self (expMeasure 1)
      (Measure.pi fun _ : { m : Fin p.numPlayers // ¬P_i m } ↦ expMeasure 1) := by
    refine ⟨e_self.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have hpre : e_self ⁻¹' Set.pi Set.univ s = s ⟨i, not_not.mpr rfl⟩ := by
      ext ωi
      simp only [Set.mem_preimage, Set.mem_univ_pi, e_self, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h ↦ h ⟨i, not_not.mpr rfl⟩,
        fun h ⟨m, hm⟩ ↦ by have hmi : m = i := not_not.mp hm; subst hmi; exact h⟩
    rw [e_self.map_apply, hpre]
    have hprod1 : ∏ m : { m : Fin p.numPlayers // ¬P_i m }, (expMeasure 1) (s m) =
        (expMeasure 1) (s ⟨i, not_not.mpr rfl⟩) := by
      refine Finset.prod_eq_single
        (⟨i, not_not.mpr rfl⟩ : { m : Fin p.numPlayers // ¬P_i m })
        (fun ⟨m, hm⟩ _ hmi ↦ by
          have hm2 : m = i := not_not.mp hm; subst hm2; exact absurd rfl hmi)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    exact hprod1.symm
  have h_inner_eval : ∀ ωi : ℝ,
      (∫ x_opp : ({ m : Fin p.numPlayers // P_i m } → ℝ),
        f0 (e_i.symm (x_opp, e_self ωi))
          ∂(Measure.pi fun _ : { m : Fin p.numPlayers // P_i m } ↦ expMeasure 1)) =
      (if contactTime p.horizon 0 a0 ωi ≤ p.horizon then
        dpWeight p i 0 π (contactTime p.horizon 0 a0 ωi)
      else 0) -
        p.tradeoff * cumRate a0 0 (min p.horizon (contactTime p.horizon 0 a0 ωi)) := by
    intro ωi
    set τi := contactTime p.horizon 0 a0 ωi
    set wval := lockReward p i 0 + dpValueFun p i 1 ⟨true, τi⟩ π
    set cost := p.tradeoff * cumRate a0 0 (min p.horizon τi)
    have _ : IsProbabilityMeasure
        (Measure.pi fun _ : { m : Fin p.numPlayers // P_i m } ↦ expMeasure 1) :=
      Measure.pi.instIsProbabilityMeasure _
    by_cases hτi : τi ≤ p.horizon
    · have hfn : (fun x_opp : { m : Fin p.numPlayers // P_i m } → ℝ ↦
          f0 (e_i.symm (x_opp, e_self ωi))) =
          fun x_opp ↦ wval *
            (∏ m : { m : Fin p.numPlayers // P_i m },
              if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
                (x_opp m) then (1 : ℝ) else 0) - cost := by
        ext x_opp
        dsimp only [f0, e_self, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        have hself : e_i.symm (x_opp, fun _ ↦ ωi) i = ωi := by simp [e_i, P_i]
        have hopp : ∀ m : Fin p.numPlayers, (hm : m ≠ i) →
            e_i.symm (x_opp, fun _ ↦ ωi) m = x_opp ⟨m, hm⟩ := fun m hm ↦ by
          simp [e_i, P_i, hm]
        have hprod_ind : (if decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
              (e_i.symm (x_opp, fun _ ↦ ωi) m)) then (1 : ℝ) else 0) =
            ∏ m : { m : Fin p.numPlayers // P_i m },
              if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
                (x_opp m) then (1 : ℝ) else 0 := by
          rw [Finset.prod_boole]
          by_cases hall : ∀ m ∈ Finset.univ.erase i,
              τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                (e_i.symm (x_opp, fun _ ↦ ωi) m)
          · have hdec : decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
                τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                  (e_i.symm (x_opp, fun _ ↦ ωi) m)) = true :=
              decide_eq_true ⟨hτi, hall⟩
            have hall' : ∀ m : { m : Fin p.numPlayers // P_i m }, m ∈ Finset.univ →
                τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
                  (x_opp m) := fun ⟨m, hm⟩ _ ↦ by
              have hlt := hall m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
              rwa [hopp m hm] at hlt
            rw [ite_eq_left hdec, ite_eq_left hall']
          · have hdec : ¬(decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
                τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                  (e_i.symm (x_opp, fun _ ↦ ωi) m)) = true) :=
              fun h ↦ hall (of_decide_eq_true h).2
            push Not at hall
            rcases hall with ⟨m, hm, hnot⟩
            have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
            rw [hopp m hmi] at hnot
            have hnot' : ¬(∀ m' : { m' : Fin p.numPlayers // P_i m' }, m' ∈ Finset.univ →
                τi < contactTime p.horizon 0 (π m'.1 ⟨0, hp.numLocks_pos⟩ initialState)
                  (x_opp m')) :=
              fun h ↦ absurd (h ⟨m, hmi⟩ (Finset.mem_univ _)) (not_lt.mpr hnot)
            rw [ite_eq_right hdec, ite_eq_right hnot']
        have hrew_prod : (if decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
              (e_i.symm (x_opp, fun _ ↦ ωi) m)) then wval else 0) =
            wval * (if decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
              τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
                (e_i.symm (x_opp, fun _ ↦ ωi) m)) then (1 : ℝ) else 0) := by
          split_ifs <;> ring
        rw [hself, hrew_prod, hprod_ind]
      rw [hfn, integral_sub]
      · rw [integral_const_mul, integral_fintype_prod_eq_prod
          (fun (m : { m : Fin p.numPlayers // P_i m }) (x : ℝ) ↦
            if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) x
              then (1 : ℝ) else 0)]
        have hτi_mem : τi ∈ Set.Icc 0 p.horizon :=
          ⟨contactTime_ge_of_nonneg hp.horizon_nonneg _, hτi⟩
        have hprod_eq : (∏ m : { m : Fin p.numPlayers // P_i m },
            ∫ x : ℝ, (if τi < contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) x
              then (1 : ℝ) else 0) ∂(expMeasure 1)) =
            opponentSurvival p i 0 π τi := by
          have hterm : ∀ m : { m : Fin p.numPlayers // P_i m },
              ∫ x : ℝ, (if τi < contactTime p.horizon 0
                (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) x then (1 : ℝ) else 0)
                ∂(expMeasure 1) =
              Real.exp (-cumRate (π m.1 ⟨0, hp.numLocks_pos⟩ initialState) 0 τi) := by
            intro m
            set tauM := contactTime p.horizon 0 (π m.1 ⟨0, hp.numLocks_pos⟩ initialState)
            have hmeas_m : MeasurableSet { x : ℝ | τi < tauM x } :=
              (htau_meas m.1) measurableSet_Ioi
            have hind : (fun x : ℝ ↦ if τi < tauM x then (1 : ℝ) else 0) =
                { x : ℝ | τi < tauM x }.indicator (fun _ ↦ (1 : ℝ)) := by
              ext x; simp [Set.indicator_apply]
            rw [hind, integral_indicator hmeas_m, setIntegral_const, smul_eq_mul, mul_one]
            exact measureReal_contactTime_gt hp hp.horizon_nonneg
              ((hπ m.1).control ⟨0, hp.numLocks_pos⟩ initialState) hτi_mem
          simp_rw [hterm]
          rw [opponentSurvival_def, ite_eq_left rfl, ← Real.exp_sum]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun (m : { m : Fin p.numPlayers // P_i m }) _ ↦ m.1)
            (fun m _ ↦ Finset.mem_erase.mpr ⟨m.2, Finset.mem_univ m.1⟩)
            (fun a _ b _ hab ↦ Subtype.ext hab)
            (fun m hm ↦ ⟨⟨m, (Finset.mem_erase.mp hm).1⟩, Finset.mem_univ _, rfl⟩)
            (fun m _ ↦ by rw [dite_eq_left hp.numLocks_pos])
        rw [hprod_eq, integral_const, probReal_univ, one_smul, ite_eq_left hτi, dpWeight_def]
      · refine Integrable.const_mul (Integrable.of_bound ?_ 1 (ae_of_all _ fun x_opp ↦ ?_)) _
        · have heval_opp : ∀ m : { m : Fin p.numPlayers // P_i m },
              Measurable (fun x_opp : { m : Fin p.numPlayers // P_i m } → ℝ ↦ x_opp m) :=
            fun m ↦ measurable_pi_apply m
          refine Measurable.aestronglyMeasurable
            (Finset.measurable_prod _ fun m _ ↦ Measurable.ite
              (((htau_meas m.1).comp (heval_opp m)) measurableSet_Ioi)
              measurable_const measurable_const)
        · rw [Finset.prod_boole]
          split_ifs <;> norm_num
      · exact integrable_const cost
    · have hfn : (fun x_opp : { m : Fin p.numPlayers // P_i m } → ℝ ↦
          f0 (e_i.symm (x_opp, e_self ωi))) = fun _ ↦ -cost := by
        ext x_opp
        dsimp only [f0, e_self, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
        have hself : e_i.symm (x_opp, fun _ ↦ ωi) i = ωi := by simp [e_i, P_i]
        have hdec : ¬(decide (τi ≤ p.horizon ∧ ∀ m ∈ Finset.univ.erase i,
            τi < contactTime p.horizon 0 (π m ⟨0, hp.numLocks_pos⟩ initialState)
              (e_i.symm (x_opp, fun _ ↦ ωi) m)) = true) :=
          fun h ↦ hτi (of_decide_eq_true h).1
        rw [hself, ite_eq_right hdec, zero_sub]
      rw [hfn, integral_const, probReal_univ, one_smul, ite_eq_right hτi, zero_sub]
  have hint1 : Integrable (fun ωi ↦
      if contactTime p.horizon 0 a0 ωi ≤ p.horizon then
        dpWeight p i 0 π (contactTime p.horizon 0 a0 ωi)
      else 0) (expMeasure 1) := by
    obtain ⟨Kw, hKw⟩ := lipschitzOnWith_dpWeight hp i 0 hπ
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hKw.continuousOn
    have hMw_nn : 0 ≤ Mw := (abs_nonneg _).trans (hMw 0 ⟨le_rfl, hp.horizon_nonneg⟩)
    refine Integrable.of_bound ?_ Mw (ae_of_all _ fun ωi ↦ ?_)
    · have hcont_proj : Continuous (fun t : ℝ ↦
          dpWeight p i 0 π (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
        (continuousOn_iff_continuous_domRestrict.mp hKw.continuousOn).comp continuous_projIcc
      have hle_meas : MeasurableSet { ωi : ℝ | contactTime p.horizon 0 a0 ωi ≤ p.horizon } :=
        measurableSet_le (measurable_contactTime p.horizon 0 a0) measurable_const
      have hmin_meas : Measurable (fun ωi : ℝ ↦ min p.horizon (contactTime p.horizon 0 a0 ωi)) :=
        measurable_const.min (measurable_contactTime p.horizon 0 a0)
      have hm_ite : Measurable (fun ωi : ℝ ↦
          if contactTime p.horizon 0 a0 ωi ≤ p.horizon then
            dpWeight p i 0 π
              (Set.projIcc 0 p.horizon hp.horizon_nonneg
                (min p.horizon (contactTime p.horizon 0 a0 ωi)))
          else 0) :=
        Measurable.ite hle_meas (hcont_proj.measurable.comp hmin_meas) measurable_const
      refine hm_ite.aestronglyMeasurable.congr (ae_of_all _ fun ωi ↦ ?_)
      dsimp only
      by_cases hle : contactTime p.horizon 0 a0 ωi ≤ p.horizon
      · rw [ite_eq_left hle, ite_eq_left hle]
        have hmem : contactTime p.horizon 0 a0 ωi ∈ Set.Icc 0 p.horizon :=
          ⟨contactTime_ge_of_nonneg hp.horizon_nonneg _, hle⟩
        rw [min_eq_right hle, Set.projIcc_of_mem hp.horizon_nonneg hmem]
      · rw [ite_eq_right hle, ite_eq_right hle]
    · by_cases hle : contactTime p.horizon 0 a0 ωi ≤ p.horizon
      · rw [ite_eq_left hle]
        exact hMw _ ⟨contactTime_ge_of_nonneg hp.horizon_nonneg _, hle⟩
      · rw [ite_eq_right hle, norm_zero]
        exact hMw_nn
  have hint2 : Integrable (fun ωi ↦
      p.tradeoff * cumRate a0 0 (min p.horizon (contactTime p.horizon 0 a0 ωi)))
      (expMeasure 1) := by
    refine Integrable.const_mul (Integrable.of_bound ?_ (p.maxRate i * p.horizon)
      (ae_of_all _ fun ωi ↦ ?_)) _
    · have hcont_proj : Continuous (fun t : ℝ ↦
          cumRate a0 0 (Set.projIcc 0 p.horizon hp.horizon_nonneg t)) :=
        (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_cumRate hp ha0_adm hp.horizon_nonneg)).comp continuous_projIcc
      have heq_proj : (fun ωi : ℝ ↦
          cumRate a0 0 (Set.projIcc 0 p.horizon hp.horizon_nonneg
            (min p.horizon (contactTime p.horizon 0 a0 ωi)))) =
          fun ωi ↦ cumRate a0 0 (min p.horizon (contactTime p.horizon 0 a0 ωi)) := by
        ext ωi
        rw [Set.projIcc_of_mem hp.horizon_nonneg
          ⟨le_min hp.horizon_nonneg (contactTime_ge_of_nonneg hp.horizon_nonneg _),
            min_le_left _ _⟩]
      rw [← heq_proj]
      exact (hcont_proj.measurable.comp
        (measurable_const.min (measurable_contactTime p.horizon 0 a0))).aestronglyMeasurable
    · have hmin_mem : min p.horizon (contactTime p.horizon 0 a0 ωi) ∈ Set.Icc 0 p.horizon :=
        ⟨le_min hp.horizon_nonneg (contactTime_ge_of_nonneg hp.horizon_nonneg _), min_le_left _ _⟩
      have hnn := cumRate_nonneg hmin_mem.1 fun u hu ↦ ha0_adm.nonneg ⟨hu.1, hu.2.trans hmin_mem.2⟩
      rw [Real.norm_of_nonneg hnn]
      have hsub := cumRate_sub_le le_rfl hmin_mem.1
        (ha0_adm.intervalIntegrable le_rfl hmin_mem.1 hmin_mem.2) fun u hu ↦
        ha0_adm.le_maxRate ⟨hu.1, hu.2.trans hmin_mem.2⟩
      rw [cumRate_self, sub_zero] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left
        (by linarith [hmin_mem.2]) (hp.maxRate_pos i).le)
  have hobj_eq : ∫ ω, (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
      dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
      ∂(gameMeasure p.numPlayers p.numLocks) =
      stageControlObjective (dpWeight p i 0 π) p.tradeoff (p.maxRate i) 0 p.horizon 0 a0 := by
    rw [hsplit_int, (hmp_i.symm.integral_comp' f0).symm, integral_prod_symm _ hf0_prod,
      ← hmp_self.integral_comp']
    simp_rw [h_inner_eval]
    obtain ⟨Kw, hKw⟩ := lipschitzOnWith_dpWeight hp i 0 hπ
    have h1_eval := integral_indicator_contactTime_of_lipschitz hp hp.horizon_nonneg ha0_adm hKw
    have h2_eval := integral_min_contactTime_of_lipschitz hp hp.horizon_nonneg ha0_adm
      (lipschitzOnWith_cumRate hp ha0_adm hp.horizon_nonneg)
    have hcont_uIcc : ContinuousOn (dpWeight p i 0 π) (Set.uIcc 0 p.horizon) := by
      rw [Set.uIcc_of_le hp.horizon_nonneg]
      exact continuousOn_dpWeight hp i 0 hπ
    have hint_w : IntervalIntegrable
        (fun t ↦ dpWeight p i 0 π t * Real.exp (-cumRate a0 0 t) * a0 t) volume 0 p.horizon :=
      (intervalIntegrable_congr fun t _ ↦ by ring).mp
        ((intervalIntegrable_exp_neg_cumRate_mul hp hp.horizon_nonneg ha0_adm).continuousOn_mul
          hcont_uIcc)
    have hint_c := (intervalIntegrable_exp_neg_cumRate_mul hp hp.horizon_nonneg ha0_adm).const_mul
      p.tradeoff
    rw [integral_sub hint1 hint2, h1_eval, integral_const_mul, h2_eval,
      ← expectedCost_def, expectedCost_eq_one_sub_exp hp.horizon_nonneg ha0_adm,
      ← integral_exp_neg_cumRate_mul hp.horizon_nonneg ha0_adm,
      ← intervalIntegral.integral_const_mul,
      stageControlObjective_zero_eq hp.horizon_nonneg (hp.maxRate_pos i).le
        (continuousOn_dpWeight hp i 0 hπ) ha0_stage,
      ← intervalIntegral.integral_sub hint_w hint_c]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  exact hobj_eq

/-- **Stage-0 Bellman Inequality and Optimality Equality**:
integrating out all players' stage-0 exponential clocks reduces stage 0 plus continuation
`dpValueFun p i 1` to the single-stage control objective
`stageControlObjective (dpWeight p i 0 π)`. -/
theorem single_stage_dp_bellman_zero {p : AcquisitionGameParams}
    (hp : IsValidGameParams p) (i : Fin p.numPlayers)
    {π : Fin p.numPlayers → PlayerStrategy p.numLocks}
    (hπ : ∀ m, IsAdmissibleStrategy p m (π m))
    {σ : PlayerStrategy p.numLocks} (hσ : IsAdmissibleStrategy p i σ) :
    let π' := Function.update π i σ
    (∫ ω, (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
        dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
      ∂(gameMeasure p.numPlayers p.numLocks)) ≤
      ∫ ω, dpValueFun p i 0 (decisionStateProcess p i π' 0 ω) π
        ∂(gameMeasure p.numPlayers p.numLocks) ∧
    ((∀ s ∈ Set.Icc 0 p.horizon,
        IsOptimalStageControl (dpWeight p i 0 π) p.tradeoff (p.maxRate i) s p.horizon 0
          (σ ⟨0, hp.numLocks_pos⟩ ⟨true, s⟩)) →
      (∫ ω, (realizedStagePayoff p i ⟨0, hp.numLocks_pos⟩ π' ω +
          dpValueFun p i 1 (decisionStateProcess p i π' 1 ω) π)
        ∂(gameMeasure p.numPlayers p.numLocks)) =
        ∫ ω, dpValueFun p i 0 (decisionStateProcess p i π' 0 ω) π
          ∂(gameMeasure p.numPlayers p.numLocks)) := by
  intro π'
  have _ : IsProbabilityMeasure (gameMeasure p.numPlayers p.numLocks) :=
    instIsProbabilityMeasureGameMeasure p.numPlayers p.numLocks
  have ha0_stage : IsStageAdmissibleControl (p.maxRate i) 0 p.horizon
      (σ ⟨0, hp.numLocks_pos⟩ initialState) :=
    (isStageAdmissibleControl_iff_isAdmissibleControl i 0 _).mpr
      (hσ.control ⟨0, hp.numLocks_pos⟩ initialState)
  have hconst : (∫ ω, dpValueFun p i 0 (decisionStateProcess p i π' 0 ω) π
      ∂(gameMeasure p.numPlayers p.numLocks)) = dpValueFun p i 0 initialState π := by
    simp only [decisionStateProcess_zero, integral_const, probReal_univ, one_smul]
  rw [stage_zero_bellman_identity hp i hπ hσ, hconst, initialState_def,
    dpValueFun_eq_closedFormReducedValue i hp.numLocks_pos ⟨le_rfl, hp.horizon_nonneg⟩ π]
  refine ⟨stageControlObjective_zero_le_closedForm le_rfl hp.horizon_nonneg
      (hp.maxRate_pos i).le (continuousOn_dpWeight hp i 0 hπ)
      (antitoneOn_dpWeight hp i 0 hπ) ha0_stage, fun hopt ↦ ?_⟩
  have hopt0 := (hopt 0 ⟨le_rfl, hp.horizon_nonneg⟩).2
  rw [← dpValueFun_eq_closedFormReducedValue i hp.numLocks_pos ⟨le_rfl, hp.horizon_nonneg⟩ π,
    dpValueFun_eq_stageValueFun hp i hp.numLocks_pos ⟨le_rfl, hp.horizon_nonneg⟩ hπ]
  exact hopt0

end Papers.arxiv_2009_02053

end
