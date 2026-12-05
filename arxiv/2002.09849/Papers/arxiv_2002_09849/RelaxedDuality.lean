module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Zhang, Yong Zeng, Rui Zhang,
   "Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization",
   arXiv:2002.09849 (v1), https://arxiv.org/abs/2002.09849. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09849.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Antenna UAV Data Harvesting: Lagrange Duality and Optimal Solution to (P2)

Formalization of Section III of *Multi-Antenna UAV Data Harvesting: Joint Trajectory and
Communication Optimization* by Jingwei Zhang, Yong Zeng, and Rui Zhang (`arXiv:2002.09849v1`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Partial Lagrangian, dual feasible set, and weak duality (`Section III`, eqs. (17)–(20c))**:
  - `lagrangian1`, `IsDualFeasibleP2`, `dualFunc1`: partial Lagrangian `ℒ₁`, dual feasible
    simplex/cone `𝒳₁`, and Lagrange dual function `g₁(λ, μ)`.
  - `lagrangian1_unbounded_of_sum_ne_one`: unboundedness of `ℒ₁` over `r` when `∑ k, λ_k ≠ 1`.
  - `dualFunc1_bddAbove`, `dualFunc1_unbounded_of_mu_eq_zero`: boundedness of `g₁` for `μ_k > 0`
    and unboundedness counterexample when `μ_k = 0` with `λ_k > 0`.
  - `weak_duality_P2`: weak duality `r ≤ ℒ₁(q, p, a, r, λ, μ) ≤ g₁(λ, μ)`.
- **Water-filling KKT global optimality (`Section III-A`, eqs. (21)–(26))**:
  - `wfPower`, `wfRate`, `slotDualGain`: water-filling power allocation `p_k*[n]`, rate `r_k*[n]`,
    and single-slot dual gain `f_k(q, κ)`.
  - `wfPower_isGlobalMax`, `wfPower_unique_of_pos`, `wf_slot_identity`: global optimality, strict
    uniqueness for active sensors, and exact substitution identity.
- **Single-slot scheduling and sensor bounding-box localization (`Section III-A`, eqs. (25)–(27))**:
  - `topKIndices`, `topKSchedule`, `top_m_schedule_optimal`: sorting-based optimality of selecting
    the `m` largest slot dual gains.
  - `projectToSensorBox`, `uavDist_projectToSensorBox_le`, `slotDualGain_antitone_dist`,
    `slotDualGain_le_projectToSensorBox`: coordinate clamping onto `[x_min, x_max] × [y_min, y_max]`
    never increases 3D link distances and never decreases single-slot dual gain or achievable rate.
- **Subgradients, time-sharing duality gap, `(P2.1)` repair, and asymptotic hover-and-fly bound
  (`Section III-B` & `Section III-C`, eqs. (28)–(32c))**:
  - `dualFunc1_subgradient`, `dualFunc1_subgradient_stationary`: subgradient inequality for `g₁`.
  - `timeSharingP2_of_feasibleP2`, `discrete_P2_duality_gap_example`: embedding of discrete
    `(P2)` into continuous time-sharing and strict finite-slot duality gap witness at `N = 1`.
  - `repairedP21_implies_P21`, `repairedP21_to_timeSharingP2`,
    `literalP21_power_violation_counterexample`: average-power repair for `(P2.1)`.
  - `hover_and_fly_asymptotic_rate_bound`: rate lower bound `(1 - N_fly / N) r_hov` as `T → ∞` or
    `v_h → ∞`.

## Source correspondence

- `arXiv:2002.09849v1`, Section III (`paper.tex:403–565`).
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

/-! ### 1. Partial Lagrangian, Dual Feasible Set, and Weak Duality -/

/-- Partial Lagrangian of the speed-relaxed max-min rate problem with dual multipliers
`lam` (for minimum-rate constraints) and `mu` (for average-power constraints). -/
noncomputable def lagrangian1 {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    (lam mu : Fin K → ℝ) : ℝ :=
  (1 - ∑ k : Fin K, lam k) * r +
    ∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k +
    ∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n)

theorem lagrangian1_def {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    (lam mu : Fin K → ℝ) :
    lagrangian1 cfg q p a r lam mu =
      (1 - ∑ k : Fin K, lam k) * r +
        ∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k +
        ∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n) := by rfl

@[simp, grind =]
theorem lagrangian1_apply {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    (lam mu : Fin K → ℝ) :
    lagrangian1 cfg q p a r lam mu =
      (1 - ∑ k : Fin K, lam k) * r +
        ∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k +
        ∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n) := by rfl

/-- Dual feasible set requiring nonnegative multipliers with normalized rate weights
`∑ k, lam k = 1`. -/
def IsDualFeasibleP2 {K : ℕ} (lam mu : Fin K → ℝ) : Prop :=
  (∑ k : Fin K, lam k = 1) ∧ (∀ k : Fin K, 0 ≤ lam k) ∧ (∀ k : Fin K, 0 ≤ mu k)

theorem isDualFeasibleP2_def {K : ℕ} (lam mu : Fin K → ℝ) :
    IsDualFeasibleP2 lam mu =
      ((∑ k : Fin K, lam k = 1) ∧ (∀ k : Fin K, 0 ≤ lam k) ∧ (∀ k : Fin K, 0 ≤ mu k)) := by rfl

@[simp, grind =]
theorem isDualFeasibleP2_iff {K : ℕ} {lam mu : Fin K → ℝ} :
    IsDualFeasibleP2 lam mu ↔
      (∑ k : Fin K, lam k = 1) ∧ (∀ k : Fin K, 0 ≤ lam k) ∧ (∀ k : Fin K, 0 ≤ mu k) := by rfl

/-- When `∑ k, lam k = 1`, the auxiliary variable `r` drops out of `lagrangian1`. -/
theorem lagrangian1_eq_of_sum_eq_one {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    {lam : Fin K → ℝ} (hsum : ∑ k : Fin K, lam k = 1) (mu : Fin K → ℝ) :
    lagrangian1 cfg q p a r lam mu = lagrangian1 cfg q p a 0 lam mu := by
  rw [lagrangian1_apply, lagrangian1_apply, hsum]
  ring

/-- Slot-wise decomposition of `lagrangian1` when `∑ k, lam k = 1`. -/
theorem lagrangian1_eq_sum_slots {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    {lam : Fin K → ℝ} (hsum : ∑ k : Fin K, lam k = 1) (mu : Fin K → ℝ) :
    lagrangian1 cfg q p a r lam mu =
      (∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar)) +
        ∑ n : Fin N, ∑ k : Fin K,
          ((lam k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n -
            mu k * p k n) := by
  rw [lagrangian1_eq_of_sum_eq_one cfg q p a r hsum mu, lagrangian1_apply, hsum]
  simp only [sub_self, zero_mul, zero_add]
  have hrate :
      (∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) =
        ∑ n : Fin N, ∑ k : Fin K,
          (lam k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := by
    simp only [approxAvgRate_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hpow :
      (∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n)) =
        (∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar)) -
          ∑ n : Fin N, ∑ k : Fin K, mu k * p k n := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hrate, hpow]
  simp only [Finset.sum_sub_distrib]
  ring

/-- If `∑ k, lam k ≠ 1`, then `lagrangian1` is unbounded above as `r` varies, justifying the
dual normalization constraint `∑ k, lam k = 1`. -/
theorem lagrangian1_unbounded_of_sum_ne_one {K N : ℕ} (cfg : SystemConfig K N)
    {lam : Fin K → ℝ} (hsum : ∑ k : Fin K, lam k ≠ 1) (mu : Fin K → ℝ) (B : ℝ) :
    ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      B < lagrangian1 cfg q p a r lam mu := by
  let q0 : Fin N → PlanePos := fun _ ↦ 0
  let p0 : Fin K → Fin N → ℝ := fun _ _ ↦ 0
  let a0 : Fin K → Fin N → ℝ := fun _ _ ↦ 0
  let c : ℝ := 1 - ∑ k : Fin K, lam k
  let C0 : ℝ := ∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar)
  have hc : c ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
  refine ⟨q0, p0, a0, (B + 1 - C0) / c, ?_, ?_, ?_, ?_⟩
  · rw [isBinarySchedule_def]
    exact fun _ _ ↦ Or.inl rfl
  · intro n
    dsimp only [a0]
    simp only [Finset.sum_const_zero]
    exact Nat.cast_nonneg _
  · exact fun _ _ ↦ le_rfl
  · have hzero : lagrangian1 cfg q0 p0 a0 ((B + 1 - C0) / c) lam mu =
        c * ((B + 1 - C0) / c) + C0 := by
      simp [a0, p0, c, C0]
    rw [hzero, mul_div_cancel₀ _ hc]
    linarith

/-- Lagrange dual function `g₁(λ, μ)` defined as the supremum of the partial Lagrangian over
primal slot-feasible trajectories, binary schedules, and nonnegative powers. -/
noncomputable def dualFunc1 {K N : ℕ} (cfg : SystemConfig K N)
    (lam mu : Fin K → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
    IsBinarySchedule a ∧
    (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
    (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
    v = lagrangian1 cfg q p a 0 lam mu}

theorem dualFunc1_def {K N : ℕ} (cfg : SystemConfig K N) (lam mu : Fin K → ℝ) :
    dualFunc1 cfg lam mu =
      sSup {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
        IsBinarySchedule a ∧
        (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
        (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
        v = lagrangian1 cfg q p a 0 lam mu} := by rfl

/-- The primal slot-feasible value set in `dualFunc1` is always nonempty. -/
theorem dualFunc1_nonempty {K N : ℕ} (cfg : SystemConfig K N) (lam mu : Fin K → ℝ) :
    {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu}.Nonempty := by
  refine ⟨lagrangian1 cfg (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 lam mu,
    fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, ?_, ?_, fun _ _ ↦ le_rfl, rfl⟩
  · rw [isBinarySchedule_def]
    exact fun _ _ ↦ Or.inl rfl
  · intro n
    dsimp only
    simp only [Finset.sum_const_zero]
    exact Nat.cast_nonneg _

private theorem muxGain_nonneg_and_le {M Kn : ℕ} (hKn : (Kn : ℝ) ≤ (M : ℝ)) :
    0 ≤ muxGain M Kn ∧ muxGain M Kn ≤ (M : ℝ) := by
  rw [muxGain_def]
  split_ifs with h0 h1
  · exact ⟨le_rfl, Nat.cast_nonneg M⟩
  · exact ⟨Nat.cast_nonneg M, le_rfl⟩
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Kn]

private theorem log_one_add_mul_sub_le {C mu p : ℝ} (hC : 0 ≤ C) (hmu : 0 < mu) (hp : 0 ≤ p) :
    Real.log (1 + C * p) - mu * p ≤
      if C = 0 then 0 else max 0 (mu / C - 1 - Real.log (mu / C)) := by
  split_ifs with hC0
  · simp only [hC0, zero_mul, add_zero, Real.log_one, zero_sub, neg_nonpos]
    exact mul_nonneg hmu.le hp
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h1Cp : 0 < 1 + C * p := by positivity
    have hy : 0 < (mu / C) * (1 + C * p) := by positivity
    have hlog : Real.log ((mu / C) * (1 + C * p)) ≤ (mu / C) * (1 + C * p) - 1 :=
      Real.log_le_sub_one_of_pos hy
    rw [Real.log_mul (by positivity) h1Cp.ne'] at hlog
    have hmul : (mu / C) * (1 + C * p) = mu / C + mu * p := by field_simp
    linarith [le_max_right (0 : ℝ) (mu / C - 1 - Real.log (mu / C))]

/-- When `mu k > 0` for all `k` and altitudes are nonzero, the dual objective set in
`dualFunc1` is bounded above. -/
theorem dualFunc1_bddAbove {K N : ℕ} (cfg : SystemConfig K N)
    {lam mu : Fin K → ℝ} (hγ : 0 ≤ cfg.γ₀) (hα : 0 ≤ cfg.α)
    (hz : ∀ n : Fin N, cfg.z n ≠ 0)
    (hlam : ∀ k : Fin K, 0 ≤ lam k) (hmu : ∀ k : Fin K, 0 < mu k) :
    BddAbove {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu} := by
  let denomLB : Fin N → ℝ := fun n ↦ (cfg.z n ^ 2) ^ (cfg.α / 2)
  have hdenom_pos : ∀ n : Fin N, 0 < denomLB n := fun n ↦
    Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hz n)) _
  let C : Fin N → ℝ := fun n ↦ (cfg.M : ℝ) * cfg.γ₀ / denomLB n
  have hC_nonneg : ∀ n : Fin N, 0 ≤ C n := fun n ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (hdenom_pos n).le
  let slotBound : Fin N → Fin K → ℝ := fun n k ↦
    if lam k = 0 then 0
    else
      let c := lam k / ((N : ℝ) * Real.log 2)
      c * (if C n = 0 then 0
        else max 0 ((mu k / c) / C n - 1 - Real.log ((mu k / c) / C n)))
  refine ⟨(∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar)) +
    ∑ n : Fin N, ∑ k : Fin K, slotBound n k, ?_⟩
  rintro v ⟨q, p, a, ha, haM, hp, rfl⟩
  rw [lagrangian1_apply]
  simp only [mul_zero, zero_add]
  have hrate :
      (∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) =
        ∑ n : Fin N, ∑ k : Fin K,
          (lam k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := by
    simp only [approxAvgRate_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hpow :
      (∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n)) =
        (∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar)) -
          ∑ n : Fin N, ∑ k : Fin K, mu k * p k n := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hrate, hpow]
  have hterm :
      (∑ n : Fin N, ∑ k : Fin K,
        (lam k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n) -
        (∑ n : Fin N, ∑ k : Fin K, mu k * p k n) ≤
        ∑ n : Fin N, ∑ k : Fin K, slotBound n k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [isBinarySchedule_def] at ha
    have hKn_le : (numActiveUsers (fun j ↦ a j n) : ℝ) ≤ (cfg.M : ℝ) := by
      rw [← sum_eq_numActiveUsers_of_binary (fun j ↦ ha j n)]
      exact haM n
    have hmux := muxGain_nonneg_and_le hKn_le
    have ha01 := ha k n
    have ha_le1 : a k n ≤ 1 := by rcases ha01 with h0 | h1 <;> linarith
    have hbase_le : cfg.z n ^ 2 ≤ cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2 := by
      linarith [sq_nonneg ‖q n - cfg.d k‖]
    have hdenom_le : denomLB n ≤ (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) :=
      Real.rpow_le_rpow (sq_nonneg _) hbase_le (by positivity)
    have hnum_le : muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ ≤
        (cfg.M : ℝ) * cfg.γ₀ * p k n := by
      have h1 : muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n ≤
          (cfg.M : ℝ) * p k n := mul_le_mul_of_nonneg_right hmux.2 (hp k n)
      calc
        muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀
          ≤ (cfg.M : ℝ) * p k n * cfg.γ₀ := mul_le_mul_of_nonneg_right h1 hγ
        _ = (cfg.M : ℝ) * cfg.γ₀ * p k n := by ring
    have hnum_nonneg : 0 ≤ (cfg.M : ℝ) * cfg.γ₀ * p k n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (hp k n)
    have hsnr_le :
        muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
          (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) ≤ C n * p k n := by
      calc
        muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
            (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2)
          ≤ (cfg.M : ℝ) * cfg.γ₀ * p k n /
              (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) :=
            div_le_div_of_nonneg_right hnum_le (le_trans (hdenom_pos n).le hdenom_le)
        _ ≤ (cfg.M : ℝ) * cfg.γ₀ * p k n / denomLB n :=
            div_le_div_of_nonneg_left hnum_nonneg (hdenom_pos n) hdenom_le
        _ = C n * p k n := by dsimp [C]; ring
    have hsnr_nonneg : 0 ≤ muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
        (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) :=
      div_nonneg (mul_nonneg (mul_nonneg hmux.1 (hp k n)) hγ)
        (le_trans (hdenom_pos n).le hdenom_le)
    have hlog2_le : approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n ≤
        Real.log (1 + C n * p k n) / Real.log 2 := by
      rw [approxSlotRate_apply, Real.logb]
      have hlog_mono :
          Real.log (1 + muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
            (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2)) ≤
            Real.log (1 + C n * p k n) :=
        Real.log_le_log (by linarith) (by linarith)
      calc
        a k n * (Real.log (1 + muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
            (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2)) / Real.log 2)
          ≤ 1 * (Real.log (1 + C n * p k n) / Real.log 2) :=
            mul_le_mul ha_le1 (div_le_div_of_nonneg_right hlog_mono (Real.log_pos one_lt_two).le)
              (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le) zero_le_one
        _ = Real.log (1 + C n * p k n) / Real.log 2 := one_mul _
    dsimp [slotBound]
    by_cases hlam0 : lam k = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlam0 h), hlam0]
      simp only [zero_div, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg (hmu k).le (hp k n)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlam0)]
      have hlam_pos : 0 < lam k := lt_of_le_of_ne (hlam k) (Ne.symm hlam0)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos n)
      let c := lam k / ((N : ℝ) * Real.log 2)
      have hc_pos : 0 < c := div_pos hlam_pos (mul_pos hN_pos (Real.log_pos one_lt_two))
      have hsub := log_one_add_mul_sub_le (hC_nonneg n) (div_pos (hmu k) hc_pos) (hp k n)
      have hmul_sub :
          (lam k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n -
            mu k * p k n ≤
            c * (Real.log (1 + C n * p k n) - (mu k / c) * p k n) := by
        have h1 : (lam k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n ≤
            c * Real.log (1 + C n * p k n) := by
          have : (lam k / (N : ℝ)) * (Real.log (1 + C n * p k n) / Real.log 2) =
              c * Real.log (1 + C n * p k n) := by dsimp [c]; ring
          linarith [mul_le_mul_of_nonneg_left hlog2_le (div_nonneg hlam_pos.le hN_pos.le)]
        have h2 : c * ((mu k / c) * p k n) = mu k * p k n := by field_simp [hc_pos.ne']
        linarith
      exact le_trans hmul_sub (mul_le_mul_of_nonneg_left hsub hc_pos.le)
  linarith

/-- Counterexample showing that when `mu k = 0` and `lam k > 0` (which is allowed by
`IsDualFeasibleP2`), the dual objective set in `dualFunc1` is not bounded above whenever `M ≥ 1`,
`γ₀ > 0`, and `z n ≠ 0`. -/
theorem dualFunc1_unbounded_of_mu_eq_zero {K N : ℕ} (cfg : SystemConfig K N)
    (hM : 1 ≤ cfg.M) (hγ : 0 < cfg.γ₀) (hz : ∀ n : Fin N, cfg.z n ≠ 0)
    {lam mu : Fin K → ℝ} {k₀ : Fin K} {n₀ : Fin N}
    (hlam_k₀ : 0 < lam k₀) (hmu_k₀ : mu k₀ = 0) :
    ¬ BddAbove {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu} := by
  rintro ⟨B, hB⟩
  let q0 : Fin N → PlanePos := fun _ ↦ cfg.d k₀
  let a0 : Fin K → Fin N → ℝ := fun k n ↦ if k = k₀ ∧ n = n₀ then 1 else 0
  have ha0_bin : IsBinarySchedule a0 := by
    rw [isBinarySchedule_def]
    intro k n
    dsimp [a0]
    split_ifs <;> simp
  have ha0_M : ∀ n : Fin N, ∑ k : Fin K, a0 k n ≤ (cfg.M : ℝ) := by
    intro n
    by_cases hn : n = n₀
    · have hsum : ∑ k : Fin K, a0 k n = 1 := by simp [a0, hn]
      rw [hsum]
      exact_mod_cast hM
    · have hsum : ∑ k : Fin K, a0 k n = 0 := by simp [a0, hn]
      rw [hsum]
      exact Nat.cast_nonneg _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos n₀)
  let c : ℝ := lam k₀ / (N : ℝ)
  have hc_pos : 0 < c := div_pos hlam_k₀ hN_pos
  let denom : ℝ := (cfg.z n₀ ^ 2) ^ (cfg.α / 2)
  have hdenom_pos : 0 < denom := Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hz n₀)) _
  let C0 : ℝ := ∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar)
  let target : ℝ := max 1 ((B + 1 - C0) / c)
  let Pval : ℝ := (2 ^ target) * denom / ((cfg.M : ℝ) * cfg.γ₀)
  have hM_pos : (0 : ℝ) < (cfg.M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_pos : 0 < Pval := by
    dsimp [Pval]
    have : 0 < (2 : ℝ) ^ target := Real.rpow_pos_of_pos two_pos _
    positivity
  let p0 : Fin K → Fin N → ℝ := fun k n ↦ if k = k₀ ∧ n = n₀ then Pval else 0
  have hp0_nonneg : ∀ k n, 0 ≤ p0 k n := by
    intro k n
    dsimp [p0]
    split_ifs
    · exact hP_pos.le
    · exact le_rfl
  have hmem : lagrangian1 cfg q0 p0 a0 0 lam mu ∈
      {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
        IsBinarySchedule a ∧
        (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
        (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
        v = lagrangian1 cfg q p a 0 lam mu} :=
    ⟨q0, p0, a0, ha0_bin, ha0_M, hp0_nonneg, rfl⟩
  have hleB : lagrangian1 cfg q0 p0 a0 0 lam mu ≤ B := hB hmem
  have hact : activeUsers (fun j ↦ a0 j n₀) = {k₀} := by
    ext j
    simp [a0]
  have hmux : muxGain cfg.M (numActiveUsers fun j ↦ a0 j n₀) = (cfg.M : ℝ) := by
    rw [numActiveUsers_apply, hact, Finset.card_singleton, muxGain_one]
  have hrate_sum :
      (∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q0 a0 p0 k) =
        c * Real.logb 2 (1 + (cfg.M : ℝ) * Pval * cfg.γ₀ / denom) := by
    rw [Finset.sum_eq_single k₀]
    · rw [approxAvgRate_apply, Finset.sum_eq_single n₀]
      · rw [approxSlotRate_apply]
        have h1 : a0 k₀ n₀ = 1 := by simp [a0]
        have h2 : p0 k₀ n₀ = Pval := by simp [p0]
        have h4 : (cfg.z n₀ ^ 2 + ‖q0 n₀ - cfg.d k₀‖ ^ 2) ^ (cfg.α / 2) = denom := by
          simp [q0, denom]
        rw [h1, h2, h4, hmux]
        dsimp only [c]
        ring
      · intro n _ hn
        simp [a0, hn]
      · intro hn_mem
        exact absurd (Finset.mem_univ n₀) hn_mem
    · intro k _ hk
      have h0 : ∀ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q0 a0 p0 k n = 0 := by
        intro n
        simp [a0, hk]
      have hsum0 :
          ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q0 a0 p0 k n = 0 :=
        Finset.sum_eq_zero fun n _ ↦ h0 n
      rw [approxAvgRate_apply, hsum0, mul_zero, mul_zero]
    · intro hk_mem
      exact absurd (Finset.mem_univ k₀) hk_mem
  have hpow_sum :
      (∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p0 k n)) = C0 := by
    dsimp [C0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = k₀
    · simp [hk, hmu_k₀]
    · have : ∑ n : Fin N, p0 k n = 0 := by simp [p0, hk]
      rw [this, sub_zero]
  have hval : lagrangian1 cfg q0 p0 a0 0 lam mu =
      c * Real.logb 2 (1 + (cfg.M : ℝ) * Pval * cfg.γ₀ / denom) + C0 := by
    rw [lagrangian1_apply, hrate_sum, hpow_sum]
    ring
  have hsnr_eq : (cfg.M : ℝ) * Pval * cfg.γ₀ / denom = (2 : ℝ) ^ target := by
    dsimp [Pval]
    field_simp [hM_pos.ne', hγ.ne', hdenom_pos.ne']
  have hlog_ge : target ≤ Real.logb 2 (1 + (cfg.M : ℝ) * Pval * cfg.γ₀ / denom) := by
    rw [hsnr_eq]
    have h2 : (2 : ℝ) ^ target ≤ 1 + (2 : ℝ) ^ target := by linarith
    have hpos : 0 < (2 : ℝ) ^ target := Real.rpow_pos_of_pos two_pos _
    calc
      target = Real.logb 2 ((2 : ℝ) ^ target) :=
        (Real.logb_rpow two_pos (by norm_num)).symm
      _ ≤ Real.logb 2 (1 + (2 : ℝ) ^ target) :=
        Real.logb_le_logb_of_le one_lt_two hpos h2
  have htarget_ge : (B + 1 - C0) / c ≤ target := le_max_right _ _
  have hgt : B < lagrangian1 cfg q0 p0 a0 0 lam mu := by
    rw [hval]
    have hmul : B + 1 - C0 ≤ c * target := by
      have := mul_le_mul_of_nonneg_left htarget_ge hc_pos.le
      rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
    have hmul2 : c * target ≤ c * Real.logb 2 (1 + (cfg.M : ℝ) * Pval * cfg.γ₀ / denom) :=
      mul_le_mul_of_nonneg_left hlog_ge hc_pos.le
    linarith
  linarith

/-- First half of weak duality: for any primal feasible point of `(P2)` and dual feasible
multipliers, `r ≤ lagrangian1 cfg q p a r lam mu`. -/
theorem le_lagrangian1_of_feasibleP2 {K N : ℕ} (cfg : SystemConfig K N)
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ}
    {lam mu : Fin K → ℝ}
    (hp : IsFeasibleP2 cfg q a p r) (hd : IsDualFeasibleP2 lam mu) :
    r ≤ lagrangian1 cfg q p a r lam mu := by
  rw [isFeasibleP2_def] at hp
  rcases hp with ⟨hrate, _, _, hpow, _⟩
  rcases hd with ⟨hsum, hlam, hmu⟩
  rw [lagrangian1_apply, hsum]
  simp only [sub_self, zero_mul, zero_add]
  have h1 : r ≤ ∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k := by
    calc
      r = (∑ k : Fin K, lam k) * r := by rw [hsum, one_mul]
      _ = ∑ k : Fin K, lam k * r := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin K, lam k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrate k) (hlam k)
  have h2 : 0 ≤ ∑ k : Fin K, mu k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n) := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmu k) ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hmul := mul_le_mul_of_nonneg_left (hpow k) hNpos.le
      have hcancel : (N : ℝ) * ((1 / (N : ℝ)) * ∑ n : Fin N, p k n) = ∑ n : Fin N, p k n := by
        field_simp [hNpos.ne']
      linarith
  linarith

/-- Second half of weak duality: `lagrangian1 cfg q p a r lam mu ≤ dualFunc1 cfg lam mu`. -/
theorem lagrangian1_le_dualFunc1 {K N : ℕ} (cfg : SystemConfig K N)
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ}
    {lam mu : Fin K → ℝ}
    (hp : IsFeasibleP2 cfg q a p r) (hd : IsDualFeasibleP2 lam mu)
    (hbdd : BddAbove {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu}) :
    lagrangian1 cfg q p a r lam mu ≤ dualFunc1 cfg lam mu := by
  rw [isFeasibleP2_def] at hp
  rcases hp with ⟨_, haM, habin, _, hpnonneg⟩
  rcases hd with ⟨hsum, _, _⟩
  rw [lagrangian1_eq_of_sum_eq_one cfg q p a r hsum mu]
  exact le_csSup hbdd ⟨q, p, a, habin, haM, hpnonneg, rfl⟩

/-- Weak duality for problem `(P2)`: every primal feasible value `r` is bounded above by the
partial Lagrangian, which in turn is bounded above by the dual function `g₁(λ, μ)`. -/
theorem weak_duality_P2 {K N : ℕ} (cfg : SystemConfig K N)
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ}
    {lam mu : Fin K → ℝ}
    (hp : IsFeasibleP2 cfg q a p r) (hd : IsDualFeasibleP2 lam mu)
    (hbdd : BddAbove {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu}) :
    r ≤ lagrangian1 cfg q p a r lam mu ∧
      lagrangian1 cfg q p a r lam mu ≤ dualFunc1 cfg lam mu :=
  ⟨le_lagrangian1_of_feasibleP2 cfg hp hd, lagrangian1_le_dualFunc1 cfg hp hd hbdd⟩

/-! ### 2. Water-Filling KKT Global Optimality -/

/-- Closed-form water-filling transmit power allocation for a single sensor in a single slot. -/
noncomputable def wfPower (N : ℕ) (γ₀ α d a κ lam mu : ℝ) : ℝ :=
  a * max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀))

theorem wfPower_def (N : ℕ) (γ₀ α d a κ lam mu : ℝ) :
    wfPower N γ₀ α d a κ lam mu =
      a * max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) := by rfl

@[simp, grind =]
theorem wfPower_apply (N : ℕ) (γ₀ α d a κ lam mu : ℝ) :
    wfPower N γ₀ α d a κ lam mu =
      a * max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) := by rfl

@[grind =]
theorem wfPower_zero (N : ℕ) (γ₀ α d κ lam mu : ℝ) :
    wfPower N γ₀ α d 0 κ lam mu = 0 := by simp

@[grind =]
theorem wfPower_one (N : ℕ) (γ₀ α d κ lam mu : ℝ) :
    wfPower N γ₀ α d 1 κ lam mu =
      max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) := by simp

/-- Water-filling power is nonnegative whenever `0 ≤ a`. -/
theorem wfPower_nonneg (N : ℕ) (γ₀ α d : ℝ) {a : ℝ} (ha : 0 ≤ a) (κ lam mu : ℝ) :
    0 ≤ wfPower N γ₀ α d a κ lam mu :=
  mul_nonneg ha (le_max_left _ _)

/-- Closed-form water-filling achievable rate for a single sensor in a single slot. -/
noncomputable def wfRate (N : ℕ) (γ₀ α d a κ lam mu : ℝ) : ℝ :=
  a * max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α)))

theorem wfRate_def (N : ℕ) (γ₀ α d a κ lam mu : ℝ) :
    wfRate N γ₀ α d a κ lam mu =
      a * max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α))) := by rfl

@[simp, grind =]
theorem wfRate_apply (N : ℕ) (γ₀ α d a κ lam mu : ℝ) :
    wfRate N γ₀ α d a κ lam mu =
      a * max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α))) := by rfl

@[grind =]
theorem wfRate_zero (N : ℕ) (γ₀ α d κ lam mu : ℝ) :
    wfRate N γ₀ α d 0 κ lam mu = 0 := by simp

@[grind =]
theorem wfRate_one (N : ℕ) (γ₀ α d κ lam mu : ℝ) :
    wfRate N γ₀ α d 1 κ lam mu =
      max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α))) := by simp

/-- Single-slot dual gain coefficient `f_k(q, κ)` obtained after substituting the optimal
water-filling power and rate into the per-slot Lagrangian. -/
noncomputable def slotDualGain (N : ℕ) (γ₀ α d κ lam mu : ℝ) : ℝ :=
  lam * max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α))) -
    (N : ℝ) * mu * max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀))

theorem slotDualGain_def (N : ℕ) (γ₀ α d κ lam mu : ℝ) :
    slotDualGain N γ₀ α d κ lam mu =
      lam * max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α))) -
        (N : ℝ) * mu * max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) := by rfl

@[simp, grind =]
theorem slotDualGain_apply (N : ℕ) (γ₀ α d κ lam mu : ℝ) :
    slotDualGain N γ₀ α d κ lam mu =
      lam * max 0 (Real.logb 2 (lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α))) -
        (N : ℝ) * mu * max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) := by rfl

private theorem wf_concave_aux {L B p : ℝ} (hL : 0 < L) (hB : 0 < B) (hp : 0 ≤ p) :
    L * Real.log (1 + p / B) - p ≤
      L * Real.log (1 + max 0 (L - B) / B) - max 0 (L - B) ∧
    (p ≠ max 0 (L - B) →
      L * Real.log (1 + p / B) - p <
        L * Real.log (1 + max 0 (L - B) / B) - max 0 (L - B)) := by
  by_cases hLB : L ≤ B
  · have hmax : max 0 (L - B) = 0 := max_eq_left (sub_nonpos.mpr hLB)
    rw [hmax]
    simp only [zero_div, add_zero, Real.log_one, mul_zero, sub_zero]
    have hx : 0 < 1 + p / B := by positivity
    have hlog : Real.log (1 + p / B) ≤ p / B := by linarith [Real.log_le_sub_one_of_pos hx]
    have hle : L * Real.log (1 + p / B) - p ≤ 0 := by
      have h1 : L * Real.log (1 + p / B) ≤ L * (p / B) := mul_le_mul_of_nonneg_left hlog hL.le
      have h2 : L * (p / B) ≤ B * (p / B) :=
        mul_le_mul_of_nonneg_right hLB (div_nonneg hp hB.le)
      have h3 : B * (p / B) = p := mul_div_cancel₀ p hB.ne'
      linarith
    refine ⟨hle, fun hp0 ↦ ?_⟩
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hx_ne : 1 + p / B ≠ 1 := by
      have : 0 < p / B := div_pos hp_pos hB
      linarith
    have hlog_lt : Real.log (1 + p / B) < p / B := by
      linarith [Real.log_lt_sub_one_of_pos hx hx_ne]
    have h1 : L * Real.log (1 + p / B) < L * (p / B) := mul_lt_mul_of_pos_left hlog_lt hL
    have h2 : L * (p / B) ≤ B * (p / B) :=
      mul_le_mul_of_nonneg_right hLB (div_nonneg hp hB.le)
    have h3 : B * (p / B) = p := mul_div_cancel₀ p hB.ne'
    linarith
  · push Not at hLB
    have hmax : max 0 (L - B) = L - B := max_eq_right (sub_nonneg.mpr hLB.le)
    rw [hmax]
    have hstar : 1 + (L - B) / B = L / B := by field_simp [hB.ne']; ring
    rw [hstar]
    have hy : 0 < (1 + p / B) / (L / B) := by positivity
    have hy_eq : (1 + p / B) / (L / B) = (B + p) / L := by field_simp [hB.ne', hL.ne']
    have hlog : Real.log (1 + p / B) - Real.log (L / B) ≤ (B + p) / L - 1 := by
      have h := Real.log_le_sub_one_of_pos hy
      rw [Real.log_div (by positivity) (by positivity), hy_eq] at h
      exact h
    have hle : L * Real.log (1 + p / B) - p ≤ L * Real.log (L / B) - (L - B) := by
      have hmul := mul_le_mul_of_nonneg_left hlog hL.le
      have hcancel : L * ((B + p) / L - 1) = p - (L - B) := by field_simp [hL.ne']; ring
      linarith
    refine ⟨hle, fun hp_ne ↦ ?_⟩
    have hy_ne : (1 + p / B) / (L / B) ≠ 1 := by
      rw [hy_eq, ne_eq, div_eq_one_iff_eq hL.ne']
      intro heq
      apply hp_ne
      linarith
    have hlog_lt : Real.log (1 + p / B) - Real.log (L / B) < (B + p) / L - 1 := by
      have h := Real.log_lt_sub_one_of_pos hy hy_ne
      rw [Real.log_div (by positivity) (by positivity), hy_eq] at h
      exact h
    have hmul := mul_lt_mul_of_pos_left hlog_lt hL
    have hcancel : L * ((B + p) / L - 1) = p - (L - B) := by field_simp [hL.ne']; ring
    linarith

private theorem wf_slot_rewrites {N : ℕ} (hN : 0 < N)
    {γ₀ α d κ lam mu : ℝ}
    (hγ : 0 < γ₀) (hd : 0 < d) (hκ : 0 < κ) (hlam : 0 < lam) (hmu : 0 < mu) :
    let L := lam / ((N : ℝ) * mu * Real.log 2)
    let B := d ^ α / (κ * γ₀)
    0 < L ∧ 0 < B ∧ wfPower N γ₀ α d 1 κ lam mu = max 0 (L - B) ∧
      (∀ q : ℝ, (lam * 1 / (N : ℝ)) * Real.logb 2 (1 + κ * q * γ₀ / d ^ α) - mu * q =
        mu * (L * Real.log (1 + q / B) - q)) := by
  intro L B
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd α
  have hL : 0 < L := by dsimp [L]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨hL, hB, ?_, ?_⟩
  · simp [L, B]
  · intro q
    have hratio : κ * q * γ₀ / d ^ α = q / B := by
      dsimp [B]; field_simp [hdα.ne', hκ.ne', hγ.ne']
    rw [hratio, Real.logb]
    dsimp [L]
    field_simp [hNpos.ne', hmu.ne', hlog2.ne']

/-- Global optimality of water-filling power `wfPower` for the single-sensor single-slot
Lagrangian over all `p ≥ 0`. -/
theorem wfPower_isGlobalMax {N : ℕ} (hN : 0 < N)
    {γ₀ α d a κ lam mu p : ℝ}
    (hγ : 0 < γ₀) (hd : 0 < d) (ha : a = 0 ∨ a = 1)
    (hκ : 0 < κ) (hlam : 0 < lam) (hmu : 0 < mu) (hp : 0 ≤ p) :
    (lam * a / (N : ℝ)) * Real.logb 2 (1 + κ * p * γ₀ / d ^ α) - mu * p ≤
      (lam * a / (N : ℝ)) *
          Real.logb 2 (1 + κ * wfPower N γ₀ α d a κ lam mu * γ₀ / d ^ α) -
        mu * wfPower N γ₀ α d a κ lam mu := by
  rcases ha with rfl | rfl
  · simp only [mul_zero, zero_div, zero_mul, zero_sub, wfPower_zero]
    linarith [mul_nonneg hmu.le hp]
  · rcases wf_slot_rewrites (α := α) hN hγ hd hκ hlam hmu with ⟨hL, hB, hwf, hrew⟩
    rw [hwf, hrew p, hrew _]
    exact mul_le_mul_of_nonneg_left (wf_concave_aux hL hB hp).1 hmu.le

/-- Strict uniqueness of the water-filling maximizer when the sensor is active (`a = 1`). -/
theorem wfPower_unique_of_pos {N : ℕ} (hN : 0 < N)
    {γ₀ α d κ lam mu p : ℝ}
    (hγ : 0 < γ₀) (hd : 0 < d) (hκ : 0 < κ) (hlam : 0 < lam) (hmu : 0 < mu)
    (hp : 0 ≤ p) (hne : p ≠ wfPower N γ₀ α d 1 κ lam mu) :
    (lam * 1 / (N : ℝ)) * Real.logb 2 (1 + κ * p * γ₀ / d ^ α) - mu * p <
      (lam * 1 / (N : ℝ)) *
          Real.logb 2 (1 + κ * wfPower N γ₀ α d 1 κ lam mu * γ₀ / d ^ α) -
        mu * wfPower N γ₀ α d 1 κ lam mu := by
  rcases wf_slot_rewrites (α := α) hN hγ hd hκ hlam hmu with ⟨hL, hB, hwf, hrew⟩
  rw [hwf, hrew p, hrew _]
  exact mul_lt_mul_of_pos_left ((wf_concave_aux hL hB hp).2 (hwf ▸ hne)) hmu

/-- Exact substitution identity: plugging `wfPower` into the single-slot Lagrangian yields
`(a / N) * slotDualGain`. -/
theorem wf_slot_identity {N : ℕ} (hN : 0 < N)
    {γ₀ α d a κ lam mu : ℝ}
    (hγ : 0 < γ₀) (hd : 0 < d) (ha : a = 0 ∨ a = 1)
    (hκ : 0 < κ) (hlam : 0 < lam) (hmu : 0 < mu) :
    (lam * a / (N : ℝ)) *
        Real.logb 2 (1 + κ * wfPower N γ₀ α d a κ lam mu * γ₀ / d ^ α) -
      mu * wfPower N γ₀ α d a κ lam mu =
    (a / (N : ℝ)) * slotDualGain N γ₀ α d κ lam mu := by
  rcases ha with rfl | rfl
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd α
    let L : ℝ := lam / ((N : ℝ) * mu * Real.log 2)
    let B : ℝ := d ^ α / (κ * γ₀)
    have hL : 0 < L := by dsimp [L]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hLB_eq : lam * κ * γ₀ / ((N : ℝ) * mu * Real.log 2 * d ^ α) = L / B := by
      dsimp [L, B]; field_simp [hNpos.ne', hmu.ne', hlog2.ne', hdα.ne', hκ.ne', hγ.ne']
    by_cases hLB : L ≤ B
    · have hmax1 : max 0 (L - B) = 0 := max_eq_left (sub_nonpos.mpr hLB)
      have hlog_le : Real.logb 2 (L / B) ≤ 0 :=
        Real.logb_nonpos one_lt_two (div_pos hL hB).le ((div_le_one hB).mpr hLB)
      have hmax2 : max 0 (Real.logb 2 (L / B)) = 0 := max_eq_left hlog_le
      have hwf0 : wfPower N γ₀ α d 1 κ lam mu = 0 := by simp [L, B, hmax1]
      have hgain0 : slotDualGain N γ₀ α d κ lam mu = 0 := by
        rw [slotDualGain_apply, hLB_eq, hmax2]
        have : max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) = 0 := hmax1
        rw [this]; ring
      rw [hwf0, hgain0]; simp
    · push Not at hLB
      have hmax1 : max 0 (L - B) = L - B := max_eq_right (sub_nonneg.mpr hLB.le)
      have hgt1 : 1 < L / B := (one_lt_div hB).mpr hLB
      have hlog_pos : 0 < Real.logb 2 (L / B) := Real.logb_pos one_lt_two hgt1
      have hmax2 : max 0 (Real.logb 2 (L / B)) = Real.logb 2 (L / B) := max_eq_right hlog_pos.le
      have hwf1 : wfPower N γ₀ α d 1 κ lam mu = L - B := by simp [L, B, hmax1]
      have hsnr : 1 + κ * (L - B) * γ₀ / d ^ α = L / B := by
        dsimp [B]; field_simp [hdα.ne', hκ.ne', hγ.ne']; ring
      rw [hwf1, hsnr, slotDualGain_apply, hLB_eq, hmax2]
      have hmax1' : max 0 (lam / ((N : ℝ) * mu * Real.log 2) - d ^ α / (κ * γ₀)) = L - B :=
        hmax1
      rw [hmax1']
      field_simp [hNpos.ne']

/-! ### 3. Single-Slot Scheduling Optimality and Sensor Bounding-Box Localization -/

/-- Total preorder sorting sensor indices by descending objective weight with index tie-breaking. -/
def gainOrder {K : ℕ} (f : Fin K → ℝ) (i j : Fin K) : Prop :=
  f j < f i ∨ (f i = f j ∧ i ≤ j)

noncomputable instance instDecidableRelGainOrder {K : ℕ} (f : Fin K → ℝ) :
    DecidableRel (gainOrder f) := fun i j ↦
  Classical.propDecidable (gainOrder f i j)

instance instStdTotalGainOrder {K : ℕ} (f : Fin K → ℝ) :
    Std.Total (gainOrder f) where
  total i j := by
    rcases lt_trichotomy (f j) (f i) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq.symm, hij⟩)
      · exact Or.inr (Or.inr ⟨heq, hji⟩)
    · exact Or.inr (Or.inl hgt)

instance instStdAntisymmGainOrder {K : ℕ} (f : Fin K → ℝ) :
    Std.Antisymm (gainOrder f) where
  antisymm i j hij hji := by
    rcases hij with h1 | ⟨heq, hle1⟩
    · rcases hji with h2 | ⟨heq2, _⟩
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · linarith
    · rcases hji with h2 | ⟨_, hle2⟩
      · linarith
      · exact le_antisymm hle1 hle2

instance instIsTransGainOrder {K : ℕ} (f : Fin K → ℝ) :
    IsTrans (Fin K) (gainOrder f) where
  trans i j k hij hjk := by
    rcases hij with h1 | ⟨heq1, hle1⟩
    · rcases hjk with h2 | ⟨heq2, _⟩
      · exact Or.inl (lt_trans h2 h1)
      · exact Or.inl (heq2 ▸ h1)
    · rcases hjk with h2 | ⟨heq2, hle2⟩
      · exact Or.inl (heq1 ▸ h2)
      · exact Or.inr ⟨heq1.trans heq2, le_trans hle1 hle2⟩

/-- Indices of the `m` largest entries of `f : Fin K → ℝ` with deterministic tie-breaking. -/
noncomputable def topKIndices {K : ℕ} (f : Fin K → ℝ) (m : ℕ) : Finset (Fin K) :=
  ((Finset.univ.sort (gainOrder f)).take m).toFinset

theorem topKIndices_def {K : ℕ} (f : Fin K → ℝ) (m : ℕ) :
    topKIndices f m = ((Finset.univ.sort (gainOrder f)).take m).toFinset := by rfl

/-- When `m ≤ K`, `topKIndices f m` has cardinality `m`. -/
theorem card_topKIndices {K : ℕ} (f : Fin K → ℝ) {m : ℕ} (hm : m ≤ K) :
    (topKIndices f m).card = m := by
  rw [topKIndices_def]
  have hnodup : ((Finset.univ.sort (gainOrder f)).take m).Nodup :=
    (Finset.univ.sort_nodup (gainOrder f)).take
  rw [List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort,
    Finset.card_univ, Fintype.card_fin]
  exact Nat.min_eq_left hm

private theorem topKIndices_ge_of_not_mem {K : ℕ} (f : Fin K → ℝ) (m : ℕ)
    {i j : Fin K} (hi : i ∈ topKIndices f m) (hj : j ∉ topKIndices f m) :
    f j ≤ f i := by
  rw [topKIndices_def] at hi hj
  let s := Finset.univ.sort (gainOrder f)
  have hiL : i ∈ s.take m := List.mem_toFinset.mp hi
  have hj_not_take : j ∉ s.take m := fun h ↦ hj (List.mem_toFinset.mpr h)
  have hjL : j ∈ s := (Finset.mem_sort (gainOrder f)).mpr (Finset.mem_univ j)
  have hj_drop : j ∈ s.drop m := by
    have hsplit : s = s.take m ++ s.drop m := (List.take_append_drop m _).symm
    rw [hsplit, List.mem_append] at hjL
    exact hjL.resolve_left hj_not_take
  have hpair : List.Pairwise (gainOrder f) (s.take m ++ s.drop m) := by
    rw [List.take_append_drop]
    exact Finset.univ.pairwise_sort (gainOrder f)
  have hrel : gainOrder f i j := (List.pairwise_append.mp hpair).2.2 i hiL j hj_drop
  rcases hrel with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.ge

/-- Binary indicator schedule selecting the `m` largest entries of `f : Fin K → ℝ`. -/
noncomputable def topKSchedule {K : ℕ} (f : Fin K → ℝ) (m : ℕ) : Fin K → ℝ :=
  fun k ↦ if k ∈ topKIndices f m then 1 else 0

theorem topKSchedule_def {K : ℕ} (f : Fin K → ℝ) (m : ℕ) :
    topKSchedule f m = fun k ↦ if k ∈ topKIndices f m then 1 else 0 := by rfl

@[simp, grind =]
theorem topKSchedule_apply {K : ℕ} (f : Fin K → ℝ) (m : ℕ) (k : Fin K) :
    topKSchedule f m k = if k ∈ topKIndices f m then 1 else 0 := by rfl

/-- `topKSchedule f m` takes values in `{0, 1}`. -/
theorem topKSchedule_isBinary {K : ℕ} (f : Fin K → ℝ) (m : ℕ) (k : Fin K) :
    topKSchedule f m k = 0 ∨ topKSchedule f m k = 1 := by
  rw [topKSchedule_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- When `m ≤ K`, the entries of `topKSchedule f m` sum to `m`. -/
theorem sum_topKSchedule {K : ℕ} (f : Fin K → ℝ) {m : ℕ} (hm : m ≤ K) :
    ∑ k : Fin K, topKSchedule f m k = (m : ℝ) := by
  simp only [topKSchedule_apply, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast card_topKIndices f hm

/-- Single-slot scheduling optimality: selecting the `m` largest values of `f` maximizes
`∑ k, a k * f k` over all binary schedules `a : Fin K → ℝ` with `∑ k, a k = m`. -/
theorem top_m_schedule_optimal {K : ℕ} (f : Fin K → ℝ) {m : ℕ} (hm : m ≤ K)
    {a : Fin K → ℝ} (habin : ∀ k : Fin K, a k = 0 ∨ a k = 1)
    (hasum : ∑ k : Fin K, a k = (m : ℝ)) :
    ∑ k : Fin K, a k * f k ≤ ∑ k : Fin K, topKSchedule f m k * f k := by
  let S : Finset (Fin K) := activeUsers a
  let Sstar : Finset (Fin K) := topKIndices f m
  have hScard : S.card = m := by
    have h1 : (S.card : ℝ) = (m : ℝ) := by
      rw [← numActiveUsers_apply, ← sum_eq_numActiveUsers_of_binary habin, hasum]
    exact Nat.cast_injective h1
  have hSstar_card : Sstar.card = m := card_topKIndices f hm
  have hsum_a : ∑ k : Fin K, a k * f k = ∑ k ∈ S, f k := by
    have hrew : ∀ k : Fin K, a k * f k = if k ∈ S then f k else 0 := by
      intro k
      by_cases hk : k ∈ S
      · have hak : a k = 1 := mem_activeUsers_iff.mp hk
        simp [hk, hak]
      · have hak : a k = 0 := (habin k).resolve_right (fun h1 ↦ hk (mem_activeUsers_iff.mpr h1))
        simp [hk, hak]
    simp [hrew]
  have hsum_star : ∑ k : Fin K, topKSchedule f m k * f k = ∑ k ∈ Sstar, f k := by
    have hrew : ∀ k : Fin K, topKSchedule f m k * f k = if k ∈ Sstar then f k else 0 := by
      intro k
      dsimp only [Sstar]
      rw [topKSchedule_apply]
      split_ifs <;> simp
    simp only [hrew, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum_a, hsum_star]
  have hdiff_card : (S \ Sstar).card = (Sstar \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S Sstar
    have h2 := Finset.card_sdiff_add_card_inter Sstar S
    rw [Finset.inter_comm] at h2
    omega
  have hsplit1 : ∑ k ∈ S, f k = (∑ j ∈ S \ Sstar, f j) + ∑ k ∈ S ∩ Sstar, f k := by
    have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := S) (s₂ := Sstar))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hsplit2 : ∑ k ∈ Sstar, f k = (∑ i ∈ Sstar \ S, f i) + ∑ k ∈ Sstar ∩ S, f k := by
    have h := Finset.sum_sdiff (f := f) (Finset.inter_subset_left (s₁ := Sstar) (s₂ := S))
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  by_cases hemp : (S \ Sstar).Nonempty
  · have hemp2 : (Sstar \ S).Nonempty := Finset.card_pos.mp (hdiff_card ▸ Finset.card_pos.mpr hemp)
    let thresh : ℝ := (S \ Sstar).sup' hemp f
    have hle_thresh : ∀ j ∈ S \ Sstar, f j ≤ thresh := fun j hj ↦ Finset.le_sup' f hj
    have hthresh_le : ∀ i ∈ Sstar \ S, thresh ≤ f i := by
      intro i hi
      rw [Finset.sup'_le_iff]
      intro j hj
      exact topKIndices_ge_of_not_mem f m (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).2
    have hsdiff_le : ∑ j ∈ S \ Sstar, f j ≤ ∑ i ∈ Sstar \ S, f i := by
      calc
        ∑ j ∈ S \ Sstar, f j ≤ ∑ _j ∈ S \ Sstar, thresh := Finset.sum_le_sum hle_thresh
        _ = ((S \ Sstar).card : ℝ) * thresh := by simp
        _ = ((Sstar \ S).card : ℝ) * thresh := by rw [hdiff_card]
        _ = ∑ _i ∈ Sstar \ S, thresh := by simp
        _ ≤ ∑ i ∈ Sstar \ S, f i := Finset.sum_le_sum hthresh_le
    rw [hsplit1, hsplit2, Finset.inter_comm Sstar S]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hemp2 : Sstar \ S = ∅ := Finset.card_eq_zero.mp (by rw [← hdiff_card, hemp]; simp)
    rw [hsplit1, hsplit2, hemp, hemp2, Finset.inter_comm Sstar S]

/-- Minimum `x`-coordinate among all ground sensor locations. -/
noncomputable def sensorBoxMinX {K : ℕ} [NeZero K] (d : Fin K → PlanePos) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ d k 0

/-- Maximum `x`-coordinate among all ground sensor locations. -/
noncomputable def sensorBoxMaxX {K : ℕ} [NeZero K] (d : Fin K → PlanePos) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k 0

/-- Minimum `y`-coordinate among all ground sensor locations. -/
noncomputable def sensorBoxMinY {K : ℕ} [NeZero K] (d : Fin K → PlanePos) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ d k 1

/-- Maximum `y`-coordinate among all ground sensor locations. -/
noncomputable def sensorBoxMaxY {K : ℕ} [NeZero K] (d : Fin K → PlanePos) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ d k 1

/-- Orthogonal coordinate-wise projection of a horizontal UAV position onto the smallest
axis-aligned bounding rectangle containing all ground sensors. -/
noncomputable def projectToSensorBox {K : ℕ} [NeZero K]
    (d : Fin K → PlanePos) (q : PlanePos) : PlanePos :=
  WithLp.toLp 2 ![
    max (sensorBoxMinX d) (min (sensorBoxMaxX d) (q 0)),
    max (sensorBoxMinY d) (min (sensorBoxMaxY d) (q 1))
  ]

theorem projectToSensorBox_def {K : ℕ} [NeZero K]
    (d : Fin K → PlanePos) (q : PlanePos) :
    projectToSensorBox d q =
      WithLp.toLp 2 ![
        max (sensorBoxMinX d) (min (sensorBoxMaxX d) (q 0)),
        max (sensorBoxMinY d) (min (sensorBoxMaxY d) (q 1))
      ] := by rfl

@[simp, grind =]
theorem projectToSensorBox_zero {K : ℕ} [NeZero K]
    (d : Fin K → PlanePos) (q : PlanePos) :
    projectToSensorBox d q 0 = max (sensorBoxMinX d) (min (sensorBoxMaxX d) (q 0)) := by rfl

@[simp, grind =]
theorem projectToSensorBox_one {K : ℕ} [NeZero K]
    (d : Fin K → PlanePos) (q : PlanePos) :
    projectToSensorBox d q 1 = max (sensorBoxMinY d) (min (sensorBoxMaxY d) (q 1)) := by rfl

/-- The projected position always lies inside the sensor bounding box. -/
theorem projectToSensorBox_mem_box {K : ℕ} [NeZero K]
    (d : Fin K → PlanePos) (q : PlanePos) :
    sensorBoxMinX d ≤ projectToSensorBox d q 0 ∧
      projectToSensorBox d q 0 ≤ sensorBoxMaxX d ∧
      sensorBoxMinY d ≤ projectToSensorBox d q 1 ∧
      projectToSensorBox d q 1 ≤ sensorBoxMaxY d := by
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  have hx : sensorBoxMinX d ≤ sensorBoxMaxX d :=
    le_trans (Finset.inf'_le (fun k ↦ d k 0) (Finset.mem_univ k₀))
      (Finset.le_sup' (fun k ↦ d k 0) (Finset.mem_univ k₀))
  have hy : sensorBoxMinY d ≤ sensorBoxMaxY d :=
    le_trans (Finset.inf'_le (fun k ↦ d k 1) (Finset.mem_univ k₀))
      (Finset.le_sup' (fun k ↦ d k 1) (Finset.mem_univ k₀))
  refine ⟨le_max_left _ _, max_le hx (min_le_left _ _),
    le_max_left _ _, max_le hy (min_le_left _ _)⟩

private theorem abs_clamp_sub_le {a b c x : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    |max a (min b x) - c| ≤ |x - c| := by
  rcases lt_or_ge x a with hxa | hxa
  · rw [min_eq_right (le_trans hxa.le (le_trans hac hcb)), max_eq_left hxa.le]
    rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (sub_nonpos.mpr (le_trans hxa.le hac))]
    linarith
  · rcases le_or_gt x b with hxb | hxb
    · rw [min_eq_right hxb, max_eq_right hxa]
    · rw [min_eq_left hxb.le, max_eq_right (le_trans hac hcb)]
      rw [abs_of_nonneg (sub_nonneg.mpr hcb), abs_of_nonneg (sub_nonneg.mpr (le_trans hcb hxb.le))]
      linarith

/-- Clamping a horizontal UAV coordinate to the sensor bounding box never increases the 3D
distance to any ground sensor. -/
theorem uavDist_projectToSensorBox_le {K : ℕ} [NeZero K]
    (d : Fin K → PlanePos) (q : PlanePos) (z : ℝ) (k : Fin K) :
    uavDist (projectToSensorBox d q) (d k) z ≤ uavDist q (d k) z := by
  rw [uavDist_def, uavDist_def]
  apply Real.sqrt_le_sqrt
  have hx_abs := abs_clamp_sub_le (x := q 0)
    (Finset.inf'_le (fun j ↦ d j 0) (Finset.mem_univ k))
    (Finset.le_sup' (fun j ↦ d j 0) (Finset.mem_univ k))
  have hy_abs := abs_clamp_sub_le (x := q 1)
    (Finset.inf'_le (fun j ↦ d j 1) (Finset.mem_univ k))
    (Finset.le_sup' (fun j ↦ d j 1) (Finset.mem_univ k))
  have hx_sq : (projectToSensorBox d q 0 - d k 0) ^ 2 ≤ (q 0 - d k 0) ^ 2 := by
    rw [← sq_abs (projectToSensorBox d q 0 - d k 0), ← sq_abs (q 0 - d k 0)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hx_abs)
  have hy_sq : (projectToSensorBox d q 1 - d k 1) ^ 2 ≤ (q 1 - d k 1) ^ 2 := by
    rw [← sq_abs (projectToSensorBox d q 1 - d k 1), ← sq_abs (q 1 - d k 1)]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_abs]; exact hy_abs)
  have hnorm1 : ‖projectToSensorBox d q - d k‖ ^ 2 =
      (projectToSensorBox d q 0 - d k 0) ^ 2 + (projectToSensorBox d q 1 - d k 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hnorm2 : ‖q - d k‖ ^ 2 = (q 0 - d k 0) ^ 2 + (q 1 - d k 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  linarith

/-- `slotDualGain` is monotonically non-increasing in link distance `d > 0` whenever `α ≥ 0`. -/
theorem slotDualGain_antitone_dist {N : ℕ} (hN : 0 < N)
    {γ₀ α d₁ d₂ κ lam mu : ℝ}
    (hγ : 0 < γ₀) (hα : 0 ≤ α) (hd₁ : 0 < d₁) (hd₁₂ : d₁ ≤ d₂)
    (hκ : 0 < κ) (hlam : 0 < lam) (hmu : 0 < mu) :
    slotDualGain N γ₀ α d₂ κ lam mu ≤ slotDualGain N γ₀ α d₁ κ lam mu := by
  have hd₂ : 0 < d₂ := lt_of_lt_of_le hd₁ hd₁₂
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let p2 : ℝ := wfPower N γ₀ α d₂ 1 κ lam mu
  have hp2_nonneg : 0 ≤ p2 := wfPower_nonneg N γ₀ α d₂ zero_le_one κ lam mu
  have hid2 := wf_slot_identity (α := α) hN hγ hd₂ (Or.inr rfl) hκ hlam hmu
  have hid1 := wf_slot_identity (α := α) hN hγ hd₁ (Or.inr rfl) hκ hlam hmu
  have hmax1 := wfPower_isGlobalMax (α := α) hN hγ hd₁ (Or.inr rfl) hκ hlam hmu hp2_nonneg
  have hdα_pos : 0 < d₁ ^ α := Real.rpow_pos_of_pos hd₁ α
  have hdα_le : d₁ ^ α ≤ d₂ ^ α := Real.rpow_le_rpow hd₁.le hd₁₂ hα
  have hsnr_le : κ * p2 * γ₀ / d₂ ^ α ≤ κ * p2 * γ₀ / d₁ ^ α :=
    div_le_div_of_nonneg_left (by positivity) hdα_pos hdα_le
  have hlog_le : Real.logb 2 (1 + κ * p2 * γ₀ / d₂ ^ α) ≤
      Real.logb 2 (1 + κ * p2 * γ₀ / d₁ ^ α) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  have hmid :
      (lam * 1 / (N : ℝ)) * Real.logb 2 (1 + κ * p2 * γ₀ / d₂ ^ α) - mu * p2 ≤
        (lam * 1 / (N : ℝ)) * Real.logb 2 (1 + κ * p2 * γ₀ / d₁ ^ α) - mu * p2 := by
    have := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ lam * 1 / (N : ℝ))
    linarith
  have hchain : (1 / (N : ℝ)) * slotDualGain N γ₀ α d₂ κ lam mu ≤
      (1 / (N : ℝ)) * slotDualGain N γ₀ α d₁ κ lam mu := by
    rw [← hid2, ← hid1]
    exact le_trans hmid hmax1
  have hmul := mul_le_mul_of_nonneg_left hchain hNpos.le
  have hcancel1 : (N : ℝ) * ((1 / (N : ℝ)) * slotDualGain N γ₀ α d₂ κ lam mu) =
      slotDualGain N γ₀ α d₂ κ lam mu := by field_simp [hNpos.ne']
  have hcancel2 : (N : ℝ) * ((1 / (N : ℝ)) * slotDualGain N γ₀ α d₁ κ lam mu) =
      slotDualGain N γ₀ α d₁ κ lam mu := by field_simp [hNpos.ne']
  linarith

/-- Clamping `q` onto the sensor bounding box never decreases the weighted sum of single-slot
dual gains, proving that the 2D search over `q` can be restricted to the sensor bounding box. -/
theorem slotDualGain_le_projectToSensorBox {K N : ℕ} [NeZero K] (hN : 0 < N)
    {γ₀ α z κ : ℝ} (hγ : 0 < γ₀) (hα : 0 ≤ α) (hz : z ≠ 0) (hκ : 0 < κ)
    (d : Fin K → PlanePos) (a lam mu : Fin K → ℝ)
    (ha : ∀ k : Fin K, 0 ≤ a k)
    (hlam : ∀ k : Fin K, 0 < lam k) (hmu : ∀ k : Fin K, 0 < mu k)
    (q : PlanePos) :
    ∑ k : Fin K, a k * slotDualGain N γ₀ α (uavDist q (d k) z) κ (lam k) (mu k) ≤
      ∑ k : Fin K,
        a k * slotDualGain N γ₀ α (uavDist (projectToSensorBox d q) (d k) z) κ (lam k) (mu k) := by
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (ha k)
  exact slotDualGain_antitone_dist hN hγ hα
    (uavDist_pos_of_ne_zero (projectToSensorBox d q) (d k) hz)
    (uavDist_projectToSensorBox_le d q z k)
    hκ (hlam k) (hmu k)

/-- Clamping `q` onto the sensor bounding box also never decreases any sensor's single-slot
rate `stationarySlotRate` under nonnegative parameters. -/
theorem stationarySlotRate_le_projectToSensorBox {K : ℕ} [NeZero K]
    (M : ℕ) {γ₀ α z : ℝ} (hγ : 0 ≤ γ₀) (hα : 0 ≤ α) (hz : z ≠ 0)
    (d : Fin K → PlanePos) (a p : Fin K → ℝ)
    (ha : ∀ k : Fin K, a k = 0 ∨ a k = 1)
    (hp : ∀ k : Fin K, 0 ≤ p k)
    (hM : ∑ k : Fin K, a k ≤ (M : ℝ))
    (q : PlanePos) (k : Fin K) :
    stationarySlotRate M γ₀ α z d q a p k ≤
      stationarySlotRate M γ₀ α z d (projectToSensorBox d q) a p k := by
  rw [stationarySlotRate_apply, stationarySlotRate_apply]
  have ha_nonneg : 0 ≤ a k := by rcases ha k with h0 | h1 <;> linarith
  refine mul_le_mul_of_nonneg_left ?_ ha_nonneg
  have hKn_le : (numActiveUsers a : ℝ) ≤ (M : ℝ) := by
    rw [← sum_eq_numActiveUsers_of_binary ha]
    exact hM
  have hmux_nonneg : 0 ≤ muxGain M (numActiveUsers a) := (muxGain_nonneg_and_le hKn_le).1
  have hnum_nonneg : 0 ≤ muxGain M (numActiveUsers a) * p k * γ₀ :=
    mul_nonneg (mul_nonneg hmux_nonneg (hp k)) hγ
  have hd_proj_pos : 0 < uavDist (projectToSensorBox d q) (d k) z :=
    uavDist_pos_of_ne_zero (projectToSensorBox d q) (d k) hz
  have hd_le : uavDist (projectToSensorBox d q) (d k) z ≤ uavDist q (d k) z :=
    uavDist_projectToSensorBox_le d q z k
  have hpow_pos : 0 < (z ^ 2 + ‖projectToSensorBox d q - d k‖ ^ 2) ^ (α / 2) := by
    rw [← uavDist_rpow]
    exact Real.rpow_pos_of_pos hd_proj_pos α
  have hpow_le : (z ^ 2 + ‖projectToSensorBox d q - d k‖ ^ 2) ^ (α / 2) ≤
      (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) := by
    rw [← uavDist_rpow, ← uavDist_rpow]
    exact Real.rpow_le_rpow hd_proj_pos.le hd_le hα
  have hdiv : muxGain M (numActiveUsers a) * p k * γ₀ / (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) ≤
      muxGain M (numActiveUsers a) * p k * γ₀ /
        (z ^ 2 + ‖projectToSensorBox d q - d k‖ ^ 2) ^ (α / 2) :=
    div_le_div_of_nonneg_left hnum_nonneg hpow_pos hpow_le
  have harg_pos : 0 < 1 + muxGain M (numActiveUsers a) * p k * γ₀ /
      (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) := by
    have : 0 ≤ muxGain M (numActiveUsers a) * p k * γ₀ /
        (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) :=
      div_nonneg hnum_nonneg (le_trans hpow_pos.le hpow_le)
    linarith
  exact Real.logb_le_logb_of_le one_lt_two harg_pos (by linarith)

/-! ### 4. Subgradients, Time-Sharing Strong Duality Gap, `(P2.1)` Repair, and Asymptotics -/

/-- Subgradient inequality for the Lagrange dual function `g₁(λ, μ)`: at any primal slot-feasible
maximizer `(q*, a*, p*)` attaining `dualFunc1 cfg lam* mu*`, the vector of residual rates and
power slacks forms a subgradient of `dualFunc1`. -/
theorem dualFunc1_subgradient {K N : ℕ} (cfg : SystemConfig K N)
    {qStar : Fin N → PlanePos} {aStar pStar : Fin K → Fin N → ℝ}
    {lamStar muStar lam mu : Fin K → ℝ}
    (habin : IsBinarySchedule aStar)
    (haM : ∀ n : Fin N, ∑ k : Fin K, aStar k n ≤ (cfg.M : ℝ))
    (hpnonneg : ∀ k : Fin K, ∀ n : Fin N, 0 ≤ pStar k n)
    (hattain : dualFunc1 cfg lamStar muStar = lagrangian1 cfg qStar pStar aStar 0 lamStar muStar)
    (hbdd : BddAbove {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu}) :
    dualFunc1 cfg lamStar muStar +
      (∑ k : Fin K, (lam k - lamStar k) *
        approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qStar aStar pStar k) +
      (∑ k : Fin K, (mu k - muStar k) * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, pStar k n)) ≤
      dualFunc1 cfg lam mu := by
  have hsup : lagrangian1 cfg qStar pStar aStar 0 lam mu ≤ dualFunc1 cfg lam mu :=
    le_csSup hbdd ⟨qStar, pStar, aStar, habin, haM, hpnonneg, rfl⟩
  have hdiff : lagrangian1 cfg qStar pStar aStar 0 lam mu =
      lagrangian1 cfg qStar pStar aStar 0 lamStar muStar +
        (∑ k : Fin K, (lam k - lamStar k) *
          approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qStar aStar pStar k) +
        (∑ k : Fin K, (mu k - muStar k) * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, pStar k n)) := by
    simp only [lagrangian1_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  linarith

/-- Slot-stationary specialization of `dualFunc1_subgradient` when the optimal dual trajectory,
schedule, and power allocation are constant across all `N` time slots (`N ≥ 1`) at altitude `z₀`. -/
theorem dualFunc1_subgradient_stationary {K N : ℕ} (cfg : SystemConfig K N) (hN : 0 < N)
    {z₀ : ℝ} (hz : ∀ n : Fin N, cfg.z n = z₀)
    {qBar : PlanePos} {aBar pBar : Fin K → ℝ}
    {lamStar muStar lam mu : Fin K → ℝ}
    (habin : ∀ k : Fin K, aBar k = 0 ∨ aBar k = 1)
    (haM : ∑ k : Fin K, aBar k ≤ (cfg.M : ℝ))
    (hpnonneg : ∀ k : Fin K, 0 ≤ pBar k)
    (hattain : dualFunc1 cfg lamStar muStar =
      lagrangian1 cfg (fun _ ↦ qBar) (fun k _ ↦ pBar k) (fun k _ ↦ aBar k) 0 lamStar muStar)
    (hbdd : BddAbove {v : ℝ | ∃ (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian1 cfg q p a 0 lam mu}) :
    dualFunc1 cfg lamStar muStar +
      (∑ k : Fin K, (lam k - lamStar k) *
        stationarySlotRate cfg.M cfg.γ₀ cfg.α z₀ cfg.d qBar aBar pBar k) +
      (∑ k : Fin K, (mu k - muStar k) * ((N : ℝ) * cfg.Pbar - (N : ℝ) * pBar k)) ≤
      dualFunc1 cfg lam mu := by
  have habin' : IsBinarySchedule (fun k (_ : Fin N) ↦ aBar k) := by
    rw [isBinarySchedule_def]
    exact fun k _ ↦ habin k
  have hsub := dualFunc1_subgradient cfg
    (qStar := fun _ ↦ qBar) (aStar := fun k _ ↦ aBar k) (pStar := fun k _ ↦ pBar k)
    habin' (fun _ ↦ haM) (fun k _ ↦ hpnonneg k) hattain hbdd
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrate : ∀ k : Fin K,
      approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z (fun _ ↦ qBar)
        (fun k _ ↦ aBar k) (fun k _ ↦ pBar k) k =
        stationarySlotRate cfg.M cfg.γ₀ cfg.α z₀ cfg.d qBar aBar pBar k := by
    intro k
    have hslot : ∀ n : Fin N,
        approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z (fun _ ↦ qBar)
          (fun k _ ↦ aBar k) (fun k _ ↦ pBar k) k n =
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z₀ cfg.d qBar aBar pBar k := fun n ↦ by
      simp [hz n]
    simp only [approxAvgRate_apply, hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hNpos.ne']
  have hpow : ∀ k : Fin K, ∑ _n : Fin N, pBar k = (N : ℝ) * pBar k := fun k ↦ by simp
  simpa only [hrate, hpow] using hsub

/-- Every discrete feasible solution of `(P2)` at constant altitude `z₀` embeds into the
continuous time-sharing relaxation `IsFeasibleTimeSharingP2` with uniform slot durations `T / N`. -/
theorem timeSharingP2_of_feasibleP2 {K N : ℕ} (cfg : SystemConfig K N) (hN : 0 < N)
    {z₀ T : ℝ} (hz : ∀ n : Fin N, cfg.z n = z₀) (hT : 0 < T)
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ}
    (hp : IsFeasibleP2 cfg q a p r) :
    IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z₀ cfg.Pbar T cfg.d
      q (fun n k ↦ a k n) (fun n k ↦ p k n) (fun _ ↦ T / (N : ℝ)) r := by
  rw [isFeasibleP2_def] at hp
  rcases hp with ⟨hrate, haM, habin, hpow, hpnonneg⟩
  rw [isBinarySchedule_def] at habin
  rw [isFeasibleTimeSharingP2_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨?_, fun _ ↦ div_nonneg hT.le hNpos.le, ?_, ?_, ?_⟩
  · intro n
    rw [isValidHoverMode_def]
    exact ⟨haM n, fun k ↦ habin k n, fun k ↦ hpnonneg k n⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  · intro k
    have heq :
        (1 / T) * ∑ n : Fin N,
          (T / (N : ℝ)) * stationarySlotRate cfg.M cfg.γ₀ cfg.α z₀ cfg.d (q n)
            (fun j ↦ a j n) (fun j ↦ p j n) k =
          approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k := by
      rw [approxAvgRate_apply]
      have hterm : ∀ n : Fin N,
          (T / (N : ℝ)) * stationarySlotRate cfg.M cfg.γ₀ cfg.α z₀ cfg.d (q n)
            (fun j ↦ a j n) (fun j ↦ p j n) k =
            (T / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := fun n ↦ by
        simp [hz n]
      simp only [hterm, ← Finset.mul_sum]
      field_simp [hT.ne', hNpos.ne']
    rw [heq]
    exact hrate k
  · intro k
    have heq : (1 / T) * ∑ n : Fin N, (T / (N : ℝ)) * p k n =
        (1 / (N : ℝ)) * ∑ n : Fin N, p k n := by
      rw [← Finset.mul_sum]
      field_simp [hT.ne', hNpos.ne']
    rw [heq]
    exact hpow k

/-- Finite-slot duality gap counterexample: for `N = 1` slot, `K = 2` sensors, and `M = 1`
antenna, every discrete feasible solution of `(P2)` achieves `r ≤ 0`, whereas continuous
time-sharing achieves a strictly positive max-min rate `r > 0`. -/
theorem discrete_P2_duality_gap_example :
    ∃ (cfg : SystemConfig 2 1) (z₀ T : ℝ),
      (∀ n : Fin 1, cfg.z n = z₀) ∧
      0 < T ∧
      (∀ q a p r, IsFeasibleP2 cfg q a p r → r ≤ 0) ∧
      ∃ (qTS : Fin 2 → PlanePos) (aTS pTS : Fin 2 → Fin 2 → ℝ) (τ : Fin 2 → ℝ) (rTS : ℝ),
        0 < rTS ∧
        IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z₀ cfg.Pbar T cfg.d qTS aTS pTS τ rTS := by
  let d0 : PlanePos := WithLp.toLp 2 ![0, 0]
  let d1 : PlanePos := WithLp.toLp 2 ![10, 0]
  let cfg : SystemConfig 2 1 := {
    M := 1
    γ₀ := 1
    α := 2
    Pbar := 1
    d := ![d0, d1]
    z := fun _ ↦ 1
  }
  refine ⟨cfg, 1, 2, fun _ ↦ rfl, by norm_num, ?_, ?_⟩
  · intro q a p r hfeas
    rw [isFeasibleP2_def] at hfeas
    rcases hfeas with ⟨hrate, haM, habin, _, _⟩
    rw [isBinarySchedule_def] at habin
    have hsum := haM 0
    rw [Fin.sum_univ_two] at hsum
    have hM1 : (cfg.M : ℝ) = 1 := by norm_num [cfg]
    rw [hM1] at hsum
    rcases habin 0 0 with ha0 | ha0 <;> rcases habin 1 0 with ha1 | ha1
    · have h0 : approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p 0 = 0 := by simp [ha0]
      linarith [hrate 0]
    · have h0 : approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p 0 = 0 := by simp [ha0]
      linarith [hrate 0]
    · have h1 : approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p 1 = 0 := by simp [ha1]
      linarith [hrate 1]
    · linarith
  · let qTS : Fin 2 → PlanePos := ![d0, d1]
    let aTS : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let pTS : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let τ : Fin 2 → ℝ := ![1, 1]
    let rTS : ℝ := (1 / 2) * Real.logb 2 2
    refine ⟨qTS, aTS, pTS, τ, rTS, ?_, ?_⟩
    · dsimp [rTS]
      rw [Real.logb_self_eq_one one_lt_two]
      norm_num
    · rw [isFeasibleTimeSharingP2_def]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro ω
        rw [isValidHoverMode_def]
        fin_cases ω <;> refine ⟨?_, ?_, ?_⟩
        · simp [aTS, cfg]
        · intro k; fin_cases k <;> simp [aTS]
        · intro k; fin_cases k <;> simp [pTS]
        · simp [aTS, cfg]
        · intro k; fin_cases k <;> simp [aTS]
        · intro k; fin_cases k <;> simp [pTS]
      · intro ω; fin_cases ω <;> simp [τ]
      · simp [τ]; norm_num
      · have hact0 : activeUsers (![1, 0] : Fin 2 → ℝ) = {0} := by
          ext j; fin_cases j <;> simp
        have hact1 : activeUsers (![0, 1] : Fin 2 → ℝ) = {1} := by
          ext j; fin_cases j <;> simp
        intro k
        fin_cases k
        · have hlog : Real.logb 2 (1 + 1 : ℝ) = 1 := by
            norm_num [Real.logb_self_eq_one one_lt_two]
          simp [Fin.sum_univ_two, τ, qTS, aTS, pTS, cfg, hact0, rTS, hlog]
        · have hlog : Real.logb 2 (1 + 1 : ℝ) = 1 := by
            norm_num [Real.logb_self_eq_one one_lt_two]
          simp [Fin.sum_univ_two, τ, qTS, aTS, pTS, cfg, hact1, rTS, hlog]
      · intro k
        fin_cases k <;> simp [Fin.sum_univ_two, τ, pTS, cfg] <;> norm_num

/-- Every feasible solution of the power-constrained repair `IsFeasibleRepairedP21` is also
feasible for literal `IsFeasibleP21`. -/
theorem repairedP21_implies_P21 {K Ω : ℕ} {T Pbar : ℝ}
    {rStar pStar : Fin K → Fin Ω → ℝ} {τ : Fin Ω → ℝ} {r : ℝ}
    (h : IsFeasibleRepairedP21 T Pbar rStar pStar τ r) :
    IsFeasibleP21 T rStar τ r := by
  rw [isFeasibleRepairedP21_def] at h
  exact h.1

/-- Any feasible solution of `IsFeasibleRepairedP21` built from valid hovering modes yields a
feasible continuous time-sharing schedule in `IsFeasibleTimeSharingP2`. -/
theorem repairedP21_to_timeSharingP2 {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    {d : Fin K → PlanePos} {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ}
    (hmodes : ∀ ω : Fin Ω, IsValidHoverMode M (a ω) (p ω))
    (hrep : IsFeasibleRepairedP21 T Pbar
      (fun k ω ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)
      (fun k ω ↦ p ω k) τ r) :
    IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r := by
  rw [isFeasibleRepairedP21_def, isFeasibleP21_def] at hrep
  rw [isFeasibleTimeSharingP2_def]
  exact ⟨hmodes, hrep.1.2.2, hrep.1.2.1, hrep.1.1, hrep.2⟩

/-- Counterexample showing that literal `(P2.1)` omits the per-sensor average power constraint:
even when a power-feasible time-sharing allocation exists, literal `(P2.1)` admits optimal
hovering durations `τ` that violate `(1 / T) ∑ ω, τ ω * p*_{k,ω} ≤ P̄`. -/
theorem literalP21_power_violation_counterexample :
    ∃ (T Pbar : ℝ) (rStar pStar : Fin 2 → Fin 2 → ℝ) (τ_viol : Fin 2 → ℝ) (r : ℝ),
      0 < T ∧
      0 < Pbar ∧
      IsFeasibleP21 T rStar τ_viol r ∧
      ¬ IsFeasibleRepairedP21 T Pbar rStar pStar τ_viol r ∧
      ∃ τ_rep : Fin 2 → ℝ, IsFeasibleRepairedP21 T Pbar rStar pStar τ_rep r := by
  let rStar : Fin 2 → Fin 2 → ℝ := ![ ![1, 1], ![1, 1] ]
  let pStar : Fin 2 → Fin 2 → ℝ := ![ ![2, 0], ![0, 2] ]
  let τ_viol : Fin 2 → ℝ := ![2, 0]
  let τ_rep : Fin 2 → ℝ := ![1, 1]
  refine ⟨2, 1, rStar, pStar, τ_viol, 1, by norm_num, by norm_num, ?_, ?_, τ_rep, ?_⟩
  · rw [isFeasibleP21_def]
    refine ⟨?_, ?_, ?_⟩
    · intro k; fin_cases k <;> simp [Fin.sum_univ_two, τ_viol, rStar]
    · simp [Fin.sum_univ_two, τ_viol]
    · intro ω; fin_cases ω <;> simp [τ_viol]
  · intro hrep
    rw [isFeasibleRepairedP21_def] at hrep
    have hp0 := hrep.2 0
    simp [Fin.sum_univ_two, τ_viol, pStar] at hp0
  · rw [isFeasibleRepairedP21_def, isFeasibleP21_def]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro k; fin_cases k <;> simp [Fin.sum_univ_two, τ_rep, rStar] <;> norm_num
    · simp [Fin.sum_univ_two, τ_rep]; norm_num
    · intro ω; fin_cases ω <;> simp [τ_rep]
    · intro k; fin_cases k <;> simp [Fin.sum_univ_two, τ_rep, pStar]

/-- Asymptotic optimality bound for hover-and-fly trajectories: if `N` slots decompose into
hovering slots `H` (where every sensor achieves at least `r_hov` on average over `H`) and
flying slots `Hᶜ` (where slot rates are nonnegative), then the horizon-averaged rate is at
least `(1 - |Hᶜ| / N) * r_hov`, approaching `r_hov` as `T → ∞` or `v_h → ∞`. -/
theorem hover_and_fly_asymptotic_rate_bound {K N : ℕ} (hN : 0 < N)
    (cfg : SystemConfig K N) (q : Fin N → PlanePos) (a p : Fin K → Fin N → ℝ)
    (H : Finset (Fin N)) {rhov : ℝ}
    (hhov : ∀ k : Fin K,
      (H.card : ℝ) * rhov ≤ ∑ n ∈ H, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n)
    (hfly_nonneg : ∀ k : Fin K, ∀ n ∉ H,
      0 ≤ approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n)
    (k : Fin K) :
    (1 - ((Hᶜ).card : ℝ) / (N : ℝ)) * rhov ≤
      approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcard : H.card + (Hᶜ).card = N := by simp [Fintype.card_fin]
  have hcard_real : (H.card : ℝ) + ((Hᶜ).card : ℝ) = (N : ℝ) := by exact_mod_cast hcard
  have hratio : 1 - ((Hᶜ).card : ℝ) / (N : ℝ) = (H.card : ℝ) / (N : ℝ) := by
    field_simp [hNpos.ne']
    linarith
  rw [hratio, approxAvgRate_apply]
  have hsum_split :
      ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n =
        (∑ n ∈ H, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n) +
          ∑ n ∈ Hᶜ, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n :=
    (Finset.sum_add_sum_compl H _).symm
  have hcompl_nonneg :
      0 ≤ ∑ n ∈ Hᶜ, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n :=
    Finset.sum_nonneg fun n hn ↦ hfly_nonneg k n (Finset.mem_compl.mp hn)
  have htot : (H.card : ℝ) * rhov ≤
      ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := by
    linarith [hhov k]
  calc
    (H.card : ℝ) / (N : ℝ) * rhov = (1 / (N : ℝ)) * ((H.card : ℝ) * rhov) := by ring
    _ ≤ (1 / (N : ℝ)) *
          ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n :=
        mul_le_mul_of_nonneg_left htot (by positivity)

end Papers.arxiv_2002_09849
