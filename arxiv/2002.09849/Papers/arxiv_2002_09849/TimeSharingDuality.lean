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

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Antenna UAV Data Harvesting: Time-Sharing Relaxation and Strong Duality

Formalization of continuous time-sharing vs. discrete `N`-slot `(P2)`, Yu–Lui time-sharing
convexity, Slater strong duality existence, and saddle-point optimality in *Multi-Antenna UAV Data
Harvesting: Joint Trajectory and Communication Optimization* by Jingwei Zhang, Yong Zeng, and Rui
Zhang (`arXiv:2002.09849v1`, Section III, lines 406, 528–542).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Continuous time-sharing vs. discrete `N`-slot `(P2)` (`Section III-C`, lines 528–542)**:
  - `IsOptimalTimeSharingP2`, `isFeasibleTimeSharingP2_scale`: global optimality across finite
    hovering-mode ensembles and horizon scaling invariance.
  - `timeSharing_realizes_discrete_P2`: exact discrete `N`-slot realization when
    `τ_ω / T = m_ω / N`.
  - `timeSharing_slot_rounding_bound`, `timeSharing_slot_rounding_asymptotic`: floor rounding
    `m_ω = ⌊N τ_ω / T⌋` achieves rate within `(Ω / N) r_max` of the time-sharing rate.
  - `discrete_P2_duality_gap_counterexample`: `N = 1, K = 2, M = 1` witness where discrete `(P2)`
    has optimal value `0` while continuous time-sharing achieves strictly positive rate.
- **Time-sharing strong duality and saddle-point optimality (`Section III`, lines 406, 530–542)**:
  - `slotLagrangian`, `slotDualSet`, `slotDualBound`, `slotDualSet_bddAbove`: stationary
    single-slot Lagrangian and Lagrange dual bound.
  - `timeSharingAchievableRates`, `timeSharingOptVal`: achievable rate set and optimal value of
    continuous time-sharing `(P2)`.
  - `timeSharing_weak_duality_of_bddAbove`, `timeSharing_weak_duality`,
    `timeSharing_optimal_of_saddle`: weak duality and zero duality gap from active-mode dual
    optimality and complementary slackness.
  - `timeSharing_strong_duality`, `timeSharing_strong_duality_asymptotic_P2`: general Yu–Lui
    convexity + Slater (`P̄ > 0`) strong duality existence proving zero duality gap between
    continuous time-sharing `(P2)` and its Lagrange dual, plus asymptotic attainment by discrete
    `N`-slot `(P2)` as `N → ∞`.
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

/-! ### 1. Continuous Time-Sharing Optimality and Discrete Realizations -/

/-- Global optimality of a continuous time-sharing ensemble `(q, a, p, τ, r)` over all finite
hovering-mode ensembles with the same physical parameters and horizon `T`. -/
def IsOptimalTimeSharingP2 {K Ω : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ)
    (d : Fin K → PlanePos) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) : Prop :=
  IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r ∧
    ∀ (Ω' : ℕ) (q' : Fin Ω' → PlanePos) (a' p' : Fin Ω' → Fin K → ℝ)
      (τ' : Fin Ω' → ℝ) (r' : ℝ),
      IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q' a' p' τ' r' → r' ≤ r

theorem isOptimalTimeSharingP2_def {K Ω : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ)
    (d : Fin K → PlanePos) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) :
    IsOptimalTimeSharingP2 M γ₀ α z Pbar T d q a p τ r =
      (IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r ∧
        ∀ (Ω' : ℕ) (q' : Fin Ω' → PlanePos) (a' p' : Fin Ω' → Fin K → ℝ)
          (τ' : Fin Ω' → ℝ) (r' : ℝ),
          IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q' a' p' τ' r' → r' ≤ r) := by rfl

@[simp, grind =]
theorem isOptimalTimeSharingP2_iff {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    {d : Fin K → PlanePos} {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ} :
    IsOptimalTimeSharingP2 M γ₀ α z Pbar T d q a p τ r ↔
      IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r ∧
        ∀ (Ω' : ℕ) (q' : Fin Ω' → PlanePos) (a' p' : Fin Ω' → Fin K → ℝ)
          (τ' : Fin Ω' → ℝ) (r' : ℝ),
          IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q' a' p' τ' r' → r' ≤ r := by rfl

/-- Scaling hovering durations by `T' / T` preserves `IsFeasibleTimeSharingP2` with identical
rate `r`. -/
theorem isFeasibleTimeSharingP2_scale {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T T' : ℝ}
    (hT : 0 < T) (hT' : 0 < T') {d : Fin K → PlanePos} {q : Fin Ω → PlanePos}
    {a p : Fin Ω → Fin K → ℝ} {τ : Fin Ω → ℝ} {r : ℝ}
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r) :
    IsFeasibleTimeSharingP2 M γ₀ α z Pbar T' d q a p (fun ω ↦ (T' / T) * τ ω) r := by
  rw [isFeasibleTimeSharingP2_def] at hts ⊢
  rcases hts with ⟨hmodes, hτ_nonneg, hτ_sum, hrate, hpow⟩
  have hscale : ∀ (f : Fin Ω → ℝ),
      (1 / T') * ∑ ω : Fin Ω, ((T' / T) * τ ω) * f ω = (1 / T) * ∑ ω : Fin Ω, τ ω * f ω := by
    intro f
    have hmul : ∑ ω : Fin Ω, ((T' / T) * τ ω) * f ω = (T' / T) * ∑ ω : Fin Ω, τ ω * f ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ ↦ by ring
    rw [hmul]
    field_simp [hT.ne', hT'.ne']
  refine ⟨hmodes, fun ω ↦ mul_nonneg (div_nonneg hT'.le hT.le) (hτ_nonneg ω), ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, hτ_sum]
    field_simp [hT.ne']
  · intro k; rw [hscale]; exact hrate k
  · intro k; rw [hscale]; exact hpow k

private def modeBlockList {Ω : ℕ} {α : Type*} (m : Fin Ω → ℕ) (v : Fin Ω → α) : List α :=
  (List.ofFn fun ω : Fin Ω ↦ List.replicate (m ω) (v ω)).flatten

private theorem length_modeBlockList {Ω : ℕ} {α : Type*} (m : Fin Ω → ℕ) (v : Fin Ω → α) :
    (modeBlockList m v).length = ∑ ω : Fin Ω, m ω := by
  rw [modeBlockList, List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.length_replicate, List.sum_ofFn]

private theorem mem_modeBlockList {Ω : ℕ} {α : Type*} (m : Fin Ω → ℕ) (v : Fin Ω → α)
    {x : α} (hx : x ∈ modeBlockList m v) : ∃ ω : Fin Ω, x = v ω := by
  rw [modeBlockList, List.mem_flatten] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_ofFn] at hl
  rcases hl with ⟨ω, rfl⟩
  exact ⟨ω, (List.mem_replicate.mp hxl).2⟩

private theorem sum_map_modeBlockList {Ω : ℕ} {α : Type*} (m : Fin Ω → ℕ) (v : Fin Ω → α)
    (f : α → ℝ) :
    ((modeBlockList m v).map f).sum = ∑ ω : Fin Ω, (m ω : ℝ) * f (v ω) := by
  rw [modeBlockList, List.map_flatten, List.map_ofFn, List.sum_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.map_replicate, List.sum_replicate, nsmul_eq_mul, List.sum_ofFn]

private theorem sum_fin_eq_sum_map {α : Type*} {N : ℕ} (l : List α) (hl : l.length = N)
    (f : α → ℝ) :
    ∑ n : Fin N, f (l[n.val]'(hl ▸ n.isLt)) = (l.map f).sum := by
  subst hl
  have hof : (List.ofFn fun n : Fin l.length ↦ f l[n.val]) = l.map f := by
    conv_rhs => rw [← @List.ofFn_getElem α l]
    rw [List.map_ofFn]
    rfl
  rw [← hof, List.sum_ofFn]

private theorem stationarySlotRate_nonneg {K : ℕ} {M : ℕ} {γ₀ : ℝ} (hγ : 0 ≤ γ₀)
    (α z : ℝ) (d : Fin K → PlanePos) (q : PlanePos) {a p : Fin K → ℝ}
    (hmode : IsValidHoverMode M a p) (k : Fin K) :
    0 ≤ stationarySlotRate M γ₀ α z d q a p k := by
  rw [isValidHoverMode_def] at hmode
  rcases hmode with ⟨haM, habin, hp⟩
  have hKn_le : (numActiveUsers a : ℝ) ≤ (M : ℝ) := by
    rw [← sum_eq_numActiveUsers_of_binary habin]; exact haM
  have hmux_nonneg : 0 ≤ muxGain M (numActiveUsers a) := by
    rw [muxGain_def]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg M
    · linarith
  have ha_nonneg : 0 ≤ a k := by rcases habin k with h0 | h1 <;> linarith
  have hsnr_nonneg : 0 ≤ muxGain M (numActiveUsers a) * p k * γ₀ /
      (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hmux_nonneg (hp k)) hγ) (Real.rpow_nonneg (by positivity) _)
  rw [stationarySlotRate_apply]
  exact mul_nonneg ha_nonneg (Real.logb_nonneg one_lt_two (by linarith))

private def listQ {K N : ℕ} (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)))
    (hl : l.length = N) : Fin N → PlanePos :=
  fun n ↦ (l[n.val]'(hl ▸ n.isLt)).1

private def listA {K N : ℕ} (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)))
    (hl : l.length = N) : Fin K → Fin N → ℝ :=
  fun k n ↦ (l[n.val]'(hl ▸ n.isLt)).2.1 k

private def listP {K N : ℕ} (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ)))
    (hl : l.length = N) : Fin K → Fin N → ℝ :=
  fun k n ↦ (l[n.val]'(hl ▸ n.isLt)).2.2 k

private theorem list_slots_valid {K N M : ℕ}
    (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))) (hl : l.length = N)
    (hmem : ∀ x ∈ l, IsValidHoverMode M x.2.1 x.2.2) :
    (∀ n : Fin N, ∑ k : Fin K, listA l hl k n ≤ (M : ℝ)) ∧
    IsBinarySchedule (listA l hl) ∧
    (∀ k : Fin K, ∀ n : Fin N, 0 ≤ listP l hl k n) := by
  have hslot : ∀ n : Fin N, IsValidHoverMode M (fun k ↦ listA l hl k n) (fun k ↦ listP l hl k n) :=
    fun n ↦ hmem _ (List.getElem_mem _)
  refine ⟨fun n ↦ ?_, ?_, fun k n ↦ ?_⟩
  · have hv := hslot n; rw [isValidHoverMode_def] at hv; exact hv.1
  · rw [isBinarySchedule_def]; intro k n; have hv := hslot n; rw [isValidHoverMode_def] at hv
    exact hv.2.1 k
  · have hv := hslot n; rw [isValidHoverMode_def] at hv; exact hv.2.2 k

private theorem list_sum_approxSlotRate {K N M : ℕ} {γ₀ α z : ℝ} (d : Fin K → PlanePos)
    (zSlot : Fin N → ℝ) (hz : ∀ n : Fin N, zSlot n = z)
    (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))) (hl : l.length = N) (k : Fin K) :
    ∑ n : Fin N, approxSlotRate M γ₀ α d zSlot (listQ l hl) (listA l hl) (listP l hl) k n =
      (l.map fun x ↦ stationarySlotRate M γ₀ α z d x.1 x.2.1 x.2.2 k).sum := by
  have hterm : ∀ n : Fin N,
      approxSlotRate M γ₀ α d zSlot (listQ l hl) (listA l hl) (listP l hl) k n =
        stationarySlotRate M γ₀ α z d (l[n.val]'(hl ▸ n.isLt)).1
          (l[n.val]'(hl ▸ n.isLt)).2.1 (l[n.val]'(hl ▸ n.isLt)).2.2 k := by
    intro n
    simp [approxSlotRate_apply, stationarySlotRate_apply, hz n, listQ, listA, listP]
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n]
  exact sum_fin_eq_sum_map l hl (fun x ↦ stationarySlotRate M γ₀ α z d x.1 x.2.1 x.2.2 k)

private theorem list_sum_power {K N : ℕ}
    (l : List (PlanePos × (Fin K → ℝ) × (Fin K → ℝ))) (hl : l.length = N) (k : Fin K) :
    ∑ n : Fin N, listP l hl k n = (l.map fun x ↦ x.2.2 k).sum :=
  sum_fin_eq_sum_map l hl (fun x ↦ x.2.2 k)

/-- Exact discrete `N`-slot realization of a continuous time-sharing ensemble when every
duration ratio `τ_ω / T` equals an integer fraction `m_ω / N` with `∑ ω, m_ω = N`. -/
theorem timeSharing_realizes_discrete_P2 {K N Ω : ℕ} (cfg : SystemConfig K N)
    {z T : ℝ} (hz : ∀ n : Fin N, cfg.z n = z)
    {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ} {τ : Fin Ω → ℝ} {r : ℝ}
    (hts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T cfg.d q a p τ r)
    {m : Fin Ω → ℕ} (hm_sum : ∑ ω : Fin Ω, m ω = N)
    (hm_ratio : ∀ ω : Fin Ω, τ ω / T = (m ω : ℝ) / (N : ℝ)) :
    ∃ (qDisc : Fin N → PlanePos) (aDisc pDisc : Fin K → Fin N → ℝ),
      IsFeasibleP2 cfg qDisc aDisc pDisc r := by
  let modes := modeBlockList m (fun ω : Fin Ω ↦ (q ω, a ω, p ω))
  have hlen : modes.length = N := by dsimp [modes]; rw [length_modeBlockList, hm_sum]
  rw [isFeasibleTimeSharingP2_def] at hts
  rcases hts with ⟨hmodes, _, _, hrate, hpow⟩
  have hv := list_slots_valid modes hlen fun x hx ↦ by
    rcases mem_modeBlockList m _ hx with ⟨ω, rfl⟩; exact hmodes ω
  have hm_eq : ∀ ω : Fin Ω, (m ω : ℝ) / (N : ℝ) = τ ω / T := fun ω ↦ (hm_ratio ω).symm
  refine ⟨listQ modes hlen, listA modes hlen, listP modes hlen, ?_⟩
  rw [isFeasibleP2_def]
  refine ⟨fun k ↦ ?_, hv.1, hv.2.1, fun k ↦ ?_, hv.2.2⟩
  · rw [approxAvgRate_apply, list_sum_approxSlotRate cfg.d cfg.z hz modes hlen k,
      sum_map_modeBlockList, Finset.mul_sum]
    have hrew : ∑ ω : Fin Ω, (1 / (N : ℝ)) * ((m ω : ℝ) *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k) =
        (1 / T) * ∑ ω : Fin Ω, τ ω *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [show (1 / (N : ℝ)) * ((m ω : ℝ) *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k) =
        ((m ω : ℝ) / (N : ℝ)) *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k by ring, hm_eq ω]
      ring
    rw [hrew]; exact hrate k
  · rw [list_sum_power modes hlen k, sum_map_modeBlockList, Finset.mul_sum]
    have hrew : ∑ ω : Fin Ω, (1 / (N : ℝ)) * ((m ω : ℝ) * p ω k) =
        (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [show (1 / (N : ℝ)) * ((m ω : ℝ) * p ω k) = ((m ω : ℝ) / (N : ℝ)) * p ω k by ring,
        hm_eq ω]
      ring
    rw [hrew]; exact hpow k

/-- Floor-rounding hovering slot counts `m_ω = ⌊N τ_ω / T⌋` (with idle remaining slots) produces a
discrete `N`-slot feasible point of `(P2)` whose rate for every sensor `k` lies within
`(Ω / N) * rMax` of its time-sharing rate. -/
theorem timeSharing_slot_rounding_bound {K N Ω : ℕ} (cfg : SystemConfig K N)
    {z T rMax : ℝ} (hγ : 0 ≤ cfg.γ₀) (hz : ∀ n : Fin N, cfg.z n = z) (hT : 0 < T)
    (hN : Ω ≤ N)
    {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ} {τ : Fin Ω → ℝ} {r : ℝ}
    (hts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T cfg.d q a p τ r)
    (hrMax : ∀ ω : Fin Ω, ∀ k : Fin K,
      stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k ≤ rMax) :
    ∃ (qDisc : Fin N → PlanePos) (aDisc pDisc : Fin K → Fin N → ℝ),
      IsFeasibleP2 cfg qDisc aDisc pDisc (r - ((Ω : ℝ) / (N : ℝ)) * rMax) ∧
      (∀ k : Fin K,
        (1 / T) * ∑ ω : Fin Ω, τ ω *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k -
          ((Ω : ℝ) / (N : ℝ)) * rMax ≤
          approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qDisc aDisc pDisc k) ∧
      (∀ k : Fin K,
        approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qDisc aDisc pDisc k ≤
          (1 / T) * ∑ ω : Fin Ω, τ ω *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k) := by
  rw [isFeasibleTimeSharingP2_def] at hts
  rcases hts with ⟨hmodes, hτ_nonneg, hτ_sum, hrate, hpow⟩
  have hΩ_pos : 0 < Ω := by
    by_contra h0; have hΩ0 : Ω = 0 := by omega
    subst hΩ0; simp at hτ_sum; linarith
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hΩ_pos hN)
  let m : Fin Ω → ℕ := fun ω ↦ Nat.floor ((N : ℝ) * τ ω / T)
  have hm_le : ∀ ω : Fin Ω, (m ω : ℝ) ≤ (N : ℝ) * τ ω / T := fun ω ↦
    Nat.floor_le (div_nonneg (mul_nonneg hN_real.le (hτ_nonneg ω)) hT.le)
  have hm_lt : ∀ ω : Fin Ω, (N : ℝ) * τ ω / T - 1 < (m ω : ℝ) := fun ω ↦ by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) * τ ω / T); dsimp [m]; linarith
  have hm_sum_le : ∑ ω : Fin Ω, m ω ≤ N := by
    have hreal : (∑ ω : Fin Ω, (m ω : ℝ)) ≤ (N : ℝ) := calc
      ∑ ω : Fin Ω, (m ω : ℝ) ≤ ∑ ω : Fin Ω, (N : ℝ) * τ ω / T :=
        Finset.sum_le_sum fun ω _ ↦ hm_le ω
      _ = ((N : ℝ) / T) * ∑ ω : Fin Ω, τ ω := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ ↦ by ring
      _ = (N : ℝ) := by rw [hτ_sum]; field_simp [hT.ne']
    exact_mod_cast hreal
  let idle : ℕ := N - ∑ ω : Fin Ω, m ω
  let modes := modeBlockList m (fun ω : Fin Ω ↦ (q ω, a ω, p ω)) ++
    List.replicate idle ((0 : PlanePos), (fun _ : Fin K ↦ (0 : ℝ)), (fun _ : Fin K ↦ (0 : ℝ)))
  have hlen : modes.length = N := by
    dsimp [modes]; rw [List.length_append, length_modeBlockList, List.length_replicate]; omega
  have hidle : IsValidHoverMode cfg.M (fun _ : Fin K ↦ (0 : ℝ)) (fun _ : Fin K ↦ (0 : ℝ)) := by
    rw [isValidHoverMode_def]; exact ⟨by simp, fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩
  have hv := list_slots_valid modes hlen fun x hx ↦ by
    rcases List.mem_append.mp hx with h1 | h2
    · rcases mem_modeBlockList m _ h1 with ⟨ω, rfl⟩; exact hmodes ω
    · rw [(List.mem_replicate.mp h2).2]; exact hidle
  have hrate_sum : ∀ k : Fin K,
      ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z
          (listQ modes hlen) (listA modes hlen) (listP modes hlen) k n =
        ∑ ω : Fin Ω, (m ω : ℝ) *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k := fun k ↦ by
    rw [list_sum_approxSlotRate cfg.d cfg.z hz modes hlen k]
    simp [modes, List.map_append, List.sum_append, sum_map_modeBlockList]
  have hpow_sum : ∀ k : Fin K, ∑ n : Fin N, listP modes hlen k n = ∑ ω : Fin Ω, (m ω : ℝ) * p ω k :=
    fun k ↦ by
      rw [list_sum_power modes hlen k]
      simp [modes, List.map_append, List.sum_append, sum_map_modeBlockList]
  have hcoeff : ∀ ω : Fin Ω, (1 / (N : ℝ)) * (m ω : ℝ) ≤ (1 / T) * τ ω := fun ω ↦ by
    have := mul_le_mul_of_nonneg_left (hm_le ω) (div_nonneg zero_le_one hN_real.le)
    have heq : (1 / (N : ℝ)) * ((N : ℝ) * τ ω / T) = (1 / T) * τ ω := by field_simp [hN_real.ne']
    linarith
  have hlower : ∀ k : Fin K,
      (1 / T) * ∑ ω : Fin Ω, τ ω *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k -
        ((Ω : ℝ) / (N : ℝ)) * rMax ≤
        approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z
          (listQ modes hlen) (listA modes hlen) (listP modes hlen) k := fun k ↦ by
    rw [approxAvgRate_apply, hrate_sum k]
    have hdiff :
        (1 / T) * ∑ ω : Fin Ω, τ ω *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k -
          (1 / (N : ℝ)) * ∑ ω : Fin Ω, (m ω : ℝ) *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k =
          (1 / (N : ℝ)) * ∑ ω : Fin Ω, ((N : ℝ) * τ ω / T - (m ω : ℝ)) *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      field_simp [hT.ne', hN_real.ne']
    have hterm_le : ∀ ω : Fin Ω,
        ((N : ℝ) * τ ω / T - (m ω : ℝ)) *
            stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k ≤ rMax := fun ω ↦ by
      have hS_nn := stationarySlotRate_nonneg hγ cfg.α z cfg.d (q ω) (hmodes ω) k
      have h1 := mul_le_mul_of_nonneg_right (by linarith [hm_lt ω] :
        (N : ℝ) * τ ω / T - (m ω : ℝ) ≤ 1) hS_nn
      linarith [hrMax ω k]
    have hsum_le : ∑ ω : Fin Ω, ((N : ℝ) * τ ω / T - (m ω : ℝ)) *
        stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k ≤ (Ω : ℝ) * rMax :=
      le_trans (Finset.sum_le_sum fun ω _ ↦ hterm_le ω) (by simp)
    have h2 := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hN_real.le)
    linarith [show (1 / (N : ℝ)) * ((Ω : ℝ) * rMax) = ((Ω : ℝ) / (N : ℝ)) * rMax by ring]
  have hupper : ∀ k : Fin K,
      approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z
          (listQ modes hlen) (listA modes hlen) (listP modes hlen) k ≤
        (1 / T) * ∑ ω : Fin Ω, τ ω *
          stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k := fun k ↦ by
    rw [approxAvgRate_apply, hrate_sum k, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have hS_nn := stationarySlotRate_nonneg hγ cfg.α z cfg.d (q ω) (hmodes ω) k
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcoeff ω) hS_nn |>.trans (by rw [mul_assoc])
  refine ⟨listQ modes hlen, listA modes hlen, listP modes hlen, ?_, hlower, hupper⟩
  rw [isFeasibleP2_def]
  refine ⟨fun k ↦ by linarith [hrate k, hlower k], hv.1, hv.2.1, fun k ↦ ?_, hv.2.2⟩
  rw [hpow_sum k]
  refine le_trans ?_ (hpow k)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hp_nn : 0 ≤ p ω k := by have h := hmodes ω; rw [isValidHoverMode_def] at h; exact h.2.2 k
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcoeff ω) hp_nn |>.trans (by rw [mul_assoc])

private noncomputable def maxSlotRate {K Ω : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin Ω × Fin K)).Nonempty then
    (Finset.univ : Finset (Fin Ω × Fin K)).sup' h
      fun ⟨ω, k⟩ ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k
  else 0

private theorem maxSlotRate_nonneg {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    (hγ : 0 ≤ γ₀) (d : Fin K → PlanePos) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ)
    (τ : Fin Ω → ℝ) (r : ℝ) (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r) :
    0 ≤ maxSlotRate M γ₀ α z d q a p := by
  by_cases hS : (Finset.univ : Finset (Fin Ω × Fin K)).Nonempty
  · rw [maxSlotRate, dite_eq_left hS]
    rcases hS with ⟨⟨ω₀, k₀⟩, hmem⟩
    rw [isFeasibleTimeSharingP2_def] at hts
    exact le_trans (stationarySlotRate_nonneg hγ α z d (q ω₀) (hts.1 ω₀) k₀)
      (Finset.le_sup' (fun ⟨ω, k⟩ ↦ stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) hmem)
  · rw [maxSlotRate, dite_eq_right hS]

private theorem le_maxSlotRate {K Ω : ℕ} (M : ℕ) (γ₀ α z : ℝ) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (ω : Fin Ω) (k : Fin K) :
    stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k ≤ maxSlotRate M γ₀ α z d q a p := by
  have hS : (Finset.univ : Finset (Fin Ω × Fin K)).Nonempty := ⟨(ω, k), Finset.mem_univ _⟩
  rw [maxSlotRate, dite_eq_left hS]
  exact Finset.le_sup' (fun ⟨ω', k'⟩ ↦ stationarySlotRate M γ₀ α z d (q ω') (a ω') (p ω') k')
    (Finset.mem_univ (ω, k))

/-- Asymptotic exactness of slot rounding as `N → ∞`: for any `ε > 0`, sufficiently fine
slot discretizations achieve rate at least `r - ε` in discrete `(P2)`. -/
theorem timeSharing_slot_rounding_asymptotic {K Ω : ℕ} (M : ℕ) {γ₀ α z Pbar T : ℝ}
    (hγ : 0 ≤ γ₀) (hT : 0 < T) (d : Fin K → PlanePos)
    (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ) (r : ℝ)
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (cfg : SystemConfig K N),
      cfg.M = M → cfg.γ₀ = γ₀ → cfg.α = α → cfg.Pbar = Pbar → cfg.d = d →
      (∀ n : Fin N, cfg.z n = z) →
      ∃ (qDisc : Fin N → PlanePos) (aDisc pDisc : Fin K → Fin N → ℝ),
        IsFeasibleP2 cfg qDisc aDisc pDisc (r - ε) := by
  let rMax := maxSlotRate M γ₀ α z d q a p
  have hrMax_nn := maxSlotRate_nonneg hγ d q a p τ r hts
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((Ω : ℝ) * rMax / ε)
  refine ⟨max Ω (max 1 N₁), fun N hN cfg hM hγeq hαeq hPeq hdeq hz ↦ ?_⟩
  have hΩN : Ω ≤ N := le_trans (le_max_left _ _) hN
  have h1N : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN₁_le : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr h1N
  have hcfg_ts : IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z cfg.Pbar T cfg.d q a p τ r := by
    simpa only [hM, hγeq, hαeq, hPeq, hdeq] using hts
  have hrMax' : ∀ ω : Fin Ω, ∀ k : Fin K,
      stationarySlotRate cfg.M cfg.γ₀ cfg.α z cfg.d (q ω) (a ω) (p ω) k ≤ rMax := fun ω k ↦ by
    simpa only [hM, hγeq, hαeq, hdeq] using le_maxSlotRate M γ₀ α z d q a p ω k
  obtain ⟨qDisc, aDisc, pDisc, hfeas, _, _⟩ :=
    timeSharing_slot_rounding_bound cfg (hγeq ▸ hγ) hz hT hΩN hcfg_ts hrMax'
  have herr : ((Ω : ℝ) / (N : ℝ)) * rMax ≤ ε := by
    have hlt : (Ω : ℝ) * rMax / ε < (N : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hN₁_le)
    have h1 : (Ω : ℝ) * rMax < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    have h2 : (Ω : ℝ) * rMax / (N : ℝ) < ε := (div_lt_iff₀ hN_pos).mpr (by linarith)
    linarith [show ((Ω : ℝ) / (N : ℝ)) * rMax = (Ω : ℝ) * rMax / (N : ℝ) by ring]
  refine ⟨qDisc, aDisc, pDisc, ?_⟩
  rw [isFeasibleP2_def] at hfeas ⊢
  rcases hfeas with ⟨hr, hM', hbin, hp', hpn⟩
  exact ⟨fun k ↦ by linarith [hr k], hM', hbin, hp', hpn⟩

/-- Finite-slot duality gap witness: for `N = 1` slot, `K = 2` sensors, and `M = 1` antenna,
discrete `(P2)` has optimal max-min rate `0`, whereas 50%/50% continuous time-sharing achieves a
strictly positive max-min rate. -/
theorem discrete_P2_duality_gap_counterexample :
    ∃ (cfg : SystemConfig 2 1) (z₀ T : ℝ),
      (∀ n : Fin 1, cfg.z n = z₀) ∧
      0 < T ∧
      (∀ q a p r, IsFeasibleP2 cfg q a p r → r ≤ 0) ∧
      IsOptimalP2 cfg (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 ∧
      ∃ (qTS : Fin 2 → PlanePos) (aTS pTS : Fin 2 → Fin 2 → ℝ) (τ : Fin 2 → ℝ) (rTS : ℝ),
        0 < rTS ∧
        IsFeasibleTimeSharingP2 cfg.M cfg.γ₀ cfg.α z₀ cfg.Pbar T cfg.d qTS aTS pTS τ rTS := by
  let d0 : PlanePos := WithLp.toLp 2 ![0, 0]
  let d1 : PlanePos := WithLp.toLp 2 ![10, 0]
  let cfg : SystemConfig 2 1 := {
    M := 1, γ₀ := 1, α := 2, Pbar := 1, d := ![d0, d1], z := fun _ ↦ 1
  }
  have hle0 : ∀ q a p r, IsFeasibleP2 cfg q a p r → r ≤ 0 := by
    intro q a p r hfeas
    rw [isFeasibleP2_def] at hfeas; rcases hfeas with ⟨hrate, haM, habin, _, _⟩
    rw [isBinarySchedule_def] at habin
    have hsum := haM 0; rw [Fin.sum_univ_two] at hsum
    have hM1 : (cfg.M : ℝ) = 1 := by norm_num [cfg]
    rw [hM1] at hsum
    rcases habin 0 0 with ha0 | ha0 <;> rcases habin 1 0 with ha1 | ha1
    · have h0 := hrate 0
      rw [approxAvgRate_apply, Fin.sum_univ_one, approxSlotRate_apply, ha0,
        zero_mul, mul_zero] at h0
      exact h0
    · have h0 := hrate 0
      rw [approxAvgRate_apply, Fin.sum_univ_one, approxSlotRate_apply, ha0,
        zero_mul, mul_zero] at h0
      exact h0
    · have h1 := hrate 1
      rw [approxAvgRate_apply, Fin.sum_univ_one, approxSlotRate_apply, ha1,
        zero_mul, mul_zero] at h1
      exact h1
    · linarith
  have hopt0 : IsOptimalP2 cfg (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 := by
    rw [isOptimalP2_def]; refine ⟨?_, hle0⟩
    rw [isFeasibleP2_def]
    refine ⟨fun _ ↦ by simp, fun _ ↦ by simp [cfg], ?_, fun _ ↦ by simp [cfg], fun _ _ ↦ le_rfl⟩
    rw [isBinarySchedule_def]; exact fun _ _ ↦ Or.inl rfl
  let qTS : Fin 2 → PlanePos := ![d0, d1]
  let aTS : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
  let pTS : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
  let τ : Fin 2 → ℝ := ![1, 1]
  let rTS : ℝ := (1 / 2) * Real.logb 2 2
  refine ⟨cfg, 1, 2, fun _ ↦ rfl, by norm_num, hle0, hopt0, qTS, aTS, pTS, τ, rTS, ?_, ?_⟩
  · dsimp [rTS]; rw [Real.logb_self_eq_one one_lt_two]; norm_num
  · rw [isFeasibleTimeSharingP2_def]; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ω; rw [isValidHoverMode_def]
      fin_cases ω <;> refine ⟨by simp [aTS, cfg], fun k ↦ by fin_cases k <;> simp [aTS],
        fun k ↦ by fin_cases k <;> simp [pTS]⟩
    · intro ω; fin_cases ω <;> simp [τ]
    · simp [τ]; norm_num
    · have hact0 : activeUsers (![1, 0] : Fin 2 → ℝ) = {0} := by ext j; fin_cases j <;> simp
      have hact1 : activeUsers (![0, 1] : Fin 2 → ℝ) = {1} := by ext j; fin_cases j <;> simp
      intro k
      fin_cases k <;>
        simp [Fin.sum_univ_two, τ, qTS, aTS, pTS, cfg, hact0, hact1, rTS] <;>
        norm_num
    · intro k; fin_cases k <;> simp [Fin.sum_univ_two, τ, pTS, cfg] <;> norm_num

/-! ### 2. Strong Duality and Saddle-Point Optimality for Time-Sharing `(P2)` -/

/-- Single-slot Lagrangian `∑ k, λ_k r_k(q, a, p) + ∑ k, μ_k (P̄ - p_k)` for stationary
time-sharing modes at `(λ, μ)`. -/
noncomputable def slotLagrangian {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ)
    (d : Fin K → PlanePos) (q : PlanePos) (a p lam mu : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, lam k * stationarySlotRate M γ₀ α z d q a p k) +
    ∑ k : Fin K, mu k * (Pbar - p k)

theorem slotLagrangian_def {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ)
    (d : Fin K → PlanePos) (q : PlanePos) (a p lam mu : Fin K → ℝ) :
    slotLagrangian M γ₀ α z Pbar d q a p lam mu =
      (∑ k : Fin K, lam k * stationarySlotRate M γ₀ α z d q a p k) +
        ∑ k : Fin K, mu k * (Pbar - p k) := by rfl

@[simp, grind =]
theorem slotLagrangian_apply {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ)
    (d : Fin K → PlanePos) (q : PlanePos) (a p lam mu : Fin K → ℝ) :
    slotLagrangian M γ₀ α z Pbar d q a p lam mu =
      (∑ k : Fin K, lam k * stationarySlotRate M γ₀ α z d q a p k) +
        ∑ k : Fin K, mu k * (Pbar - p k) := by rfl

/-- Set of achievable single-slot Lagrangian values over all valid hovering modes. -/
def slotDualSet {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ) (d : Fin K → PlanePos)
    (lam mu : Fin K → ℝ) : Set ℝ :=
  {v : ℝ | ∃ (q : PlanePos) (a p : Fin K → ℝ),
    IsValidHoverMode M a p ∧ v = slotLagrangian M γ₀ α z Pbar d q a p lam mu}

theorem slotDualSet_def {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ) (d : Fin K → PlanePos)
    (lam mu : Fin K → ℝ) :
    slotDualSet M γ₀ α z Pbar d lam mu =
      {v : ℝ | ∃ (q : PlanePos) (a p : Fin K → ℝ),
        IsValidHoverMode M a p ∧ v = slotLagrangian M γ₀ α z Pbar d q a p lam mu} := by rfl

/-- The set of single-slot dual values `slotDualSet` is always nonempty (witnessed by idling). -/
theorem slotDualSet_nonempty {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ) (d : Fin K → PlanePos)
    (lam mu : Fin K → ℝ) :
    (slotDualSet M γ₀ α z Pbar d lam mu).Nonempty := by
  refine ⟨slotLagrangian M γ₀ α z Pbar d 0 (fun _ ↦ 0) (fun _ ↦ 0) lam mu,
    0, fun _ ↦ 0, fun _ ↦ 0, ?_, rfl⟩
  rw [isValidHoverMode_def]
  exact ⟨by simp, fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩

/-- Stationary single-slot Lagrange dual upper bound `sup {slotLagrangian(q, a, p; λ, μ)}`. -/
noncomputable def slotDualBound {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ) (d : Fin K → PlanePos)
    (lam mu : Fin K → ℝ) : ℝ :=
  sSup (slotDualSet M γ₀ α z Pbar d lam mu)

theorem slotDualBound_def {K : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ) (d : Fin K → PlanePos)
    (lam mu : Fin K → ℝ) :
    slotDualBound M γ₀ α z Pbar d lam mu = sSup (slotDualSet M γ₀ α z Pbar d lam mu) := by rfl

private theorem muxGain_le_of_valid {K M : ℕ} {a p : Fin K → ℝ}
    (hv : IsValidHoverMode M a p) :
    0 ≤ muxGain M (numActiveUsers a) ∧ muxGain M (numActiveUsers a) ≤ (M : ℝ) := by
  rw [isValidHoverMode_def] at hv
  have hKn : (numActiveUsers a : ℝ) ≤ (M : ℝ) := by
    rw [← sum_eq_numActiveUsers_of_binary hv.2.1]; exact hv.1
  rw [muxGain_def]
  split_ifs
  · exact ⟨le_rfl, Nat.cast_nonneg M⟩
  · exact ⟨Nat.cast_nonneg M, le_rfl⟩
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (numActiveUsers a)]

private theorem log_one_add_mul_sub_bound {C μ p : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hp : 0 ≤ p) :
    Real.log (1 + C * p) - μ * p ≤
      if C = 0 then 0 else max 0 (μ / C - 1 - Real.log (μ / C)) := by
  split_ifs with hC0
  · simp only [hC0, zero_mul, add_zero, Real.log_one, zero_sub, neg_nonpos]
    exact mul_nonneg hμ.le hp
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have h1Cp : 0 < 1 + C * p := by positivity
    have hy : 0 < (μ / C) * (1 + C * p) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_mul (by positivity) h1Cp.ne'] at hlog
    have hmul : (μ / C) * (1 + C * p) = μ / C + μ * p := by field_simp
    linarith [le_max_right (0 : ℝ) (μ / C - 1 - Real.log (μ / C))]

/-- Boundedness above of `slotDualSet` under nonnegative physical parameters, nonzero altitude,
and strictly positive power multipliers whenever `λ_k > 0`. -/
theorem slotDualSet_bddAbove {K : ℕ} (M : ℕ) {γ₀ α z Pbar : ℝ}
    (hγ : 0 ≤ γ₀) (hα : 0 ≤ α) (hz : z ≠ 0) (d : Fin K → PlanePos)
    {lam mu : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k) (hmu : ∀ k : Fin K, 0 ≤ mu k)
    (hpos : ∀ k : Fin K, 0 < lam k → 0 < mu k) :
    BddAbove (slotDualSet M γ₀ α z Pbar d lam mu) := by
  let denomLB : ℝ := (z ^ 2) ^ (α / 2)
  have hdenom_pos : 0 < denomLB := Real.rpow_pos_of_pos (sq_pos_of_ne_zero hz) _
  let C : ℝ := max 1 ((M : ℝ) * γ₀ / denomLB)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let termBound : Fin K → ℝ := fun k ↦
    if lam k = 0 then mu k * Pbar
    else
      let c := lam k / Real.log 2
      mu k * Pbar + c * max 0 ((mu k / c) / C - 1 - Real.log ((mu k / c) / C))
  refine ⟨∑ k : Fin K, termBound k, ?_⟩
  rintro v ⟨q, a, p, hv, rfl⟩
  rw [slotLagrangian_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hmux := muxGain_le_of_valid hv
  rw [isValidHoverMode_def] at hv
  rcases hv with ⟨_, habin, hp⟩
  have ha_le1 : a k ≤ 1 := by rcases habin k with h0 | h1 <;> linarith
  have hdenom_le : denomLB ≤ (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg ‖q - d k‖]) (by positivity)
  have hnum_nn : 0 ≤ (M : ℝ) * γ₀ * p k :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hγ) (hp k)
  have hnum_le : muxGain M (numActiveUsers a) * p k * γ₀ ≤ (M : ℝ) * γ₀ * p k := by
    have h1 := mul_le_mul_of_nonneg_right hmux.2 (mul_nonneg (hp k) hγ)
    linarith [show (M : ℝ) * (p k * γ₀) = (M : ℝ) * γ₀ * p k by ring]
  have hsnr_le :
      muxGain M (numActiveUsers a) * p k * γ₀ / (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) ≤ C * p k :=
    calc
      muxGain M (numActiveUsers a) * p k * γ₀ / (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2)
          ≤ (M : ℝ) * γ₀ * p k / (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) :=
            div_le_div_of_nonneg_right hnum_le (le_trans hdenom_pos.le hdenom_le)
      _ ≤ (M : ℝ) * γ₀ * p k / denomLB := div_le_div_of_nonneg_left hnum_nn hdenom_pos hdenom_le
      _ = ((M : ℝ) * γ₀ / denomLB) * p k := by ring
      _ ≤ C * p k := mul_le_mul_of_nonneg_right (le_max_right 1 _) (hp k)
  have hsnr_nn : 0 ≤ muxGain M (numActiveUsers a) * p k * γ₀ /
      (z ^ 2 + ‖q - d k‖ ^ 2) ^ (α / 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hmux.1 (hp k)) hγ) (le_trans hdenom_pos.le hdenom_le)
  have hlog_le : stationarySlotRate M γ₀ α z d q a p k ≤ Real.log (1 + C * p k) / Real.log 2 := by
    rw [stationarySlotRate_apply, Real.logb]
    have hmono := Real.log_le_log (by linarith) (by linarith : 1 + _ ≤ 1 + C * p k)
    exact (mul_le_mul ha_le1 (div_le_div_of_nonneg_right hmono (Real.log_pos one_lt_two).le)
      (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos one_lt_two).le) zero_le_one).trans
      (one_mul _).le
  dsimp [termBound]
  by_cases hlam0 : lam k = 0
  · simp only [hlam0, ite_true, zero_mul, zero_add]
    have h1 : 0 ≤ mu k * p k := mul_nonneg (hmu k) (hp k)
    linarith [show mu k * (Pbar - p k) = mu k * Pbar - mu k * p k by ring]
  · simp only [hlam0, ite_false]
    have hlam_pos : 0 < lam k := lt_of_le_of_ne (hlam k) (Ne.symm hlam0)
    have hmu_pos : 0 < mu k := hpos k hlam_pos
    let c := lam k / Real.log 2
    have hc_pos : 0 < c := div_pos hlam_pos (Real.log_pos one_lt_two)
    have hsub := log_one_add_mul_sub_bound hC_pos.le (div_pos hmu_pos hc_pos) (hp k)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hC_pos.ne'] at hsub
    have h1 : lam k * stationarySlotRate M γ₀ α z d q a p k - mu k * p k ≤
        c * (Real.log (1 + C * p k) - (mu k / c) * p k) := by
      have hlam_rate : lam k * stationarySlotRate M γ₀ α z d q a p k ≤
          c * Real.log (1 + C * p k) := by
        have heq : lam k * (Real.log (1 + C * p k) / Real.log 2) = c * Real.log (1 + C * p k) := by
          dsimp [c]; ring
        linarith [mul_le_mul_of_nonneg_left hlog_le hlam_pos.le]
      have hmu_eq : c * ((mu k / c) * p k) = mu k * p k := by field_simp [hc_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left hsub hc_pos.le
    dsimp only [c] at h1 h2
    linarith [show mu k * (Pbar - p k) = mu k * Pbar - mu k * p k by ring]

private theorem timeSharing_lagrangian_identity {K Ω : ℕ} (M : ℕ) (γ₀ α z Pbar : ℝ) {T : ℝ}
    (hT : 0 < T) (d : Fin K → PlanePos) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ)
    {τ : Fin Ω → ℝ} (hτ_sum : ∑ ω : Fin Ω, τ ω = T) (lam mu : Fin K → ℝ) :
    (∑ k : Fin K, lam k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
        stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)) +
      (∑ k : Fin K, mu k * (Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k)) =
      (1 / T) * ∑ ω : Fin Ω, τ ω *
        slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lam mu := by
  have h1 :
      (∑ k : Fin K, lam k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
          stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)) =
        (1 / T) * ∑ ω : Fin Ω, τ ω *
          ∑ k : Fin K, lam k * stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      (∑ k : Fin K, mu k * (Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k)) =
        (1 / T) * ∑ ω : Fin Ω, τ ω * ∑ k : Fin K, mu k * (Pbar - p ω k) := by
    have hPbar : ∀ k : Fin K, Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k =
        (1 / T) * ∑ ω : Fin Ω, τ ω * (Pbar - p ω k) := fun k ↦ by
      calc
        Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k
            = (1 / T) * (T * Pbar - ∑ ω : Fin Ω, τ ω * p ω k) := by field_simp [hT.ne']
        _ = (1 / T) * ((∑ ω : Fin Ω, τ ω) * Pbar - ∑ ω : Fin Ω, τ ω * p ω k) := by rw [hτ_sum]
        _ = (1 / T) * ∑ ω : Fin Ω, τ ω * (Pbar - p ω k) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by ring
    simp_rw [hPbar, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg ((1 / T) * ·)
    (Finset.sum_congr rfl fun ω _ ↦ by rw [slotLagrangian_apply, mul_add])

/-- Weak duality for continuous time-sharing `(P2)` assuming boundedness of `slotDualSet`. -/
theorem timeSharing_weak_duality_of_bddAbove {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    (hT : 0 < T) {d : Fin K → PlanePos} {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ}
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r)
    {lam mu : Fin K → ℝ} (hsum : ∑ k : Fin K, lam k = 1)
    (hlam : ∀ k : Fin K, 0 ≤ lam k) (hmu : ∀ k : Fin K, 0 ≤ mu k)
    (hbdd : BddAbove (slotDualSet M γ₀ α z Pbar d lam mu)) :
    r ≤ slotDualBound M γ₀ α z Pbar d lam mu := by
  rw [isFeasibleTimeSharingP2_def] at hts
  rcases hts with ⟨hmodes, hτ_nonneg, hτ_sum, hrate, hpow⟩
  have hrate_sum : r ≤ ∑ k : Fin K, lam k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
      stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) := by
    calc
      r = (∑ k : Fin K, lam k) * r := by rw [hsum, one_mul]
      _ = ∑ k : Fin K, lam k * r := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin K, lam k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
            stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrate k) (hlam k)
  have hpow_sum : 0 ≤ ∑ k : Fin K, mu k * (Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hmu k) (sub_nonneg.mpr (hpow k))
  have hid := timeSharing_lagrangian_identity M γ₀ α z Pbar hT d q a p hτ_sum lam mu
  have hslot_le :
      (1 / T) * ∑ ω : Fin Ω, τ ω * slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lam mu ≤
        slotDualBound M γ₀ α z Pbar d lam mu := by
    have hω_le : ∀ ω : Fin Ω,
        slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lam mu ≤
          slotDualBound M γ₀ α z Pbar d lam mu := fun ω ↦
      le_csSup hbdd ⟨q ω, a ω, p ω, hmodes ω, rfl⟩
    calc
      (1 / T) * ∑ ω : Fin Ω, τ ω * slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lam mu
          ≤ (1 / T) * ∑ ω : Fin Ω, τ ω * slotDualBound M γ₀ α z Pbar d lam mu :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hω_le ω) (hτ_nonneg ω))
              (div_nonneg zero_le_one hT.le)
      _ = slotDualBound M γ₀ α z Pbar d lam mu := by
            rw [← Finset.sum_mul, hτ_sum]; field_simp [hT.ne']
  linarith

/-- Weak duality for continuous time-sharing `(P2)` under physical parameter hypotheses. -/
theorem timeSharing_weak_duality {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    (hγ : 0 ≤ γ₀) (hα : 0 ≤ α) (hz : z ≠ 0) (hT : 0 < T)
    {d : Fin K → PlanePos} {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ}
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r)
    {lam mu : Fin K → ℝ} (hsum : ∑ k : Fin K, lam k = 1)
    (hlam : ∀ k : Fin K, 0 ≤ lam k) (hmu : ∀ k : Fin K, 0 ≤ mu k)
    (hpos : ∀ k : Fin K, 0 < lam k → 0 < mu k) :
    r ≤ slotDualBound M γ₀ α z Pbar d lam mu :=
  timeSharing_weak_duality_of_bddAbove hT hts hsum hlam hmu
    (slotDualSet_bddAbove M hγ hα hz d hlam hmu hpos)

/-- Zero duality gap and global optimality from KKT saddle-point conditions: if `(q, a, p, τ, r)`
is time-sharing feasible, `(λ*, μ*)` is dual feasible, every active mode (`τ_ω > 0`) maximizes the
single-slot Lagrangian, and complementary slackness holds for rate and power, then `r` equals
`slotDualBound` and the ensemble is globally optimal for time-sharing `(P2)`. -/
theorem timeSharing_optimal_of_saddle {K Ω : ℕ} {M : ℕ} {γ₀ α z Pbar T : ℝ}
    (hT : 0 < T) {d : Fin K → PlanePos} {q : Fin Ω → PlanePos} {a p : Fin Ω → Fin K → ℝ}
    {τ : Fin Ω → ℝ} {r : ℝ}
    (hts : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r)
    {lamStar muStar : Fin K → ℝ} (hsum : ∑ k : Fin K, lamStar k = 1)
    (hlam : ∀ k : Fin K, 0 ≤ lamStar k) (hmu : ∀ k : Fin K, 0 ≤ muStar k)
    (hmax : ∀ ω : Fin Ω, 0 < τ ω → ∀ (q₀ : PlanePos) (a₀ p₀ : Fin K → ℝ),
      IsValidHoverMode M a₀ p₀ →
      slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lamStar muStar ≤
        slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lamStar muStar)
    (hcs_rate : ∀ k : Fin K,
      lamStar k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
        stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k - r) = 0)
    (hcs_pow : ∀ k : Fin K,
      muStar k * (Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k) = 0) :
    r = slotDualBound M γ₀ α z Pbar d lamStar muStar ∧
      IsOptimalTimeSharingP2 M γ₀ α z Pbar T d q a p τ r := by
  have hts_copy := hts
  rw [isFeasibleTimeSharingP2_def] at hts_copy
  rcases hts_copy with ⟨hmodes, hτ_nonneg, hτ_sum, _, _⟩
  have hex_pos : ∃ ω₀ : Fin Ω, 0 < τ ω₀ := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ ω : Fin Ω, τ ω = 0 :=
      Finset.sum_eq_zero fun ω _ ↦ le_antisymm (hnone ω) (hτ_nonneg ω)
    linarith
  obtain ⟨ω₀, hω₀⟩ := hex_pos
  have hbdd : BddAbove (slotDualSet M γ₀ α z Pbar d lamStar muStar) := by
    refine ⟨slotLagrangian M γ₀ α z Pbar d (q ω₀) (a ω₀) (p ω₀) lamStar muStar, ?_⟩
    rintro v ⟨q₀, a₀, p₀, hv₀, rfl⟩
    exact hmax ω₀ hω₀ q₀ a₀ p₀ hv₀
  have hactive_eq : ∀ ω : Fin Ω, 0 < τ ω →
      slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lamStar muStar =
        slotDualBound M γ₀ α z Pbar d lamStar muStar := by
    intro ω hω
    apply le_antisymm (le_csSup hbdd ⟨q ω, a ω, p ω, hmodes ω, rfl⟩)
    exact csSup_le (slotDualSet_nonempty M γ₀ α z Pbar d lamStar muStar)
      (by rintro v ⟨q₀, a₀, p₀, hv₀, rfl⟩; exact hmax ω hω q₀ a₀ p₀ hv₀)
  have hr_eq : r = slotDualBound M γ₀ α z Pbar d lamStar muStar := by
    have hrate_eq :
        (∑ k : Fin K, lamStar k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
          stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)) = r := by
      have hsub0 :
          (∑ k : Fin K, lamStar k * ((1 / T) * ∑ ω : Fin Ω, τ ω *
            stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k)) -
          (∑ k : Fin K, lamStar k * r) = 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [← mul_sub]; exact hcs_rate k
      have hsum_r : ∑ k : Fin K, lamStar k * r = r := by rw [← Finset.sum_mul, hsum, one_mul]
      linarith
    have hpow_eq :
        (∑ k : Fin K, muStar k * (Pbar - (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ hcs_pow k
    have hid := timeSharing_lagrangian_identity M γ₀ α z Pbar hT d q a p hτ_sum lamStar muStar
    have hsum_ω :
        ∑ ω : Fin Ω, τ ω * slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lamStar muStar =
          T * slotDualBound M γ₀ α z Pbar d lamStar muStar := by
      calc
        ∑ ω : Fin Ω, τ ω * slotLagrangian M γ₀ α z Pbar d (q ω) (a ω) (p ω) lamStar muStar
            = ∑ ω : Fin Ω, τ ω * slotDualBound M γ₀ α z Pbar d lamStar muStar := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rcases lt_or_ge 0 (τ ω) with hpos | hle
              · rw [hactive_eq ω hpos]
              · have h0 : τ ω = 0 := le_antisymm hle (hτ_nonneg ω); simp [h0]
        _ = (∑ ω : Fin Ω, τ ω) * slotDualBound M γ₀ α z Pbar d lamStar muStar :=
              (Finset.sum_mul _ _ _).symm
        _ = T * slotDualBound M γ₀ α z Pbar d lamStar muStar := by rw [hτ_sum]
    rw [hrate_eq, hpow_eq, add_zero, hsum_ω] at hid
    calc
      r = (1 / T) * (T * slotDualBound M γ₀ α z Pbar d lamStar muStar) := hid
      _ = slotDualBound M γ₀ α z Pbar d lamStar muStar := by field_simp [hT.ne']
  refine ⟨hr_eq, hts, fun Ω' q' a' p' τ' r' hts' ↦ ?_⟩
  linarith [timeSharing_weak_duality_of_bddAbove hT hts' hsum hlam hmu hbdd]

/-! ### 3. General Continuous Time-Sharing `(P2)` Strong Duality Existence (Yu–Lui + Slater) -/

/-- Set of achievable minimum average rates `r` over all finite continuous time-sharing ensembles
for `(P2)` at constant altitude `z` (Section III, line 406). -/
def timeSharingAchievableRates {K : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ)
    (d : Fin K → PlanePos) : Set ℝ :=
  {r : ℝ | ∃ (Ω : ℕ) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ),
    IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r}

theorem timeSharingAchievableRates_def {K : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ)
    (d : Fin K → PlanePos) :
    timeSharingAchievableRates M γ₀ α z Pbar T d =
      {r : ℝ | ∃ (Ω : ℕ) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ),
        IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r} := by rfl

/-- Optimal max-min rate `r*` of the continuous time-sharing relaxation of `(P2)`. -/
noncomputable def timeSharingOptVal {K : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ)
    (d : Fin K → PlanePos) : ℝ :=
  sSup (timeSharingAchievableRates M γ₀ α z Pbar T d)

theorem timeSharingOptVal_def {K : ℕ} (M : ℕ) (γ₀ α z Pbar T : ℝ)
    (d : Fin K → PlanePos) :
    timeSharingOptVal M γ₀ α z Pbar T d =
      sSup (timeSharingAchievableRates M γ₀ α z Pbar T d) := by rfl

/-- Nonemptiness of `timeSharingAchievableRates` when `0 ≤ Pbar` and `0 < T` (via idling). -/
theorem timeSharingAchievableRates_nonempty {K : ℕ} (M : ℕ) {γ₀ α z Pbar T : ℝ}
    (hPbar : 0 ≤ Pbar) (hT : 0 < T) (d : Fin K → PlanePos) :
    (timeSharingAchievableRates M γ₀ α z Pbar T d).Nonempty := by
  refine ⟨0, 1, fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ T, ?_⟩
  rw [isFeasibleTimeSharingP2_def]
  refine ⟨fun _ ↦ ?_, fun _ ↦ hT.le, by simp, fun _ ↦ by simp, fun _ ↦ by simpa⟩
  rw [isValidHoverMode_def]
  exact ⟨by simp, fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩

/-- Upper boundedness of `timeSharingAchievableRates` when `1 ≤ K`, `0 ≤ γ₀`, `0 ≤ α`, `z ≠ 0`,
and `0 < T`. -/
theorem timeSharingAchievableRates_bddAbove {K : ℕ} (hK : 1 ≤ K) (M : ℕ)
    {γ₀ α z Pbar T : ℝ} (hγ : 0 ≤ γ₀) (hα : 0 ≤ α) (hz : z ≠ 0) (hT : 0 < T)
    (d : Fin K → PlanePos) :
    BddAbove (timeSharingAchievableRates M γ₀ α z Pbar T d) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let lam : Fin K → ℝ := fun _ ↦ 1 / (K : ℝ)
  let mu : Fin K → ℝ := fun _ ↦ 1
  have hsum : ∑ k : Fin K, lam k = 1 := by
    simp only [lam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hKpos.ne']
  refine ⟨slotDualBound M γ₀ α z Pbar d lam mu, ?_⟩
  rintro r ⟨Ω, q, a, p, τ, hts⟩
  exact timeSharing_weak_duality hγ hα hz hT hts hsum
    (fun _ ↦ by dsimp [lam]; positivity) (fun _ ↦ by dsimp [mu]; norm_num)
    (fun _ _ ↦ by dsimp [mu]; norm_num)

/-- General continuous time-sharing `(P2)` strong duality existence (Yu–Lui time-sharing convexity
plus Slater separation under `P̄ > 0`, Section III, line 406): under physical parameter hypotheses
with `1 ≤ K` and `0 < P̄`, there exists a dual-feasible pair `(λ*, μ*)` attaining zero duality gap
`slotDualBound ... λ* μ* = timeSharingOptVal ...` and minimizing `slotDualBound` over all bounded
dual-feasible multipliers. -/
theorem timeSharing_strong_duality {K : ℕ} (hK : 1 ≤ K) (M : ℕ)
    {γ₀ α z Pbar T : ℝ} (hγ : 0 ≤ γ₀) (hα : 0 ≤ α) (hz : z ≠ 0)
    (hPbar : 0 < Pbar) (hT : 0 < T) (d : Fin K → PlanePos) :
    ∃ (lamStar muStar : Fin K → ℝ),
      (∑ k : Fin K, lamStar k = 1) ∧
      (∀ k : Fin K, 0 ≤ lamStar k) ∧
      (∀ k : Fin K, 0 ≤ muStar k) ∧
      BddAbove (slotDualSet M γ₀ α z Pbar d lamStar muStar) ∧
      slotDualBound M γ₀ α z Pbar d lamStar muStar =
        timeSharingOptVal M γ₀ α z Pbar T d ∧
      ∀ (lam mu : Fin K → ℝ),
        (∑ k : Fin K, lam k = 1) →
        (∀ k : Fin K, 0 ≤ lam k) →
        (∀ k : Fin K, 0 ≤ mu k) →
        BddAbove (slotDualSet M γ₀ α z Pbar d lam mu) →
        slotDualBound M γ₀ α z Pbar d lamStar muStar ≤
          slotDualBound M γ₀ α z Pbar d lam mu := by
  classical
  have hne : (timeSharingAchievableRates M γ₀ α z Pbar T d).Nonempty :=
    timeSharingAchievableRates_nonempty M hPbar.le hT d
  have hbddR : BddAbove (timeSharingAchievableRates M γ₀ α z Pbar T d) :=
    timeSharingAchievableRates_bddAbove hK M hγ hα hz hT d
  set rStar : ℝ := timeSharingOptVal M γ₀ α z Pbar T d
  let V := (Fin K → ℝ) × (Fin K → ℝ) × ℝ
  let W : Set V := {x : V |
    ∃ (Ω : ℕ) (q : Fin Ω → PlanePos) (a p : Fin Ω → Fin K → ℝ) (τ : Fin Ω → ℝ) (r : ℝ),
      (∀ ω : Fin Ω, IsValidHoverMode M (a ω) (p ω)) ∧
      (∀ ω : Fin Ω, 0 ≤ τ ω) ∧
      (∑ ω : Fin Ω, τ ω = T) ∧
      (∀ k : Fin K,
        r - (1 / T) * ∑ ω : Fin Ω, τ ω *
          stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k ≤ x.1 k) ∧
      (∀ k : Fin K, (1 / T) * ∑ ω : Fin Ω, τ ω * p ω k - Pbar ≤ x.2.1 k) ∧
      rStar - r ≤ x.2.2}
  let Kneg : Set V :=
    (Set.pi Set.univ fun _ : Fin K ↦ Set.Iio (0 : ℝ)) ×ˢ
      ((Set.pi Set.univ fun _ : Fin K ↦ Set.Iio (0 : ℝ)) ×ˢ Set.Iio (0 : ℝ))
  have hKneg_conv : Convex ℝ Kneg :=
    (convex_pi fun _ _ ↦ convex_Iio (0 : ℝ)).prod
      ((convex_pi fun _ _ ↦ convex_Iio (0 : ℝ)).prod (convex_Iio (0 : ℝ)))
  have hKneg_open : IsOpen Kneg :=
    (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).prod
      ((isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Iio).prod isOpen_Iio)
  have hW_conv : Convex ℝ W := by
    rintro ⟨u₁, v₁, t₁⟩ ⟨Ω₁, q₁, a₁, p₁, τ₁, r₁, hm₁, hτ₁, hs₁, hr₁, hp₁, ho₁⟩
      ⟨u₂, v₂, t₂⟩ ⟨Ω₂, q₂, a₂, p₂, τ₂, r₂, hm₂, hτ₂, hs₂, hr₂, hp₂, ho₂⟩
      θ₁ θ₂ hθ₁ hθ₂ hθsum
    let q : Fin (Ω₁ + Ω₂) → PlanePos := Fin.addCases q₁ q₂
    let a : Fin (Ω₁ + Ω₂) → Fin K → ℝ := Fin.addCases a₁ a₂
    let p : Fin (Ω₁ + Ω₂) → Fin K → ℝ := Fin.addCases p₁ p₂
    let τ : Fin (Ω₁ + Ω₂) → ℝ := Fin.addCases (fun ω ↦ θ₁ * τ₁ ω) (fun ω ↦ θ₂ * τ₂ ω)
    refine ⟨Ω₁ + Ω₂, q, a, p, τ, θ₁ * r₁ + θ₂ * r₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ω
      · simpa [a, p] using hm₁ i
      · simpa [a, p] using hm₂ j
    · intro ω
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) ω
      · simpa [τ] using mul_nonneg hθ₁ (hτ₁ i)
      · simpa [τ] using mul_nonneg hθ₂ (hτ₂ j)
    · rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin Ω₁, τ (Fin.castAdd Ω₂ i) = θ₁ * T := by
        simp only [τ, Fin.addCases_left, ← Finset.mul_sum, hs₁]
      have h2 : ∑ j : Fin Ω₂, τ (Fin.natAdd Ω₁ j) = θ₂ * T := by
        simp only [τ, Fin.addCases_right, ← Finset.mul_sum, hs₂]
      rw [h1, h2]
      linarith [show θ₁ * T + θ₂ * T = (θ₁ + θ₂) * T by ring,
        show (θ₁ + θ₂) * T = T by rw [hθsum, one_mul]]
    · intro k
      have hsumR :
          (1 / T) * ∑ ω : Fin (Ω₁ + Ω₂),
              τ ω * stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k =
            θ₁ * ((1 / T) * ∑ i : Fin Ω₁,
                τ₁ i * stationarySlotRate M γ₀ α z d (q₁ i) (a₁ i) (p₁ i) k) +
              θ₂ * ((1 / T) * ∑ j : Fin Ω₂,
                τ₂ j * stationarySlotRate M γ₀ α z d (q₂ j) (a₂ j) (p₂ j) k) := by
        rw [Fin.sum_univ_add, mul_add]
        congr 1
        · simp only [τ, q, a, p, Fin.addCases_left]
          have hpull : ∑ i : Fin Ω₁, θ₁ * τ₁ i *
              stationarySlotRate M γ₀ α z d (q₁ i) (a₁ i) (p₁ i) k =
              θ₁ * ∑ i : Fin Ω₁, τ₁ i *
                stationarySlotRate M γ₀ α z d (q₁ i) (a₁ i) (p₁ i) k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull]; ring
        · simp only [τ, q, a, p, Fin.addCases_right]
          have hpull : ∑ j : Fin Ω₂, θ₂ * τ₂ j *
              stationarySlotRate M γ₀ α z d (q₂ j) (a₂ j) (p₂ j) k =
              θ₂ * ∑ j : Fin Ω₂, τ₂ j *
                stationarySlotRate M γ₀ α z d (q₂ j) (a₂ j) (p₂ j) k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hpull]; ring
      change (θ₁ * r₁ + θ₂ * r₂) -
          (1 / T) * ∑ ω : Fin (Ω₁ + Ω₂),
            τ ω * stationarySlotRate M γ₀ α z d (q ω) (a ω) (p ω) k ≤
        θ₁ * u₁ k + θ₂ * u₂ k
      rw [hsumR]
      linarith [mul_le_mul_of_nonneg_left (hr₁ k) hθ₁, mul_le_mul_of_nonneg_left (hr₂ k) hθ₂]
    · intro k
      have hsumP :
          (1 / T) * ∑ ω : Fin (Ω₁ + Ω₂), τ ω * p ω k =
            θ₁ * ((1 / T) * ∑ i : Fin Ω₁, τ₁ i * p₁ i k) +
              θ₂ * ((1 / T) * ∑ j : Fin Ω₂, τ₂ j * p₂ j k) := by
        rw [Fin.sum_univ_add, mul_add]
        congr 1
        · simp only [τ, p, Fin.addCases_left]
          have hpull : ∑ i : Fin Ω₁, θ₁ * τ₁ i * p₁ i k =
              θ₁ * ∑ i : Fin Ω₁, τ₁ i * p₁ i k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hpull]; ring
        · simp only [τ, p, Fin.addCases_right]
          have hpull : ∑ j : Fin Ω₂, θ₂ * τ₂ j * p₂ j k =
              θ₂ * ∑ j : Fin Ω₂, τ₂ j * p₂ j k := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hpull]; ring
      change (1 / T) * ∑ ω : Fin (Ω₁ + Ω₂), τ ω * p ω k - Pbar ≤ θ₁ * v₁ k + θ₂ * v₂ k
      rw [hsumP]
      have hP : Pbar = θ₁ * Pbar + θ₂ * Pbar := by rw [← add_mul, hθsum, one_mul]
      linarith [mul_le_mul_of_nonneg_left (hp₁ k) hθ₁, mul_le_mul_of_nonneg_left (hp₂ k) hθ₂]
    · change rStar - (θ₁ * r₁ + θ₂ * r₂) ≤ θ₁ * t₁ + θ₂ * t₂
      have hR : rStar = θ₁ * rStar + θ₂ * rStar := by rw [← add_mul, hθsum, one_mul]
      linarith [mul_le_mul_of_nonneg_left ho₁ hθ₁, mul_le_mul_of_nonneg_left ho₂ hθ₂]
  have hdisj : Disjoint Kneg W := Set.disjoint_left.2 fun ⟨u, v, t⟩ ⟨hu, hv, ht⟩
      ⟨Ω, q, a, p, τ, r, hmodes, hτ_nn, hτ_sum, hrate, hpow, hobj⟩ ↦ by
    have hfeas : IsFeasibleTimeSharingP2 M γ₀ α z Pbar T d q a p τ r := by
      rw [isFeasibleTimeSharingP2_def]
      refine ⟨hmodes, hτ_nn, hτ_sum, fun k ↦ ?_, fun k ↦ ?_⟩
      · have huk : u k < 0 := hu k (Set.mem_univ k)
        linarith [hrate k]
      · have hvk : v k < 0 := hv k (Set.mem_univ k)
        linarith [hpow k]
    have hr_le : r ≤ rStar := le_csSup hbddR ⟨Ω, q, a, p, τ, hfeas⟩
    have ht_lt : t < 0 := ht
    linarith
  obtain ⟨Ψ, c, hΨK, hΨW⟩ := geometric_hahn_banach_open hKneg_conv hKneg_open hW_conv hdisj
  set lam' : Fin K → ℝ := fun k ↦ Ψ (Pi.single k 1, 0, 0)
  set mu' : Fin K → ℝ := fun k ↦ Ψ (0, Pi.single k 1, 0)
  set α₀ : ℝ := Ψ (0, 0, 1)
  have hΨ_decomp : ∀ (u v : Fin K → ℝ) (t : ℝ),
      Ψ (u, v, t) = (∑ k : Fin K, lam' k * u k) + (∑ k : Fin K, mu' k * v k) + α₀ * t := by
    intro u v t
    have hvec : ((u, v, t) : V) =
        (∑ k : Fin K, u k • ((Pi.single k (1 : ℝ)), (0 : Fin K → ℝ), (0 : ℝ))) +
        (∑ k : Fin K, v k • ((0 : Fin K → ℝ), (Pi.single k (1 : ℝ)), (0 : ℝ))) +
        t • ((0 : Fin K → ℝ), (0 : Fin K → ℝ), (1 : ℝ)) := by
      ext k
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hvec, map_add, map_add, map_sum, map_sum, map_smul, smul_eq_mul]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      · exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    · ring
  have hc_nonneg : 0 ≤ c := by
    by_contra! hc_neg
    have hcont : Continuous (fun ε : ℝ ↦ Ψ ((fun _ : Fin K ↦ -ε), (fun _ : Fin K ↦ -ε), -ε)) :=
      Ψ.continuous.comp ((continuous_pi fun _ ↦ continuous_neg).prodMk
        ((continuous_pi fun _ ↦ continuous_neg).prodMk continuous_neg))
    have h0 : Ψ ((fun _ : Fin K ↦ -(0 : ℝ)), (fun _ : Fin K ↦ -(0 : ℝ)), -(0 : ℝ)) = 0 := by
      rw [show ((fun _ : Fin K ↦ -(0 : ℝ)), (fun _ : Fin K ↦ -(0 : ℝ)), -(0 : ℝ)) = (0 : V) by
        ext <;> simp, map_zero]
    have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Ψ ((fun _ : Fin K ↦ -ε), (fun _ : Fin K ↦ -ε), -ε) ≤ c := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (hΨK ((fun _ : Fin K ↦ -ε), (fun _ : Fin K ↦ -ε), -ε)
        ⟨fun _ _ ↦ neg_neg_of_pos hε, fun _ _ ↦ neg_neg_of_pos hε,
          neg_neg_of_pos hε⟩).le
    have hle := le_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev
    linarith
  have hc_nonpos : c ≤ 0 := by
    by_contra! hc_pos
    have hcont : Continuous (fun ε : ℝ ↦ Ψ ((0 : Fin K → ℝ), (0 : Fin K → ℝ), ε)) :=
      Ψ.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have h0 : Ψ ((0 : Fin K → ℝ), (0 : Fin K → ℝ), (0 : ℝ)) = 0 := by
      rw [show ((0 : Fin K → ℝ), (0 : Fin K → ℝ), (0 : ℝ)) = (0 : V) by ext <;> simp, map_zero]
    have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        c ≤ Ψ ((0 : Fin K → ℝ), (0 : Fin K → ℝ), ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      obtain ⟨r, ⟨Ω, q, a, p, τ, hts⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self rStar hε)
      rw [isFeasibleTimeSharingP2_def] at hts
      rcases hts with ⟨hmodes, hτ_nn, hτ_sum, hrate, hpow⟩
      refine hΨW ((0 : Fin K → ℝ), (0 : Fin K → ℝ), ε)
        ⟨Ω, q, a, p, τ, r, hmodes, hτ_nn, hτ_sum,
          fun k ↦ by change _ ≤ (0 : ℝ); linarith [hrate k],
          fun k ↦ by change _ ≤ (0 : ℝ); linarith [hpow k], by linarith⟩
    have hge := ge_of_tendsto ((hcont.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds) hev
    linarith
  have hc0 : c = 0 := le_antisymm hc_nonpos hc_nonneg
  subst hc0
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ by
    have hlt := hΨK ((fun _ : Fin K ↦ (-1 : ℝ)), (fun _ : Fin K ↦ (-1 : ℝ)), (-1 : ℝ))
      ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, by norm_num⟩
    simp [h0] at hlt
  have hlam'_nn : ∀ j : Fin K, 0 ≤ lam' j := fun j ↦ by
    by_contra! hneg
    have hpos : 0 < -lam' j := neg_pos.2 hneg
    set S := (∑ k : Fin K, |lam' k|) + (∑ k : Fin K, |mu' k|) + |α₀| + 1
    have hS_nn : 0 ≤ S := by
      dsimp [S]
      have h1 : 0 ≤ ∑ k : Fin K, |lam' k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ k : Fin K, |mu' k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [abs_nonneg α₀]
    set R := S / (-lam' j) + 1
    let u : Fin K → ℝ := Function.update (fun _ ↦ (-1 : ℝ)) j (-R)
    have hlt := hΨK (u, (fun _ ↦ (-1 : ℝ)), (-1 : ℝ))
      ⟨fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [u, R]; linarith [div_nonneg hS_nn hpos.le]
        · simp [u, hkj],
      fun _ _ ↦ by norm_num, by norm_num⟩
    rw [hΨ_decomp] at hlt
    have hsplit : ∑ k : Fin K, lam' k * u k =
        lam' j * (-R) + ∑ k ∈ Finset.univ.erase j, lam' k * (-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [u]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [u, Finset.ne_of_mem_erase hk]
    have hb1 : -(∑ k ∈ Finset.univ.erase j, lam' k * (-1)) ≤ ∑ k : Fin K, |lam' k| := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum fun k _ ↦ by simpa using le_abs_self (lam' k)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (lam' k))
    have hb2 : -(∑ k : Fin K, mu' k * (-1)) ≤ ∑ k : Fin K, |mu' k| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by simpa using le_abs_self (mu' k)
    have hb3 : -|α₀| ≤ α₀ * (-1) := by simpa using neg_abs_le (-α₀)
    have hmain : lam' j * (-R) = S + (-lam' j) := by
      rw [show lam' j * (-R) = (-lam' j) * R by ring]
      dsimp [R]; rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one]
    have hS_def : S = (∑ k : Fin K, |lam' k|) + (∑ k : Fin K, |mu' k|) + |α₀| + 1 := rfl
    linarith
  have hmu'_nn : ∀ j : Fin K, 0 ≤ mu' j := fun j ↦ by
    by_contra! hneg
    have hpos : 0 < -mu' j := neg_pos.2 hneg
    set S := (∑ k : Fin K, |lam' k|) + (∑ k : Fin K, |mu' k|) + |α₀| + 1
    have hS_nn : 0 ≤ S := by
      dsimp [S]
      have h1 : 0 ≤ ∑ k : Fin K, |lam' k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ k : Fin K, |mu' k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith [abs_nonneg α₀]
    set R := S / (-mu' j) + 1
    let v : Fin K → ℝ := Function.update (fun _ ↦ (-1 : ℝ)) j (-R)
    have hlt := hΨK ((fun _ ↦ (-1 : ℝ)), v, (-1 : ℝ))
      ⟨fun _ _ ↦ by norm_num,
      fun k _ ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [v, R]; linarith [div_nonneg hS_nn hpos.le]
        · simp [v, hkj],
      by norm_num⟩
    rw [hΨ_decomp] at hlt
    have hsplit : ∑ k : Fin K, mu' k * v k =
        mu' j * (-R) + ∑ k ∈ Finset.univ.erase j, mu' k * (-1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [v]
      · exact Finset.sum_congr rfl fun k hk ↦ by simp [v, Finset.ne_of_mem_erase hk]
    have hb1 : -(∑ k : Fin K, lam' k * (-1)) ≤ ∑ k : Fin K, |lam' k| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by simpa using le_abs_self (lam' k)
    have hb2 : -(∑ k ∈ Finset.univ.erase j, mu' k * (-1)) ≤ ∑ k : Fin K, |mu' k| := by
      rw [← Finset.sum_neg_distrib]
      exact (Finset.sum_le_sum fun k _ ↦ by simpa using le_abs_self (mu' k)).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg (mu' k))
    have hb3 : -|α₀| ≤ α₀ * (-1) := by simpa using neg_abs_le (-α₀)
    have hmain : mu' j * (-R) = S + (-mu' j) := by
      rw [show mu' j * (-R) = (-mu' j) * R by ring]
      dsimp [R]; rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one]
    have hS_def : S = (∑ k : Fin K, |lam' k|) + (∑ k : Fin K, |mu' k|) + |α₀| + 1 := rfl
    linarith
  have hα₀_nn : 0 ≤ α₀ := by
    by_contra! hneg
    have hpos : 0 < -α₀ := neg_pos.2 hneg
    set S := (∑ k : Fin K, |lam' k|) + (∑ k : Fin K, |mu' k|) + 1
    have hS_nn : 0 ≤ S := by
      dsimp [S]
      have h1 : 0 ≤ ∑ k : Fin K, |lam' k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 : 0 ≤ ∑ k : Fin K, |mu' k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    set R := S / (-α₀) + 1
    have hlt := hΨK ((fun _ ↦ (-1 : ℝ)), (fun _ ↦ (-1 : ℝ)), -R)
      ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num,
        by change -R < 0; dsimp [R]; linarith [div_nonneg hS_nn hpos.le]⟩
    rw [hΨ_decomp] at hlt
    have hb1 : -(∑ k : Fin K, lam' k * (-1)) ≤ ∑ k : Fin K, |lam' k| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by simpa using le_abs_self (lam' k)
    have hb2 : -(∑ k : Fin K, mu' k * (-1)) ≤ ∑ k : Fin K, |mu' k| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by simpa using le_abs_self (mu' k)
    have hmain : α₀ * (-R) = S + (-α₀) := by
      rw [show α₀ * (-R) = (-α₀) * R by ring]
      dsimp [R]; rw [mul_add, mul_div_cancel₀ _ hpos.ne', mul_one]
    have hS_def : S = (∑ k : Fin K, |lam' k|) + (∑ k : Fin K, |mu' k|) + 1 := rfl
    linarith
  have hsingle : ∀ (q₀ : PlanePos) (a₀ p₀ : Fin K → ℝ), IsValidHoverMode M a₀ p₀ →
      ∀ r : ℝ,
        0 ≤ ((∑ k : Fin K, lam' k) - α₀) * r +
          (α₀ * rStar - slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lam' mu') := by
    intro q₀ a₀ p₀ hv r
    let u : Fin K → ℝ := fun k ↦ r - stationarySlotRate M γ₀ α z d q₀ a₀ p₀ k
    let v : Fin K → ℝ := fun k ↦ p₀ k - Pbar
    have hmem : (u, v, rStar - r) ∈ W := by
      refine ⟨1, fun _ ↦ q₀, fun _ ↦ a₀, fun _ ↦ p₀, fun _ ↦ T, r, fun _ ↦ hv,
        fun _ ↦ hT.le, by simp, fun k ↦ ?_, fun k ↦ ?_, le_rfl⟩
      · simp only [Fin.sum_univ_one, u]
        rw [show (1 / T) * (T * stationarySlotRate M γ₀ α z d q₀ a₀ p₀ k) =
            stationarySlotRate M γ₀ α z d q₀ a₀ p₀ k by field_simp [hT.ne']]
      · simp only [Fin.sum_univ_one, v]
        rw [show (1 / T) * (T * p₀ k) = p₀ k by field_simp [hT.ne']]
    have hge := hΨW (u, v, rStar - r) hmem
    rw [hΨ_decomp] at hge
    have hrew : (∑ k : Fin K, lam' k * u k) + (∑ k : Fin K, mu' k * v k) + α₀ * (rStar - r) =
        ((∑ k : Fin K, lam' k) - α₀) * r +
          (α₀ * rStar - slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lam' mu') := by
      rw [slotLagrangian_apply]
      have hu : ∑ k : Fin K, lam' k * u k =
          (∑ k : Fin K, lam' k) * r -
            ∑ k : Fin K, lam' k * stationarySlotRate M γ₀ α z d q₀ a₀ p₀ k := by
        simp only [u, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      have hv' : ∑ k : Fin K, mu' k * v k = -(∑ k : Fin K, mu' k * (Pbar - p₀ k)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [v]; ring
      rw [hu, hv']; ring
    linarith
  have hidle : IsValidHoverMode M (fun _ : Fin K ↦ (0 : ℝ)) (fun _ : Fin K ↦ (0 : ℝ)) := by
    rw [isValidHoverMode_def]
    exact ⟨by simp, fun _ ↦ Or.inl rfl, fun _ ↦ le_rfl⟩
  have hsum_eq_α₀ : ∑ k : Fin K, lam' k = α₀ := by
    set A := (∑ k : Fin K, lam' k) - α₀
    set B := α₀ * rStar -
      slotLagrangian M γ₀ α z Pbar d 0 (fun _ ↦ 0) (fun _ ↦ 0) lam' mu'
    have hfor : ∀ r : ℝ, 0 ≤ A * r + B := hsingle 0 (fun _ ↦ 0) (fun _ ↦ 0) hidle
    by_contra hneA
    have hA0 : A ≠ 0 := sub_ne_zero.mpr hneA
    have hbad := hfor (-(B + 1) / A)
    have hmul : A * (-(B + 1) / A) = -(B + 1) := by field_simp [hA0]
    linarith
  have hα₀_pos : 0 < α₀ := by
    refine lt_of_le_of_ne hα₀_nn fun h0 ↦ ?_
    have hα0 : α₀ = 0 := h0.symm
    have hlam0 : ∀ k : Fin K, lam' k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hlam'_nn j).mp
        (hsum_eq_α₀.trans hα0) k (Finset.mem_univ k)
    have hslater := hsingle 0 (fun _ ↦ 0) (fun _ ↦ 0) hidle 0
    simp only [hα0, mul_zero, zero_mul, sub_zero, zero_add, zero_sub,
      slotLagrangian_apply] at hslater
    have hrate0 : ∑ k : Fin K, lam' k *
        stationarySlotRate M γ₀ α z d 0 (fun _ ↦ 0) (fun _ ↦ 0) k = 0 := by simp [hlam0]
    rw [hrate0, zero_add] at hslater
    have hsum_mu : ∑ k : Fin K, mu' k * Pbar ≤ 0 := by simpa using hslater
    rw [← Finset.sum_mul] at hsum_mu
    have hmu_sum0 : ∑ k : Fin K, mu' k = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hsum_mu hPbar)
        (Finset.sum_nonneg fun k _ ↦ hmu'_nn k)
    have hmu0 : ∀ k : Fin K, mu' k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hmu'_nn j).mp hmu_sum0 k (Finset.mem_univ k)
    apply hΨ_ne
    apply ContinuousLinearMap.ext
    rintro ⟨u, v, t⟩
    rw [hΨ_decomp]
    simp [hlam0, hmu0, hα0]
  let lamStar : Fin K → ℝ := fun k ↦ lam' k / α₀
  let muStar : Fin K → ℝ := fun k ↦ mu' k / α₀
  have hlamStar_sum : ∑ k : Fin K, lamStar k = 1 := by
    simp only [lamStar, ← Finset.sum_div, hsum_eq_α₀, div_self hα₀_pos.ne']
  have hlamStar_nn : ∀ k : Fin K, 0 ≤ lamStar k := fun k ↦ div_nonneg (hlam'_nn k) hα₀_pos.le
  have hmuStar_nn : ∀ k : Fin K, 0 ≤ muStar k := fun k ↦ div_nonneg (hmu'_nn k) hα₀_pos.le
  have hslot_le : ∀ (q₀ : PlanePos) (a₀ p₀ : Fin K → ℝ), IsValidHoverMode M a₀ p₀ →
      slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lamStar muStar ≤ rStar := by
    intro q₀ a₀ p₀ hv
    have h1 := hsingle q₀ a₀ p₀ hv 0
    rw [mul_zero, zero_add] at h1
    have hscale : slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lamStar muStar =
        slotLagrangian M γ₀ α z Pbar d q₀ a₀ p₀ lam' mu' / α₀ := by
      rw [slotLagrangian_apply, slotLagrangian_apply, add_div, Finset.sum_div, Finset.sum_div]
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ by dsimp [lamStar]; ring
      · exact Finset.sum_congr rfl fun k _ ↦ by dsimp [muStar]; ring
    rw [hscale, div_le_iff₀ hα₀_pos]
    linarith
  have hbddStar : BddAbove (slotDualSet M γ₀ α z Pbar d lamStar muStar) :=
    ⟨rStar, by rintro _ ⟨q₀, a₀, p₀, hv, rfl⟩; exact hslot_le q₀ a₀ p₀ hv⟩
  have hdual_le : slotDualBound M γ₀ α z Pbar d lamStar muStar ≤ rStar :=
    csSup_le (slotDualSet_nonempty M γ₀ α z Pbar d lamStar muStar)
      (by rintro _ ⟨q₀, a₀, p₀, hv, rfl⟩; exact hslot_le q₀ a₀ p₀ hv)
  have hrStar_le : rStar ≤ slotDualBound M γ₀ α z Pbar d lamStar muStar :=
    csSup_le hne fun r ⟨Ω, q, a, p, τ, hts⟩ ↦
      timeSharing_weak_duality_of_bddAbove hT hts hlamStar_sum hlamStar_nn hmuStar_nn hbddStar
  have heq : slotDualBound M γ₀ α z Pbar d lamStar muStar = rStar :=
    le_antisymm hdual_le hrStar_le
  refine ⟨lamStar, muStar, hlamStar_sum, hlamStar_nn, hmuStar_nn, hbddStar, heq, ?_⟩
  intro lam mu hsum hlam hmu hbdd
  rw [heq]
  exact csSup_le hne fun r ⟨Ω, q, a, p, τ, hts⟩ ↦
    timeSharing_weak_duality_of_bddAbove hT hts hsum hlam hmu hbdd

/-- Asymptotic zero duality gap for discrete `N`-slot `(P2)` as `N → ∞`: combining Yu–Lui strong
duality existence (`timeSharing_strong_duality`) with floor rounding
(`timeSharing_slot_rounding_asymptotic`), for every `ε > 0` sufficiently fine slot discretizations
attain within `ε` of the dual optimal bound `slotDualBound ... λ* μ*`. -/
theorem timeSharing_strong_duality_asymptotic_P2 {K : ℕ} (hK : 1 ≤ K) (M : ℕ)
    {γ₀ α z Pbar T : ℝ} (hγ : 0 ≤ γ₀) (hα : 0 ≤ α) (hz : z ≠ 0)
    (hPbar : 0 < Pbar) (hT : 0 < T) (d : Fin K → PlanePos) :
    ∃ (lamStar muStar : Fin K → ℝ),
      (∑ k : Fin K, lamStar k = 1) ∧
      (∀ k : Fin K, 0 ≤ lamStar k) ∧
      (∀ k : Fin K, 0 ≤ muStar k) ∧
      BddAbove (slotDualSet M γ₀ α z Pbar d lamStar muStar) ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (cfg : SystemConfig K N),
          cfg.M = M → cfg.γ₀ = γ₀ → cfg.α = α → cfg.Pbar = Pbar → cfg.d = d →
          (∀ n : Fin N, cfg.z n = z) →
          ∃ (qDisc : Fin N → PlanePos) (aDisc pDisc : Fin K → Fin N → ℝ),
            IsFeasibleP2 cfg qDisc aDisc pDisc
              (slotDualBound M γ₀ α z Pbar d lamStar muStar - ε) := by
  obtain ⟨lamStar, muStar, hsum, hlam, hmu, hbdd, heq, _⟩ :=
    timeSharing_strong_duality hK M hγ hα hz hPbar hT d
  refine ⟨lamStar, muStar, hsum, hlam, hmu, hbdd, fun {ε} hε ↦ ?_⟩
  have hne : (timeSharingAchievableRates M γ₀ α z Pbar T d).Nonempty :=
    timeSharingAchievableRates_nonempty M hPbar.le hT d
  have hlt : timeSharingOptVal M γ₀ α z Pbar T d - ε / 2 <
      timeSharingOptVal M γ₀ α z Pbar T d := by linarith
  obtain ⟨r, ⟨Ω, q, a, p, τ, hts⟩, hr⟩ := exists_lt_of_lt_csSup hne hlt
  obtain ⟨N₀, hN₀⟩ := timeSharing_slot_rounding_asymptotic M hγ hT d q a p τ r hts (half_pos hε)
  refine ⟨N₀, fun N hN cfg hM hγeq hαeq hPeq hdeq hzcfg ↦ ?_⟩
  obtain ⟨qDisc, aDisc, pDisc, hfeas⟩ := hN₀ N hN cfg hM hγeq hαeq hPeq hdeq hzcfg
  refine ⟨qDisc, aDisc, pDisc, ?_⟩
  rw [isFeasibleP2_def] at hfeas ⊢
  rcases hfeas with ⟨hrate, hM', hbin, hp', hpn⟩
  exact ⟨fun k ↦ by linarith [hrate k, heq], hM', hbin, hp', hpn⟩

end Papers.arxiv_2002_09849
