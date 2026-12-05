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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Antenna UAV Data Harvesting: Fixed-Trajectory Subproblem (P3)

Formalization of Section IV-B and the Appendix (`paper.tex:601–620`, `paper.tex:845–930`) of
*Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication Optimization* by Jingwei
Zhang, Yong Zeng, and Rui Zhang (`arXiv:2002.09849v1`).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lagrangian2`, `IsDualFeasibleP3`, `dualFunc2`, `dualFunc2_bddAbove`, `weak_duality_P3`:
  partial Lagrangian `ℒ₂`, dual feasible set `𝒳₂`, dual function `g₂(ν, φ)`, and weak duality for
  `(P3)` (Appendix, eqs. (39)–(41c)).
- `wfPowerP3`, `wfRateP3`, `slotDualGainP3`, `wfPowerP3_isGlobalMax`, `wfP3_slot_identity`:
  slot-dependent water-filling KKT global optimality and dual gain substitution (eqs. (42)–(46)).
- `dualFunc2_subgradient`: subgradient inequality for `g₂(ν, φ)` (eqs. (47)–(48)).
- `p3_nonunique_tie_counterexample`: symmetric 2-sensor, 1-antenna, 1-slot witness documenting
  Appendix line 930 (non-uniqueness of optimal per-slot schedules in `(D3)` and strictly positive
  discrete duality gap).
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

/-- Partial Lagrangian `ℒ₂(p, a, r, ν, φ)` of the fixed-trajectory subproblem `(P3)` with dual
multipliers `nu` (for minimum-rate constraints) and `phi` (for average-power constraints)
(Appendix, eq. (39)). -/
noncomputable def lagrangian2 {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    (nu phi : Fin K → ℝ) : ℝ :=
  (1 - ∑ k : Fin K, nu k) * r +
    ∑ k : Fin K, nu k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k +
    ∑ k : Fin K, phi k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n)

@[simp, grind =]
theorem lagrangian2_def {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (p a : Fin K → Fin N → ℝ) (r : ℝ)
    (nu phi : Fin K → ℝ) :
    lagrangian2 cfg q p a r nu phi = (1 - ∑ k : Fin K, nu k) * r +
      ∑ k : Fin K, nu k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k +
      ∑ k : Fin K, phi k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n) := by rfl

/-- Dual feasible set `𝒳₂` for `(D3)` requiring nonnegative multipliers with `∑ k, ν_k = 1`
(Appendix, eqs. (41a)–(41c)). -/
def IsDualFeasibleP3 {K : ℕ} (nu phi : Fin K → ℝ) : Prop :=
  (∑ k : Fin K, nu k = 1) ∧ (∀ k : Fin K, 0 ≤ nu k) ∧ (∀ k : Fin K, 0 ≤ phi k)

theorem isDualFeasibleP3_def {K : ℕ} (nu phi : Fin K → ℝ) :
    IsDualFeasibleP3 nu phi =
      ((∑ k : Fin K, nu k = 1) ∧ (∀ k : Fin K, 0 ≤ nu k) ∧ (∀ k : Fin K, 0 ≤ phi k)) := by rfl

@[simp, grind =]
theorem isDualFeasibleP3_iff {K : ℕ} {nu phi : Fin K → ℝ} :
    IsDualFeasibleP3 nu phi ↔
      (∑ k : Fin K, nu k = 1) ∧ (∀ k : Fin K, 0 ≤ nu k) ∧ (∀ k : Fin K, 0 ≤ phi k) := by rfl

/-- Lagrange dual function `g₂(ν, φ)` of `(P3)` defined as the supremum of `ℒ₂` over slot-feasible
binary schedules and nonnegative powers (Appendix, eq. (40)). -/
noncomputable def dualFunc2 {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (nu phi : Fin K → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (p a : Fin K → Fin N → ℝ),
    IsBinarySchedule a ∧
    (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
    (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
    v = lagrangian2 cfg q p a 0 nu phi}

theorem dualFunc2_def {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (nu phi : Fin K → ℝ) :
    dualFunc2 cfg q nu phi = sSup {v : ℝ | ∃ (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧ (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧ v = lagrangian2 cfg q p a 0 nu phi} := by rfl

/-- The primal slot-feasible value set in `dualFunc2` is always nonempty. -/
theorem dualFunc2_nonempty {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) (nu phi : Fin K → ℝ) :
    {v : ℝ | ∃ (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian2 cfg q p a 0 nu phi}.Nonempty :=
  ⟨lagrangian2 cfg q (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 nu phi, fun _ _ ↦ 0, fun _ _ ↦ 0,
    isBinarySchedule_def _ |>.mpr fun _ _ ↦ Or.inl rfl, fun _ ↦ by simp, fun _ _ ↦ le_rfl, rfl⟩

private theorem muxGain_nonneg_and_le_P3 {M Kn : ℕ} (hKn : (Kn : ℝ) ≤ (M : ℝ)) :
    0 ≤ muxGain M Kn ∧ muxGain M Kn ≤ (M : ℝ) := by
  rw [muxGain_def]; split_ifs
  · exact ⟨le_rfl, Nat.cast_nonneg M⟩
  · exact ⟨Nat.cast_nonneg M, le_rfl⟩
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Kn]

private theorem approxSlotRate_le_logb_bound {K N : ℕ} (cfg : SystemConfig K N)
    (q : Fin N → PlanePos) {a p : Fin K → Fin N → ℝ}
    (ha : ∀ k n, a k n = 0 ∨ a k n = 1)
    (haM : ∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ))
    (hp : ∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n)
    (hγ : 0 ≤ cfg.γ₀) (hα : 0 ≤ cfg.α) (hz : ∀ n : Fin N, cfg.z n ≠ 0)
    (k : Fin K) (n : Fin N) :
    approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n ≤
      Real.logb 2 (1 + (cfg.M : ℝ) * p k n * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2)) := by
  rw [approxSlotRate_apply]
  have ha_le1 : a k n ≤ 1 := by rcases ha k n with h0 | h1 <;> linarith
  have hKn_le : (numActiveUsers (fun j ↦ a j n) : ℝ) ≤ (cfg.M : ℝ) := by
    rw [← sum_eq_numActiveUsers_of_binary (fun j ↦ ha j n)]; exact haM n
  have hmux := muxGain_nonneg_and_le_P3 hKn_le
  have hbase_pos : 0 < cfg.z n ^ 2 := sq_pos_of_ne_zero (hz n)
  have hdenom_pos : 0 < (cfg.z n ^ 2) ^ (cfg.α / 2) := Real.rpow_pos_of_pos hbase_pos _
  have hdenom_le : (cfg.z n ^ 2) ^ (cfg.α / 2) ≤
      (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) :=
    Real.rpow_le_rpow hbase_pos.le (by linarith [sq_nonneg ‖q n - cfg.d k‖])
      (div_nonneg hα zero_le_two)
  have hsnr_le :
      muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
        (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) ≤
      (cfg.M : ℝ) * p k n * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2) :=
    (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmux.2 (hp k n)) hγ)
        (le_trans hdenom_pos.le hdenom_le)).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp k n)) hγ) hdenom_pos hdenom_le)
  have hsnr_nonneg : 0 ≤ muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n * cfg.γ₀ /
      (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hmux.1 (hp k n)) hγ) (le_trans hdenom_pos.le hdenom_le)
  have hlog_le : Real.logb 2 (1 + muxGain cfg.M (numActiveUsers fun j ↦ a j n) * p k n *
      cfg.γ₀ / (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2)) ≤
      Real.logb 2 (1 + (cfg.M : ℝ) * p k n * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2)) :=
    Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  simpa using mul_le_mul ha_le1 hlog_le (Real.logb_nonneg one_lt_two (by linarith)) zero_le_one

private theorem log_one_add_mul_sub_le_P3 {C phi p : ℝ} (hC : 0 ≤ C) (hphi : 0 < phi)
    (hp : 0 ≤ p) :
    Real.log (1 + C * p) - phi * p ≤
      if C = 0 then 0 else max 0 (phi / C - 1 - Real.log (phi / C)) := by
  split_ifs with hC0
  · simp only [hC0, zero_mul, add_zero, Real.log_one, zero_sub, neg_nonpos]
    exact mul_nonneg hphi.le hp
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (phi / C) * (1 + C * p))
    rw [Real.log_mul (by positivity) (by positivity)] at hlog
    have hmul : (phi / C) * (1 + C * p) = phi / C + phi * p := by field_simp
    linarith [le_max_right (0 : ℝ) (phi / C - 1 - Real.log (phi / C))]

/-- When `phi k > 0` for all `k` and altitudes are nonzero, the dual objective set in
`dualFunc2` is bounded above. -/
theorem dualFunc2_bddAbove {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    {nu phi : Fin K → ℝ} (hγ : 0 ≤ cfg.γ₀) (hα : 0 ≤ cfg.α)
    (hz : ∀ n : Fin N, cfg.z n ≠ 0)
    (hnu : ∀ k : Fin K, 0 ≤ nu k) (hphi : ∀ k : Fin K, 0 < phi k) :
    BddAbove {v : ℝ | ∃ (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian2 cfg q p a 0 nu phi} := by
  let C : Fin N → ℝ := fun n ↦ (cfg.M : ℝ) * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2)
  have hC_nonneg : ∀ n : Fin N, 0 ≤ C n := fun n ↦
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ)
      (Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hz n)) _).le
  let slotBound : Fin N → Fin K → ℝ := fun n k ↦ if nu k = 0 then 0 else
    let c := nu k / ((N : ℝ) * Real.log 2)
    c * (if C n = 0 then 0 else max 0 ((phi k / c) / C n - 1 - Real.log ((phi k / c) / C n)))
  refine ⟨(∑ k : Fin K, phi k * ((N : ℝ) * cfg.Pbar)) +
    ∑ n : Fin N, ∑ k : Fin K, slotBound n k, ?_⟩
  rintro v ⟨p, a, ha, haM, hp, rfl⟩
  rw [lagrangian2_def, isBinarySchedule_def] at *; simp only [mul_zero, zero_add]
  have hrate : (∑ k : Fin K, nu k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k) =
      ∑ n : Fin N, ∑ k : Fin K,
        (nu k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := by
    simp only [approxAvgRate_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hpow : (∑ k : Fin K, phi k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n)) =
      (∑ k : Fin K, phi k * ((N : ℝ) * cfg.Pbar)) - ∑ n : Fin N, ∑ k : Fin K, phi k * p k n := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hrate, hpow]
  have hterm :
      (∑ n : Fin N, ∑ k : Fin K,
        (nu k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n) -
        (∑ n : Fin N, ∑ k : Fin K, phi k * p k n) ≤ ∑ n : Fin N, ∑ k : Fin K, slotBound n k := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlog2_le : approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n ≤
        Real.log (1 + C n * p k n) / Real.log 2 := by
      have h := approxSlotRate_le_logb_bound cfg q ha haM hp hγ hα hz k n
      rwa [show (cfg.M : ℝ) * p k n * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2) = C n * p k n by
        dsimp [C]; ring, Real.logb] at h
    by_cases hnu0 : nu k = 0
    · simp only [slotBound, hnu0, ↓reduceIte, zero_div, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg (hphi k).le (hp k n)
    · simp only [slotBound, hnu0, ↓reduceIte]
      have hnu_pos : 0 < nu k := lt_of_le_of_ne (hnu k) (Ne.symm hnu0)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Fin.pos n)
      let c := nu k / ((N : ℝ) * Real.log 2)
      have hc_pos : 0 < c := div_pos hnu_pos (mul_pos hN_pos (Real.log_pos one_lt_two))
      have hsub := log_one_add_mul_sub_le_P3 (hC_nonneg n) (div_pos (hphi k) hc_pos) (hp k n)
      have h1 : (nu k / (N : ℝ)) * approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n ≤
          c * Real.log (1 + C n * p k n) := by
        have : (nu k / (N : ℝ)) * (Real.log (1 + C n * p k n) / Real.log 2) =
            c * Real.log (1 + C n * p k n) := by dsimp [c]; ring
        linarith [mul_le_mul_of_nonneg_left hlog2_le (div_nonneg hnu_pos.le hN_pos.le)]
      have h2 : c * ((phi k / c) * p k n) = phi k * p k n := by field_simp [hc_pos.ne']
      exact le_trans (by linarith) (mul_le_mul_of_nonneg_left hsub hc_pos.le)
  linarith

/-- Weak duality for `(P3)`: every primal feasible value `r` satisfies `r ≤ g₂(ν, φ)` whenever
the dual maximization set in `dualFunc2` is bounded above. -/
theorem weak_duality_P3 {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    {a p : Fin K → Fin N → ℝ} {r : ℝ} {nu phi : Fin K → ℝ}
    (hp : IsFeasibleP3 cfg q a p r) (hd : IsDualFeasibleP3 nu phi)
    (hbdd : BddAbove {v : ℝ | ∃ (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian2 cfg q p a 0 nu phi}) :
    r ≤ lagrangian2 cfg q p a r nu phi ∧
      lagrangian2 cfg q p a r nu phi ≤ dualFunc2 cfg q nu phi := by
  rw [isFeasibleP3_def, isFeasibleP2_def] at hp
  rcases hp with ⟨hrate, haM, habin, hpow, hpnonneg⟩; rcases hd with ⟨hsum, hnu, hphi⟩
  refine ⟨?_, ?_⟩
  · rw [lagrangian2_def, hsum]; simp only [sub_self, zero_mul, zero_add]
    have hrate_sum : r ≤ ∑ k : Fin K, nu k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k :=
      calc r = (∑ k : Fin K, nu k) * r := by rw [hsum, one_mul]
        _ = ∑ k : Fin K, nu k * r := Finset.sum_mul _ _ _
        _ ≤ _ := Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hrate k) (hnu k)
    have hpow_sum : 0 ≤ ∑ k : Fin K, phi k * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, p k n) := by
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hphi k) ?_
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hmul := mul_le_mul_of_nonneg_left (hpow k) hNpos.le
        have : (N : ℝ) * ((1 / (N : ℝ)) * ∑ n : Fin N, p k n) = ∑ n : Fin N, p k n := by
          field_simp [hNpos.ne']
        linarith
    linarith
  · rw [show lagrangian2 cfg q p a r nu phi = lagrangian2 cfg q p a 0 nu phi by
      rw [lagrangian2_def, lagrangian2_def, hsum]; ring, dualFunc2_def]
    exact le_csSup hbdd ⟨p, a, habin, haM, hpnonneg, rfl⟩

/-- Closed-form water-filling transmit power `p_k^*[n]` for fixed-trajectory `(P3)` (eq. (42)). -/
noncomputable def wfPowerP3 (N : ℕ) (γ₀ α d a κ nu phi : ℝ) : ℝ :=
  a * max 0 (nu / ((N : ℝ) * phi * Real.log 2) - d ^ α / (κ * γ₀))

@[simp, grind =]
theorem wfPowerP3_def (N : ℕ) (γ₀ α d a κ nu phi : ℝ) :
    wfPowerP3 N γ₀ α d a κ nu phi =
      a * max 0 (nu / ((N : ℝ) * phi * Real.log 2) - d ^ α / (κ * γ₀)) := by rfl

/-- Water-filling power `wfPowerP3` is nonnegative whenever `0 ≤ a`. -/
theorem wfPowerP3_nonneg (N : ℕ) (γ₀ α d : ℝ) {a : ℝ} (ha : 0 ≤ a) (κ nu phi : ℝ) :
    0 ≤ wfPowerP3 N γ₀ α d a κ nu phi := mul_nonneg ha (le_max_left _ _)

/-- Closed-form water-filling achievable rate `r_k^*[n]` for `(P3)` (eq. (43)). -/
noncomputable def wfRateP3 (N : ℕ) (γ₀ α d a κ nu phi : ℝ) : ℝ :=
  a * max 0 (Real.logb 2 (nu * κ * γ₀ / ((N : ℝ) * phi * Real.log 2 * d ^ α)))

@[simp, grind =]
theorem wfRateP3_def (N : ℕ) (γ₀ α d a κ nu phi : ℝ) :
    wfRateP3 N γ₀ α d a κ nu phi =
      a * max 0 (Real.logb 2 (nu * κ * γ₀ / ((N : ℝ) * phi * Real.log 2 * d ^ α))) := by rfl

/-- Single-slot dual gain coefficient `φ_k[n]` appearing in eqs. (44)–(46) after substituting
optimal water-filling powers and rates into `ℒ₂`. -/
noncomputable def slotDualGainP3 (N : ℕ) (γ₀ α d κ nu phi : ℝ) : ℝ :=
  (nu / (N : ℝ)) * max 0 (Real.logb 2 (nu * κ * γ₀ / ((N : ℝ) * phi * Real.log 2 * d ^ α))) -
    phi * max 0 (nu / ((N : ℝ) * phi * Real.log 2) - d ^ α / (κ * γ₀))

@[simp, grind =]
theorem slotDualGainP3_def (N : ℕ) (γ₀ α d κ nu phi : ℝ) :
    slotDualGainP3 N γ₀ α d κ nu phi =
      (nu / (N : ℝ)) * max 0 (Real.logb 2 (nu * κ * γ₀ / ((N : ℝ) * phi * Real.log 2 * d ^ α))) -
        phi * max 0 (nu / ((N : ℝ) * phi * Real.log 2) - d ^ α / (κ * γ₀)) := by rfl

private theorem wf_concave_aux_p3 {L B p : ℝ} (hL : 0 < L) (hB : 0 < B) (hp : 0 ≤ p) :
    L * Real.log (1 + p / B) - p ≤ L * Real.log (1 + max 0 (L - B) / B) - max 0 (L - B) := by
  by_cases hLB : L ≤ B
  · rw [max_eq_left (sub_nonpos.mpr hLB)]; simp only [zero_div, add_zero, Real.log_one, mul_zero,
      sub_zero]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + p / B)
    calc L * Real.log (1 + p / B) - p ≤ L * (p / B) - p := by
          linarith [mul_le_mul_of_nonneg_left hlog hL.le]
      _ ≤ B * (p / B) - p := by linarith [mul_le_mul_of_nonneg_right hLB (div_nonneg hp hB.le)]
      _ = 0 := by rw [mul_div_cancel₀ p hB.ne', sub_self]
  · push Not at hLB
    rw [max_eq_right (sub_nonneg.mpr hLB.le),
      show 1 + (L - B) / B = L / B by field_simp [hB.ne']; ring]
    have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + p / B) / (L / B))
    rw [Real.log_div (by positivity) (by positivity),
      show (1 + p / B) / (L / B) = (B + p) / L by field_simp [hB.ne', hL.ne']] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hL.le
    have hcancel : L * ((B + p) / L - 1) = p - (L - B) := by field_simp [hL.ne']; ring
    linarith

/-- Global optimality of water-filling power `wfPowerP3` in eq. (42) over all `p ≥ 0`. -/
theorem wfPowerP3_isGlobalMax {N : ℕ} (hN : 0 < N)
    {γ₀ α d a κ nu phi p : ℝ}
    (hγ : 0 < γ₀) (hd : 0 < d) (ha : a = 0 ∨ a = 1)
    (hκ : 0 < κ) (hnu : 0 < nu) (hphi : 0 < phi) (hp : 0 ≤ p) :
    (nu * a / (N : ℝ)) * Real.logb 2 (1 + κ * p * γ₀ / d ^ α) - phi * p ≤
      (nu * a / (N : ℝ)) *
          Real.logb 2 (1 + κ * wfPowerP3 N γ₀ α d a κ nu phi * γ₀ / d ^ α) -
        phi * wfPowerP3 N γ₀ α d a κ nu phi := by
  rcases ha with rfl | rfl
  · simp only [wfPowerP3_def, mul_zero, zero_div, zero_mul, sub_zero, zero_sub, neg_nonpos]
    exact mul_nonneg hphi.le hp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd α
    let L : ℝ := nu / ((N : ℝ) * phi * Real.log 2); let B : ℝ := d ^ α / (κ * γ₀)
    have hL : 0 < L := by dsimp [L]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    rw [show wfPowerP3 N γ₀ α d 1 κ nu phi = max 0 (L - B) by simp [wfPowerP3_def, L, B],
      show κ * p * γ₀ / d ^ α = p / B by dsimp [B]; field_simp [hdα.ne', hκ.ne', hγ.ne'],
      show κ * max 0 (L - B) * γ₀ / d ^ α = max 0 (L - B) / B by
        dsimp [B]; field_simp [hdα.ne', hκ.ne', hγ.ne']]
    simp only [mul_one, Real.logb]
    rw [show (nu / (N : ℝ)) * (Real.log (1 + p / B) / Real.log 2) - phi * p =
        phi * (L * Real.log (1 + p / B) - p) by
          dsimp [L]; field_simp [hNpos.ne', hphi.ne', hlog2.ne'],
      show (nu / (N : ℝ)) * (Real.log (1 + max 0 (L - B) / B) / Real.log 2) -
          phi * max 0 (L - B) =
        phi * (L * Real.log (1 + max 0 (L - B) / B) - max 0 (L - B)) by
          dsimp [L]; field_simp [hNpos.ne', hphi.ne', hlog2.ne']]
    exact mul_le_mul_of_nonneg_left (wf_concave_aux_p3 hL hB hp) hphi.le

/-- Exact substitution identity matching eqs. (44)–(46): evaluating the per-slot `(P3)`
Lagrangian term at `wfPowerP3` yields `a * slotDualGainP3`. -/
theorem wfP3_slot_identity {N : ℕ} (hN : 0 < N)
    {γ₀ α d a κ nu phi : ℝ}
    (hγ : 0 < γ₀) (hd : 0 < d) (ha : a = 0 ∨ a = 1)
    (hκ : 0 < κ) (hnu : 0 < nu) (hphi : 0 < phi) :
    (nu * a / (N : ℝ)) *
        Real.logb 2 (1 + κ * wfPowerP3 N γ₀ α d a κ nu phi * γ₀ / d ^ α) -
      phi * wfPowerP3 N γ₀ α d a κ nu phi =
    a * slotDualGainP3 N γ₀ α d κ nu phi := by
  rcases ha with rfl | rfl
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd α
    let L : ℝ := nu / ((N : ℝ) * phi * Real.log 2); let B : ℝ := d ^ α / (κ * γ₀)
    have hL : 0 < L := by dsimp [L]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hLB_eq : nu * κ * γ₀ / ((N : ℝ) * phi * Real.log 2 * d ^ α) = L / B := by
      dsimp [L, B]; field_simp [hNpos.ne', hphi.ne', hlog2.ne', hdα.ne', hκ.ne', hγ.ne']
    rw [wfPowerP3_def, slotDualGainP3_def]
    change (nu * 1 / (N : ℝ)) * Real.logb 2 (1 + κ * (1 * max 0 (L - B)) * γ₀ / d ^ α) -
        phi * (1 * max 0 (L - B)) =
      1 * ((nu / (N : ℝ)) * max 0 (Real.logb 2 (nu * κ * γ₀ /
        ((N : ℝ) * phi * Real.log 2 * d ^ α))) - phi * max 0 (L - B))
    by_cases hLB : L ≤ B
    · rw [max_eq_left (sub_nonpos.mpr hLB), hLB_eq,
        max_eq_left (Real.logb_nonpos one_lt_two (div_pos hL hB).le ((div_le_one hB).mpr hLB))]
      simp
    · push Not at hLB
      have hsnr : 1 + κ * (1 * (L - B)) * γ₀ / d ^ α = L / B := by
        dsimp [B]; field_simp [hdα.ne', hκ.ne', hγ.ne']; ring
      rw [max_eq_right (sub_nonneg.mpr hLB.le), hsnr, hLB_eq,
        max_eq_right (Real.logb_pos one_lt_two ((one_lt_div hB).mpr hLB)).le]; ring

/-- Subgradient inequality for `dualFunc2` (`g₂(ν, φ)`): at any primal slot-feasible maximizer
`(aStar, pStar)` attaining `dualFunc2 cfg q nuStar phiStar`, the rate and power-slack vectors
form a subgradient (Appendix, eqs. (47)–(48)). -/
theorem dualFunc2_subgradient {K N : ℕ} (cfg : SystemConfig K N) (q : Fin N → PlanePos)
    {aStar pStar : Fin K → Fin N → ℝ} {nuStar phiStar nu phi : Fin K → ℝ}
    (habin : IsBinarySchedule aStar)
    (haM : ∀ n : Fin N, ∑ k : Fin K, aStar k n ≤ (cfg.M : ℝ))
    (hpnonneg : ∀ k : Fin K, ∀ n : Fin N, 0 ≤ pStar k n)
    (hattain : dualFunc2 cfg q nuStar phiStar = lagrangian2 cfg q pStar aStar 0 nuStar phiStar)
    (hbdd : BddAbove {v : ℝ | ∃ (p a : Fin K → Fin N → ℝ),
      IsBinarySchedule a ∧
      (∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n) ∧
      v = lagrangian2 cfg q p a 0 nu phi}) :
    dualFunc2 cfg q nuStar phiStar +
      (∑ k : Fin K, (nu k - nuStar k) *
        approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q aStar pStar k) +
      (∑ k : Fin K, (phi k - phiStar k) * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, pStar k n)) ≤
      dualFunc2 cfg q nu phi := by
  have hsup := le_csSup hbdd ⟨pStar, aStar, habin, haM, hpnonneg, rfl⟩
  have hdiff : lagrangian2 cfg q pStar aStar 0 nu phi =
      lagrangian2 cfg q pStar aStar 0 nuStar phiStar +
        (∑ k : Fin K, (nu k - nuStar k) *
          approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q aStar pStar k) +
        (∑ k : Fin K, (phi k - phiStar k) * ((N : ℝ) * cfg.Pbar - ∑ n : Fin N, pStar k n)) := by
    simp only [lagrangian2_def, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hattain, dualFunc2_def]
  linarith

private theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlog : (1 : ℝ) < Real.log 4 := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  linarith

/-- Symmetric 2-sensor, 1-antenna, 1-slot counterexample documenting Appendix line 930:
1. Both schedules `a₁ = (1, 0)` and `a₂ = (0, 1)` achieve the exact maximum per-slot dual objective
   in eq. (46) and attain `dualFunc2`, disproving the uniqueness claim at line 930.
2. Every discrete feasible point of `(P3)` has `r ≤ 0`, while `dualFunc2 ≥ (1/2) log₂(3/2) > 0`
   for every positive dual feasible `(ν, φ)`, showing a strictly positive discrete duality gap. -/
theorem p3_nonunique_tie_counterexample :
    ∃ (cfg : SystemConfig 2 1) (q : Fin 1 → PlanePos) (nuStar phiStar : Fin 2 → ℝ)
      (a₁ a₂ p₁ p₂ : Fin 2 → Fin 1 → ℝ),
      a₁ ≠ a₂ ∧ IsDualFeasibleP3 nuStar phiStar ∧ (∀ k, 0 < phiStar k) ∧
      (∑ k : Fin 2, a₁ k 0 * slotDualGainP3 1 cfg.γ₀ cfg.α
          (uavDist (q 0) (cfg.d k) (cfg.z 0)) (cfg.M : ℝ) (nuStar k) (phiStar k) =
        ∑ k : Fin 2, a₂ k 0 * slotDualGainP3 1 cfg.γ₀ cfg.α
          (uavDist (q 0) (cfg.d k) (cfg.z 0)) (cfg.M : ℝ) (nuStar k) (phiStar k)) ∧
      dualFunc2 cfg q nuStar phiStar = lagrangian2 cfg q p₁ a₁ 0 nuStar phiStar ∧
      dualFunc2 cfg q nuStar phiStar = lagrangian2 cfg q p₂ a₂ 0 nuStar phiStar ∧
      (∀ a p r, IsFeasibleP3 cfg q a p r → r ≤ 0) ∧
      (∀ nu phi, IsDualFeasibleP3 nu phi → (∀ k, 0 < phi k) →
        (1 / 2 : ℝ) * Real.logb 2 (3 / 2) ≤ dualFunc2 cfg q nu phi) ∧
      0 < (1 / 2 : ℝ) * Real.logb 2 (3 / 2) := by
  let cfg : SystemConfig 2 1 := {
    M := 1,
    γ₀ := 1,
    α := 2,
    Pbar := 1,
    d := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]],
    z := fun _ ↦ 1
  }
  let q : Fin 1 → PlanePos := fun _ ↦ 0
  let phiVal : ℝ := 1 / (8 * Real.log 2)
  let nuStar : Fin 2 → ℝ := fun _ ↦ 1 / 2; let phiStar : Fin 2 → ℝ := fun _ ↦ phiVal
  let a₁ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 1 else 0
  let a₂ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 1 then 1 else 0
  let p₁ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 0 then 2 else 0
  let p₂ : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = 1 then 2 else 0
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hphiPos : 0 < phiVal := by dsimp [phiVal]; positivity
  have hdist : ∀ k : Fin 2, uavDist (q 0) (cfg.d k) (cfg.z 0) ^ 2 = 2 := fun k ↦ by
    rw [sq_uavDist]
    fin_cases k <;> simp [cfg, q, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> norm_num
  have hden2 : ∀ k : Fin 2, (cfg.z 0 ^ 2 + ‖q 0 - cfg.d k‖ ^ 2) ^ (cfg.α / 2) = 2 := fun k ↦ by
    have hd := hdist k; rw [sq_uavDist] at hd; simpa [cfg] using hd
  have hgain_val : ∀ k : Fin 2,
      slotDualGainP3 1 cfg.γ₀ cfg.α (uavDist (q 0) (cfg.d k) (cfg.z 0))
        (cfg.M : ℝ) (nuStar k) (phiStar k) = 1 / 2 - 2 * phiVal := fun k ↦ by
    rw [slotDualGainP3_def]
    have hd2 : uavDist (q 0) (cfg.d k) (cfg.z 0) ^ cfg.α = 2 := by simpa [cfg] using hdist k
    have hrat : nuStar k * (cfg.M : ℝ) * cfg.γ₀ / (((1 : ℕ) : ℝ) * phiStar k * Real.log 2 *
        uavDist (q 0) (cfg.d k) (cfg.z 0) ^ cfg.α) = 2 := by
      rw [hd2]; simp only [nuStar, phiStar, phiVal, cfg]; field_simp [hlog2.ne']; norm_num
    have hwf_arg : nuStar k / (((1 : ℕ) : ℝ) * phiStar k * Real.log 2) -
        uavDist (q 0) (cfg.d k) (cfg.z 0) ^ cfg.α / ((cfg.M : ℝ) * cfg.γ₀) = 2 := by
      rw [hd2]; simp only [nuStar, phiStar, phiVal, cfg]; field_simp [hlog2.ne']; norm_num
    rw [hrat, hwf_arg, Real.logb_self_eq_one one_lt_two]; simp only [Nat.cast_one, div_one, nuStar,
      phiStar]; rw [max_eq_right zero_le_one, max_eq_right (by norm_num)]; ring
  have hgain_pos : 0 < 1 / 2 - 2 * phiVal := by
    have h2 : 2 * phiVal = 1 / (4 * Real.log 2) := by
      dsimp [phiVal]; field_simp [hlog2.ne']; norm_num
    have hlt : 1 / (4 * Real.log 2) < 1 / 2 := by
      rw [one_div, one_div, inv_lt_inv₀ (by positivity) two_pos]; linarith [half_lt_log_two]
    linarith
  have hlag_le : ∀ (p a : Fin 2 → Fin 1 → ℝ),
      IsBinarySchedule a → (∀ n : Fin 1, ∑ k : Fin 2, a k n ≤ (cfg.M : ℝ)) →
      (∀ k n, 0 ≤ p k n) → lagrangian2 cfg q p a 0 nuStar phiStar ≤ 1 / 2 := by
    intro p a ha haM hp; rw [isBinarySchedule_def] at ha; rw [lagrangian2_def]
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
    have hslot_le : ∀ k : Fin 2, nuStar k * approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k +
        phiStar k * (cfg.Pbar - ∑ n : Fin 1, p k n) ≤ phiVal + a k 0 * (1 / 2 - 2 * phiVal) :=
      fun k ↦ by
        simp only [approxAvgRate_apply, Fin.sum_univ_one, approxSlotRate_apply, Nat.cast_one,
          div_one, one_mul]
        have hKn_le : (numActiveUsers (fun j ↦ a j 0) : ℝ) ≤ (cfg.M : ℝ) := by
          rw [← sum_eq_numActiveUsers_of_binary (fun j ↦ ha j 0)]; exact haM 0
        have hmux := muxGain_nonneg_and_le_P3 hKn_le
        have hm1 : muxGain cfg.M (numActiveUsers fun j ↦ a j 0) ≤ 1 := by simpa [cfg] using hmux.2
        rcases ha k 0 with ha0 | ha1
        · simp only [ha0, zero_mul, mul_zero, add_zero, phiStar, cfg]
          linarith [mul_nonneg hphiPos.le (hp k 0)]
        · rw [ha1, one_mul, hden2 k]
          have hsnr_le : muxGain cfg.M (numActiveUsers fun j ↦ a j 0) * p k 0 * cfg.γ₀ / 2 ≤
              p k 0 / 2 := by
            have := mul_le_mul_of_nonneg_right hm1 (hp k 0); simp only [cfg]; linarith
          have harg_pos : 0 < 1 + muxGain cfg.M (numActiveUsers fun j ↦ a j 0) * p k 0 *
              cfg.γ₀ / 2 := by
            have := mul_nonneg hmux.1 (hp k 0); simp only [cfg]; positivity
          have hlog1 : Real.logb 2 (1 + muxGain cfg.M (numActiveUsers fun j ↦ a j 0) * p k 0 *
              cfg.γ₀ / 2) ≤ Real.logb 2 (1 + p k 0 / 2) :=
            Real.logb_le_logb_of_le one_lt_two harg_pos (by linarith)
          have hlog2_ub := Real.log_le_sub_one_of_pos
            (by linarith [hp k 0] : 0 < (1 + p k 0 / 2) / 2)
          rw [Real.log_div (by linarith [hp k 0]) two_ne_zero] at hlog2_ub
          have hdiv_step : Real.log (1 + p k 0 / 2) / Real.log 2 ≤
              (Real.log 2 + p k 0 / 4 - 1 / 2) / Real.log 2 :=
            div_le_div_of_nonneg_right (by linarith) hlog2.le
          have hid : (1 / 2 : ℝ) * ((Real.log 2 + p k 0 / 4 - 1 / 2) / Real.log 2) -
              phiVal * p k 0 = 1 / 2 - 2 * phiVal := by
            dsimp [phiVal]; field_simp [hlog2.ne']; ring
          have hbound : (1 / 2 : ℝ) * Real.logb 2 (1 + p k 0 / 2) - phiVal * p k 0 ≤
              1 / 2 - 2 * phiVal := by rw [Real.logb]; linarith
          dsimp [nuStar, phiStar, cfg]; linarith
    have htot := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hslot_le k
    rw [← Finset.sum_add_distrib]
    have hrhs : (∑ k : Fin 2, (phiVal + a k 0 * (1 / 2 - 2 * phiVal))) =
        2 * phiVal + (∑ k : Fin 2, a k 0) * (1 / 2 - 2 * phiVal) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; ring
    have haM0' : ∑ k : Fin 2, a k 0 ≤ 1 := by simpa [cfg] using haM 0
    nlinarith
  have hsingle_ok : ∀ (c : ℝ) (hc : 0 ≤ c) (j₀ : Fin 2),
      let aj : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = j₀ then 1 else 0
      let pj : Fin 2 → Fin 1 → ℝ := fun k _ ↦ if k = j₀ then c else 0
      IsBinarySchedule aj ∧ (∀ n : Fin 1, ∑ k : Fin 2, aj k n ≤ (cfg.M : ℝ)) ∧
        (∀ k n, 0 ≤ pj k n) ∧ ∀ nu phi : Fin 2 → ℝ, lagrangian2 cfg q pj aj 0 nu phi =
          nu j₀ * Real.logb 2 (1 + c / 2) + (phi 0 + phi 1 - phi j₀ * c) := by
    intro c hc j₀ aj pj
    refine ⟨isBinarySchedule_def _ |>.mpr fun k _ ↦ by dsimp [aj]; split_ifs <;> simp,
      fun _ ↦ by fin_cases j₀ <;> simp [aj, cfg],
      fun k _ ↦ by dsimp [pj]; split_ifs <;> linarith, fun nu phi ↦ ?_⟩
    have hact : activeUsers (fun k ↦ aj k 0) = {j₀} := by
      ext k; simp only [mem_activeUsers_iff, Finset.mem_singleton, aj]
      split_ifs with h <;> simp [h]
    have hmux : muxGain cfg.M (numActiveUsers fun k ↦ aj k 0) = 1 := by
      change muxGain 1 (numActiveUsers fun k ↦ aj k 0) = 1
      rw [numActiveUsers_apply, hact, Finset.card_singleton, muxGain_one, Nat.cast_one]
    rw [lagrangian2_def]; simp only [mul_zero, zero_add, approxAvgRate_apply, Fin.sum_univ_one,
      approxSlotRate_apply, Nat.cast_one, div_one, one_mul]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hmux, hden2 0, hden2 1]
    fin_cases j₀ <;> · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, aj, pj, cfg, ↓reduceIte,
      one_ne_zero, zero_ne_one, zero_mul, one_mul, mul_one, mul_zero]; ring
  obtain ⟨ha₁_bin, ha₁_M, hp₁_nonneg, hlag1_eq⟩ := hsingle_ok 2 (by norm_num) 0
  obtain ⟨ha₂_bin, ha₂_M, hp₂_nonneg, hlag2_eq⟩ := hsingle_ok 2 (by norm_num) 1
  have hlag1_val : lagrangian2 cfg q p₁ a₁ 0 nuStar phiStar = 1 / 2 := by
    rw [hlag1_eq, show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    simp [nuStar, phiStar]; ring
  have hlag2_val : lagrangian2 cfg q p₂ a₂ 0 nuStar phiStar = 1 / 2 := by
    rw [hlag2_eq, show (1 : ℝ) + 2 / 2 = 2 by norm_num, Real.logb_self_eq_one one_lt_two]
    simp [nuStar, phiStar]; ring
  have hbdd_star : BddAbove {v : ℝ | ∃ (p a : Fin 2 → Fin 1 → ℝ),
      IsBinarySchedule a ∧ (∀ n : Fin 1, ∑ k : Fin 2, a k n ≤ (cfg.M : ℝ)) ∧
      (∀ k n, 0 ≤ p k n) ∧ v = lagrangian2 cfg q p a 0 nuStar phiStar} :=
    ⟨1 / 2, by rintro _ ⟨p, a, ha, haM, hp, rfl⟩; exact hlag_le p a ha haM hp⟩
  have hdual_star : dualFunc2 cfg q nuStar phiStar = 1 / 2 := le_antisymm
    (csSup_le (dualFunc2_nonempty cfg q nuStar phiStar)
      (by rintro _ ⟨p, a, ha, haM, hp, rfl⟩; exact hlag_le p a ha haM hp))
    (le_csSup hbdd_star ⟨p₁, a₁, ha₁_bin, ha₁_M, hp₁_nonneg, hlag1_val.symm⟩)
  refine ⟨cfg, q, nuStar, phiStar, a₁, a₂, p₁, p₂,
    fun heq ↦ by have := congrFun (congrFun heq 0) 0; norm_num [a₁, a₂] at this,
    ⟨by simp [nuStar], fun _ ↦ by norm_num [nuStar], fun _ ↦ hphiPos.le⟩, fun _ ↦ hphiPos, ?_,
    hdual_star.trans hlag1_val.symm, hdual_star.trans hlag2_val.symm, ?_, ?_,
    mul_pos (by norm_num) (Real.logb_pos one_lt_two (by norm_num))⟩
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, hgain_val 0, hgain_val 1]; simp [a₁, a₂]
  · intro a p r hfeas
    rw [isFeasibleP3_def, isFeasibleP2_def, isBinarySchedule_def] at hfeas
    rcases hfeas with ⟨hrate, haM, habin, _, _⟩
    have hsum := haM 0; rw [Fin.sum_univ_two, show (cfg.M : ℝ) = 1 by norm_num [cfg]] at hsum
    have hzeroRate : ∀ k : Fin 2, a k 0 = 0 → r ≤ 0 := fun k hak ↦ by
      have hk := hrate k
      rw [approxAvgRate_apply, Fin.sum_univ_one, approxSlotRate_apply, hak] at hk
      linarith
    rcases habin 0 0 with ha0 | ha0 <;> rcases habin 1 0 with ha1 | ha1
    · exact hzeroRate 0 ha0
    · exact hzeroRate 0 ha0
    · exact hzeroRate 1 ha1
    · linarith
  · intro nu phi hdual hphi
    have hbdd := dualFunc2_bddAbove cfg q (by norm_num [cfg]) (by norm_num [cfg])
      (fun _ ↦ by norm_num [cfg]) hdual.2.1 hphi
    have hsum : nu 0 + nu 1 = 1 := by simpa [Fin.sum_univ_two] using hdual.1
    have hpos_log : 0 < Real.logb 2 (3 / 2) := Real.logb_pos one_lt_two (by norm_num)
    have hcase : ∀ j₀ : Fin 2, 1 / 2 ≤ nu j₀ →
        (1 / 2 : ℝ) * Real.logb 2 (3 / 2) ≤ dualFunc2 cfg q nu phi := fun j₀ hnuj ↦ by
      obtain ⟨haj_bin, haj_M, hpj_nonneg, hlag_eq⟩ := hsingle_ok 1 zero_le_one j₀
      have hlag_lb : (1 / 2 : ℝ) * Real.logb 2 (3 / 2) ≤ lagrangian2 cfg q
          (fun k _ ↦ if k = j₀ then 1 else 0) (fun k _ ↦ if k = j₀ then 1 else 0) 0 nu phi := by
        rw [hlag_eq, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
        fin_cases j₀ <;> dsimp at * <;> nlinarith [(hphi 0).le, (hphi 1).le]
      exact hlag_lb.trans (le_csSup hbdd ⟨_, _, haj_bin, haj_M, hpj_nonneg, rfl⟩)
    rcases le_total (1 / 2 : ℝ) (nu 0) with h0 | h0
    · exact hcase 0 h0
    · exact hcase 1 (by linarith)

end Papers.arxiv_2002_09849
