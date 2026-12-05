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
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Multi-Antenna UAV Data Harvesting: SCA Trajectory Optimization, BCD Convergence & Propulsion

Formalization of Lemma 1, problem `(P4.1)`, Algorithm 2 (BCD + SCA monotone convergence), Section V
propulsion energy properties (eq. (38)), and a joint non-vacuity witness on a non-degenerate
multi-antenna WSN in *Multi-Antenna UAV Data Harvesting: Joint Trajectory and Communication
Optimization* by Jingwei Zhang, Yong Zeng, and Rui Zhang (`arXiv:2002.09849v1`, Section IV-C &
Section V).

All declarations live in `namespace Papers.arxiv_2002_09849` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Lemma 1 (SCA lower bound) and convex subproblem `(P4.1)` (`Section IV-C`, eqs. (34a)–(37))**:
  - `scaCoeff`, `scaLowerBoundSlotRate`, `lemma1_sca_tight_at_basepoint`, `convexOn_scaKernel`,
    `lemma1_sca_lower_bound`: exact first-order global concave lower bound on `r_k[n]`.
  - `scaLowerBoundAvgRate`, `IsFeasibleP41`, `IsOptimalP41`, `concaveOn_scaLowerBoundSlotRate`,
    `convex_isFeasibleP41`: convexity of the `(P4.1)` feasible set.
- **Algorithm 2 (BCD + SCA) monotone convergence (`Section IV-C`, lines 668–686)**:
  - `IsAlgorithm2Step`, `algorithm2_step_preserves_feasibleP1`, `feasibleP1_rate_le_bound`,
    `algorithm2_step_monotone`, `algorithm2_sequence_converges`.
- **Propulsion energy properties (`Section V`) and joint non-vacuity witness**:
  - `propulsionPower_ge_bladeProfile`, `propulsionPower_pos`, `propulsionEnergy_ge_bladeProfile`,
    `propulsionEnergy_hover`, `propulsionPower_lt_hover_at_moderate_speed`,
    `propulsionEnergy_lt_hover_counterexample`, `feasibleP1_mono_Pbar`,
    `joint_nonvacuity_multiAntenna_wsn`.
-/

public section

namespace Papers.arxiv_2002_09849

open scoped BigOperators

private theorem muxGain_nonneg_and_le_sca {M Kn : ℕ} (hKn : (Kn : ℝ) ≤ (M : ℝ)) :
    0 ≤ muxGain M Kn ∧ muxGain M Kn ≤ (M : ℝ) := by
  rw [muxGain_def]; split_ifs
  · exact ⟨le_rfl, Nat.cast_nonneg M⟩
  · exact ⟨Nat.cast_nonneg M, le_rfl⟩
  · constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Kn]

private theorem approxSlotRate_le_logb_bound_sca {K N : ℕ} (cfg : SystemConfig K N)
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
  have hmux := muxGain_nonneg_and_le_sca hKn_le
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

/-! ### 1. Lemma 1 (SCA Global Concave Lower Bound) and Problem (P4.1) (eqs. (34a)–(37)) -/

/-- Successive convex approximation (SCA) slope coefficient `ϑ^j_k[n]` in Lemma 1 (eq. (36)). -/
noncomputable def scaCoeff (a eps α z : ℝ) (d qBase : PlanePos) : ℝ :=
  a * Real.logb 2 (Real.exp 1) * eps * (α / 2) /
    ((z ^ 2 + ‖qBase - d‖ ^ 2) * ((z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2) + eps))

@[simp, grind =]
theorem scaCoeff_def (a eps α z : ℝ) (d qBase : PlanePos) :
    scaCoeff a eps α z d qBase = a * Real.logb 2 (Real.exp 1) * eps * (α / 2) /
      ((z ^ 2 + ‖qBase - d‖ ^ 2) * ((z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2) + eps)) := by rfl

/-- Nonnegativity of `scaCoeff` when `0 ≤ a`, `0 ≤ eps`, and `0 ≤ α`. -/
theorem scaCoeff_nonneg {a eps α : ℝ} (ha : 0 ≤ a) (heps : 0 ≤ eps) (hα : 0 ≤ α)
    (z : ℝ) (d qBase : PlanePos) : 0 ≤ scaCoeff a eps α z d qBase := by
  rw [scaCoeff_def]
  have hlog2e : 0 ≤ Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp]; exact div_nonneg zero_le_one (Real.log_pos one_lt_two).le
  have hbase : 0 ≤ z ^ 2 + ‖qBase - d‖ ^ 2 := by positivity
  have hrpow : 0 ≤ (z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2) := Real.rpow_nonneg hbase _
  exact div_nonneg (by positivity) (mul_nonneg hbase (by linarith))

/-- SCA concave lower-bound slot rate `r^{lb}_k[n]` around base trajectory point `qBase`
(Section IV-C, eq. (35)). -/
noncomputable def scaLowerBoundSlotRate (a eps α z : ℝ) (d qBase q : PlanePos) : ℝ :=
  a * Real.logb 2 (1 + eps / (z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2)) -
    scaCoeff a eps α z d qBase * (‖q - d‖ ^ 2 - ‖qBase - d‖ ^ 2)

@[simp, grind =]
theorem scaLowerBoundSlotRate_def (a eps α z : ℝ) (d qBase q : PlanePos) :
    scaLowerBoundSlotRate a eps α z d qBase q =
      a * Real.logb 2 (1 + eps / (z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2)) -
        scaCoeff a eps α z d qBase * (‖q - d‖ ^ 2 - ‖qBase - d‖ ^ 2) := by rfl

/-- Tightness of the SCA lower bound at the base trajectory point `q = qBase`. -/
theorem lemma1_sca_tight_at_basepoint (a eps α z : ℝ) (d qBase : PlanePos) :
    scaLowerBoundSlotRate a eps α z d qBase qBase =
      a * Real.logb 2 (1 + eps / (z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2)) := by
  simp [scaLowerBoundSlotRate_def]

private theorem scaKernel_hasDerivAt_of_nonneg {eps α z u : ℝ} (heps : 0 ≤ eps)
    (hu : -(z ^ 2) < u) :
    HasDerivAt (fun x ↦ Real.logb 2 (1 + eps / (z ^ 2 + x) ^ (α / 2)))
      (-(Real.logb 2 (Real.exp 1) * eps * (α / 2) /
        ((z ^ 2 + u) * ((z ^ 2 + u) ^ (α / 2) + eps)))) u := by
  have hs_pos : 0 < z ^ 2 + u := by linarith
  have hs_rpow : 0 < (z ^ 2 + u) ^ (α / 2) := Real.rpow_pos_of_pos hs_pos _
  have harg_pos : 0 < 1 + eps / (z ^ 2 + u) ^ (α / 2) := by positivity
  have h1 : HasDerivAt (fun x ↦ z ^ 2 + x) 1 u :=
    by simpa using (hasDerivAt_id u).const_add (z ^ 2)
  have h3 : HasDerivAt (fun x ↦ 1 + eps * (z ^ 2 + x) ^ (-(α / 2)))
      (eps * (1 * (-(α / 2)) * (z ^ 2 + u) ^ (-(α / 2) - 1))) u := by
    simpa using ((h1.rpow_const (p := -(α / 2)) (Or.inl hs_pos.ne')).const_mul eps).const_add 1
  have heq : (fun x ↦ 1 + eps / (z ^ 2 + x) ^ (α / 2)) =ᶠ[nhds u]
      (fun x ↦ 1 + eps * (z ^ 2 + x) ^ (-(α / 2))) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hu) fun x hx ↦ by
      rw [div_eq_mul_inv, Real.rpow_neg (by linarith [Set.mem_Ioi.mp hx] : 0 ≤ z ^ 2 + x)]
  have h5 := ((h3.congr_of_eventuallyEq heq).log harg_pos.ne').div_const (Real.log 2)
  have hderiv_eq : (eps * (1 * (-(α / 2)) * (z ^ 2 + u) ^ (-(α / 2) - 1)) /
      (1 + eps / (z ^ 2 + u) ^ (α / 2))) / Real.log 2 =
      -(Real.logb 2 (Real.exp 1) * eps * (α / 2) /
        ((z ^ 2 + u) * ((z ^ 2 + u) ^ (α / 2) + eps))) := by
    have hrpow_sub : (z ^ 2 + u) ^ (-(α / 2) - 1) = ((z ^ 2 + u) ^ (α / 2) * (z ^ 2 + u))⁻¹ := by
      rw [show -(α / 2) - 1 = -(α / 2 + 1) by ring, Real.rpow_neg hs_pos.le,
        Real.rpow_add hs_pos, Real.rpow_one]
    have hdenom_pos : 0 < (z ^ 2 + u) ^ (α / 2) + eps := by positivity
    rw [hrpow_sub, show Real.logb 2 (Real.exp 1) = 1 / Real.log 2 by rw [Real.logb, Real.log_exp]]
    field_simp [hs_pos.ne', hs_rpow.ne', hdenom_pos.ne', (Real.log_pos one_lt_two).ne']
  exact hderiv_eq ▸ h5

/-- Convexity of `u ↦ log₂(1 + ε / (z² + u)^{α/2})` on `[0, ∞)` when `0 ≤ ε`, `0 ≤ α`, `z ≠ 0`. -/
theorem convexOn_scaKernel {eps α z : ℝ} (heps : 0 ≤ eps) (hα : 0 ≤ α) (hz : z ≠ 0) :
    ConvexOn ℝ (Set.Ici 0) (fun u ↦ Real.logb 2 (1 + eps / (z ^ 2 + u) ^ (α / 2))) := by
  let D : Set ℝ := Set.Ioi (-(z ^ 2))
  let φ : ℝ → ℝ := fun u ↦ Real.logb 2 (1 + eps / (z ^ 2 + u) ^ (α / 2))
  let φ' : ℝ → ℝ := fun u ↦ -(Real.logb 2 (Real.exp 1) * eps * (α / 2) /
    ((z ^ 2 + u) * ((z ^ 2 + u) ^ (α / 2) + eps)))
  have hderiv : ∀ u ∈ D, HasDerivAt φ (φ' u) u := fun u hu ↦ scaKernel_hasDerivAt_of_nonneg heps hu
  have hdiff : DifferentiableOn ℝ φ D :=
    fun u hu ↦ (hderiv u hu).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (deriv φ) D := by
    intro u₁ hu₁ u₂ hu₂ hle
    rw [(hderiv u₁ hu₁).deriv, (hderiv u₂ hu₂).deriv]; dsimp [φ']; rw [neg_le_neg_iff]
    have hs1 : 0 < z ^ 2 + u₁ := by linarith [Set.mem_Ioi.mp hu₁]
    have hs2 : 0 < z ^ 2 + u₂ := by linarith [Set.mem_Ioi.mp hu₂]
    have hr1 : 0 < (z ^ 2 + u₁) ^ (α / 2) := Real.rpow_pos_of_pos hs1 _
    have hr12 : (z ^ 2 + u₁) ^ (α / 2) ≤ (z ^ 2 + u₂) ^ (α / 2) :=
      Real.rpow_le_rpow hs1.le (by linarith) (by positivity)
    have hden1 : 0 < (z ^ 2 + u₁) * ((z ^ 2 + u₁) ^ (α / 2) + eps) := by positivity
    have hden12 : (z ^ 2 + u₁) * ((z ^ 2 + u₁) ^ (α / 2) + eps) ≤
        (z ^ 2 + u₂) * ((z ^ 2 + u₂) ^ (α / 2) + eps) := by gcongr
    have hlog2e : 0 ≤ Real.logb 2 (Real.exp 1) := by
      rw [Real.logb, Real.log_exp]; exact div_nonneg zero_le_one (Real.log_pos one_lt_two).le
    exact div_le_div_of_nonneg_left (by positivity) hden1 hden12
  have hconvD : ConvexOn ℝ D φ := MonotoneOn.convexOn_of_deriv (convex_Ioi _) hdiff.continuousOn
    (by rw [isOpen_Ioi.interior_eq]; exact hdiff) (by rw [isOpen_Ioi.interior_eq]; exact hmono)
  exact hconvD.subset (fun u hu ↦ by
    have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
    change -(z ^ 2) < u; linarith [Set.mem_Ici.mp hu]) (convex_Ici 0)

/-- **Lemma 1** (`arXiv:2002.09849v1`, Section IV-C, eq. (35)): global concave lower bound for
the SCA surrogate `scaLowerBoundSlotRate`. -/
theorem lemma1_sca_lower_bound {a eps α z : ℝ} (ha : 0 ≤ a) (heps : 0 ≤ eps) (hα : 0 < α)
    (hz : z ≠ 0) (d qBase q : PlanePos) :
    scaLowerBoundSlotRate a eps α z d qBase q ≤
      a * Real.logb 2 (1 + eps / (z ^ 2 + ‖q - d‖ ^ 2) ^ (α / 2)) := by
  let φ : ℝ → ℝ := fun u ↦ Real.logb 2 (1 + eps / (z ^ 2 + u) ^ (α / 2))
  let φ' : ℝ → ℝ := fun u ↦ -(Real.logb 2 (Real.exp 1) * eps * (α / 2) /
    ((z ^ 2 + u) * ((z ^ 2 + u) ^ (α / 2) + eps)))
  let uBase : ℝ := ‖qBase - d‖ ^ 2; let u : ℝ := ‖q - d‖ ^ 2
  have hz2 : 0 < z ^ 2 := sq_pos_of_ne_zero hz
  have hderiv_base : HasDerivAt φ (φ' uBase) uBase :=
    scaKernel_hasDerivAt_of_nonneg heps (by dsimp [uBase]; linarith [sq_nonneg ‖qBase - d‖])
  have hconv := convexOn_scaKernel heps hα.le hz (eps := eps)
  have hineq : φ uBase + φ' uBase * (u - uBase) ≤ φ u := by
    rcases lt_trichotomy uBase u with hlt | heq | hgt
    · have hslope := hconv.le_slope_of_hasDerivAt (sq_nonneg _) (sq_nonneg _) hlt hderiv_base
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hslope; linarith
    · rw [heq]; simp
    · have hslope := hconv.slope_le_of_hasDerivAt (sq_nonneg _) (sq_nonneg _) hgt hderiv_base
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hslope; linarith
  have hmul := mul_le_mul_of_nonneg_left hineq ha
  have hrew_lhs : a * (φ uBase + φ' uBase * (u - uBase)) =
      scaLowerBoundSlotRate a eps α z d qBase q := by
    rw [scaLowerBoundSlotRate_def, scaCoeff_def]; dsimp [φ, φ', u, uBase]; ring
  rwa [hrew_lhs] at hmul

/-- Horizon-averaged SCA lower bound `(1 / N) ∑_{n=1}^N r^{lb}_k[n]` around base trajectory
`qBase` (Section IV-C, eq. (37)). -/
noncomputable def scaLowerBoundAvgRate {K N : ℕ} (cfg : SystemConfig K N)
    (a p : Fin K → Fin N → ℝ) (qBase q : Fin N → PlanePos) (k : Fin K) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N,
    scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
      cfg.α (cfg.z n) (cfg.d k) (qBase n) (q n)

@[simp, grind =]
theorem scaLowerBoundAvgRate_def {K N : ℕ} (cfg : SystemConfig K N)
    (a p : Fin K → Fin N → ℝ) (qBase q : Fin N → PlanePos) (k : Fin K) :
    scaLowerBoundAvgRate cfg a p qBase q k = (1 / (N : ℝ)) * ∑ n : Fin N,
      scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
        cfg.α (cfg.z n) (cfg.d k) (qBase n) (q n) := by rfl

/-- Feasibility of `(q, r)` for the convex SCA trajectory subproblem `(P4.1)` around `qBase`
with fixed scheduling and powers `(a, p)` (Section IV-C, eq. (37)). -/
def IsFeasibleP41 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (a p : Fin K → Fin N → ℝ)
    (qBase q : Fin N → PlanePos) (r : ℝ) : Prop :=
  (∀ k : Fin K, r ≤ scaLowerBoundAvgRate cfg a p qBase q k) ∧
    IsSpeedEndpointFeasible Vh qI qF q

theorem isFeasibleP41_def {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (a p : Fin K → Fin N → ℝ)
    (qBase q : Fin N → PlanePos) (r : ℝ) :
    IsFeasibleP41 cfg Vh qI qF a p qBase q r =
      ((∀ k : Fin K, r ≤ scaLowerBoundAvgRate cfg a p qBase q k) ∧
        IsSpeedEndpointFeasible Vh qI qF q) := by rfl

@[simp, grind =]
theorem isFeasibleP41_iff {K N : ℕ} [NeZero N] {cfg : SystemConfig K N}
    {Vh : ℝ} {qI qF : PlanePos} {a p : Fin K → Fin N → ℝ}
    {qBase q : Fin N → PlanePos} {r : ℝ} :
    IsFeasibleP41 cfg Vh qI qF a p qBase q r ↔
      (∀ k : Fin K, r ≤ scaLowerBoundAvgRate cfg a p qBase q k) ∧
        IsSpeedEndpointFeasible Vh qI qF q := by rfl

/-- Global optimality of `(q, r)` for subproblem `(P4.1)` around `qBase`. -/
def IsOptimalP41 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (a p : Fin K → Fin N → ℝ)
    (qBase q : Fin N → PlanePos) (r : ℝ) : Prop :=
  IsFeasibleP41 cfg Vh qI qF a p qBase q r ∧
    ∀ q' r', IsFeasibleP41 cfg Vh qI qF a p qBase q' r' → r' ≤ r

@[simp, grind =]
theorem isOptimalP41_iff {K N : ℕ} [NeZero N] {cfg : SystemConfig K N}
    {Vh : ℝ} {qI qF : PlanePos} {a p : Fin K → Fin N → ℝ}
    {qBase q : Fin N → PlanePos} {r : ℝ} :
    IsOptimalP41 cfg Vh qI qF a p qBase q r ↔
      IsFeasibleP41 cfg Vh qI qF a p qBase q r ∧
        ∀ q' r', IsFeasibleP41 cfg Vh qI qF a p qBase q' r' → r' ≤ r := by rfl

private theorem convexOn_planePos_norm_sq (d : PlanePos) :
    ConvexOn ℝ Set.univ (fun q : PlanePos ↦ ‖q - d‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hsub : (s • x + t • y) - d = s • (x - d) + t • (y - d) := by
    calc (s • x + t • y) - d = (s • x + t • y) - (s • d + t • d) := by
          rw [← add_smul, hst, one_smul]
      _ = (s • x - s • d) + (t • y - t • d) := by abel
      _ = s • (x - d) + t • (y - d) := by rw [smul_sub, smul_sub]
  have hsq : ∀ u v : ℝ, (s * u + t * v) ^ 2 ≤ s * u ^ 2 + t * v ^ 2 := fun u v ↦ by
    have hdiff : s * u ^ 2 + t * v ^ 2 - (s * u + t * v) ^ 2 = s * t * (u - v) ^ 2 := by
      rw [show s = 1 - t by linarith]; ring
    linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (u - v))]
  dsimp only
  rw [hsub, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linarith [hsq ((x - d) 0) ((y - d) 0), hsq ((x - d) 1) ((y - d) 1)]

/-- Concavity of `q ↦ scaLowerBoundSlotRate a eps α z d qBase q` on `PlanePos` (`ℝ²`). -/
theorem concaveOn_scaLowerBoundSlotRate {a eps α : ℝ} (ha : 0 ≤ a) (heps : 0 ≤ eps)
    (hα : 0 ≤ α) (z : ℝ) (d qBase : PlanePos) :
    ConcaveOn ℝ Set.univ (scaLowerBoundSlotRate a eps α z d qBase) := by
  have hlin := (convexOn_planePos_norm_sq d).smul (scaCoeff_nonneg ha heps hα z d qBase)
  have hconst : ConcaveOn ℝ Set.univ (fun _ : PlanePos ↦
      a * Real.logb 2 (1 + eps / (z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2)) +
        scaCoeff a eps α z d qBase * ‖qBase - d‖ ^ 2) := concaveOn_const _ convex_univ
  have heq : (fun _ : PlanePos ↦ a * Real.logb 2 (1 + eps / (z ^ 2 + ‖qBase - d‖ ^ 2) ^ (α / 2)) +
      scaCoeff a eps α z d qBase * ‖qBase - d‖ ^ 2) -
      (fun q : PlanePos ↦ scaCoeff a eps α z d qBase * ‖q - d‖ ^ 2) =
      scaLowerBoundSlotRate a eps α z d qBase := by ext q; simp [scaLowerBoundSlotRate_def]; ring
  exact heq ▸ hconst.sub hlin

/-- Convexity of the feasible set of `(P4.1)` in the joint trajectory–rate variable `(q, r)`
(Section IV-C, line 663). -/
theorem convex_isFeasibleP41 {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) {a p : Fin K → Fin N → ℝ}
    (ha : IsBinarySchedule a)
    (haM : ∀ n : Fin N, ∑ k : Fin K, a k n ≤ (cfg.M : ℝ))
    (hp : ∀ k : Fin K, ∀ n : Fin N, 0 ≤ p k n)
    (hγ : 0 ≤ cfg.γ₀) (hα : 0 ≤ cfg.α) (qBase : Fin N → PlanePos) :
    Convex ℝ {x : (Fin N → PlanePos) × ℝ | IsFeasibleP41 cfg Vh qI qF a p qBase x.1 x.2} := by
  rw [isBinarySchedule_def] at ha
  rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ s t hs ht hst
  rw [Set.mem_ofPred_eq, isFeasibleP41_iff] at h₁ h₂ ⊢
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hslot_ineq : ∀ n : Fin N,
        s * scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
            cfg.α (cfg.z n) (cfg.d k) (qBase n) (q₁ n) +
          t * scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
            cfg.α (cfg.z n) (cfg.d k) (qBase n) (q₂ n) ≤
        scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
          cfg.α (cfg.z n) (cfg.d k) (qBase n) ((s • q₁ + t • q₂) n) := fun n ↦ by
      have ha_nonneg : 0 ≤ a k n := by rcases ha k n with h0 | h1 <;> linarith
      have hKn_le : (numActiveUsers (fun j ↦ a j n) : ℝ) ≤ (cfg.M : ℝ) := by
        rw [← sum_eq_numActiveUsers_of_binary (fun j ↦ ha j n)]; exact haM n
      have heps : 0 ≤ trajectoryEps cfg.M cfg.γ₀ a p k n := by
        rw [trajectoryEps_apply]
        exact mul_nonneg (mul_nonneg (muxGain_nonneg_and_le_sca hKn_le).1 (hp k n)) hγ
      simpa [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using
        (concaveOn_scaLowerBoundSlotRate ha_nonneg heps hα (cfg.z n) (cfg.d k) (qBase n)).2
          (Set.mem_univ (q₁ n)) (Set.mem_univ (q₂ n)) hs ht hst
    have havg_ineq : s * scaLowerBoundAvgRate cfg a p qBase q₁ k +
          t * scaLowerBoundAvgRate cfg a p qBase q₂ k ≤
        scaLowerBoundAvgRate cfg a p qBase (s • q₁ + t • q₂) k := by
      simp only [scaLowerBoundAvgRate_def]
      have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hslot_ineq n
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1 / (N : ℝ)))]
    have h1r := mul_le_mul_of_nonneg_left (h₁.1 k) hs
    have h2r := mul_le_mul_of_nonneg_left (h₂.1 k) ht
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; exact le_trans (by linarith) havg_ineq
  · rw [isSpeedEndpointFeasible_iff] at *
    dsimp only at h₁ h₂
    refine ⟨fun n hn ↦ ?_, ?_, ?_⟩
    · have hdiff : (s • q₁ + t • q₂) ⟨n.val + 1, hn⟩ - (s • q₁ + t • q₂) n =
          s • (q₁ ⟨n.val + 1, hn⟩ - q₁ n) + t • (q₂ ⟨n.val + 1, hn⟩ - q₂ n) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
      calc ‖(s • q₁ + t • q₂) ⟨n.val + 1, hn⟩ - (s • q₁ + t • q₂) n‖
          ≤ ‖s • (q₁ ⟨n.val + 1, hn⟩ - q₁ n)‖ + ‖t • (q₂ ⟨n.val + 1, hn⟩ - q₂ n)‖ := by
              rw [hdiff]; exact norm_add_le _ _
        _ = s * ‖q₁ ⟨n.val + 1, hn⟩ - q₁ n‖ + t * ‖q₂ ⟨n.val + 1, hn⟩ - q₂ n‖ := by
              simp [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        _ ≤ s * Vh + t * Vh := by
              linarith [mul_le_mul_of_nonneg_left (h₁.2.1 n hn) hs,
                mul_le_mul_of_nonneg_left (h₂.2.1 n hn) ht]
        _ = Vh := by rw [← add_mul, hst, one_mul]
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      rw [h₁.2.2.1, h₂.2.2.1, ← add_smul, hst, one_smul]
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply]
      rw [h₁.2.2.2, h₂.2.2.2, ← add_smul, hst, one_smul]

/-! ### 2. Algorithm 2 (BCD + SCA) Monotone Convergence (Section IV-C, lines 668–686) -/

/-- One block-coordinate descent (BCD) + SCA iteration of Algorithm 2:
starting from trajectory `qPrev`, solve `(P3)` optimally at `qPrev` to obtain `(aNext, pNext)`,
solve `(P4.1)` optimally around `qPrev` with `(aNext, pNext)` to obtain `qNext`, and update
`rNext = min_k r̄_k(qNext, aNext, pNext)` (Section IV-C, Algorithm 2, lines 678–685). -/
def IsAlgorithm2Step {K N : ℕ} [NeZero K] [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos)
    (qPrev qNext : Fin N → PlanePos) (aNext pNext : Fin K → Fin N → ℝ) (rNext : ℝ) : Prop :=
  ∃ rMid rLb : ℝ,
    IsOptimalP3 cfg qPrev aNext pNext rMid ∧
    IsOptimalP41 cfg Vh qI qF aNext pNext qPrev qNext rLb ∧
    rNext = Finset.univ.inf' Finset.univ_nonempty
      (fun k ↦ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qNext aNext pNext k)

theorem isAlgorithm2Step_def {K N : ℕ} [NeZero K] [NeZero N] (cfg : SystemConfig K N)
    (Vh : ℝ) (qI qF : PlanePos) (qPrev qNext : Fin N → PlanePos)
    (aNext pNext : Fin K → Fin N → ℝ) (rNext : ℝ) :
    IsAlgorithm2Step cfg Vh qI qF qPrev qNext aNext pNext rNext = ∃ rMid rLb : ℝ,
      IsOptimalP3 cfg qPrev aNext pNext rMid ∧
      IsOptimalP41 cfg Vh qI qF aNext pNext qPrev qNext rLb ∧
      rNext = Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qNext aNext pNext k) := by rfl

@[simp, grind =]
theorem isAlgorithm2Step_iff {K N : ℕ} [NeZero K] [NeZero N] {cfg : SystemConfig K N}
    {Vh : ℝ} {qI qF : PlanePos} {qPrev qNext : Fin N → PlanePos}
    {aNext pNext : Fin K → Fin N → ℝ} {rNext : ℝ} :
    IsAlgorithm2Step cfg Vh qI qF qPrev qNext aNext pNext rNext ↔ ∃ rMid rLb : ℝ,
      IsOptimalP3 cfg qPrev aNext pNext rMid ∧
      IsOptimalP41 cfg Vh qI qF aNext pNext qPrev qNext rLb ∧
      rNext = Finset.univ.inf' Finset.univ_nonempty
        (fun k ↦ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qNext aNext pNext k) := by rfl

/-- Every iterate produced by `IsAlgorithm2Step` is primal feasible for `(P1)`. -/
theorem algorithm2_step_preserves_feasibleP1 {K N : ℕ} [NeZero K] [NeZero N]
    {cfg : SystemConfig K N} {Vh : ℝ} {qI qF : PlanePos}
    {qPrev qNext : Fin N → PlanePos} {aNext pNext : Fin K → Fin N → ℝ} {rNext : ℝ}
    (hstep : IsAlgorithm2Step cfg Vh qI qF qPrev qNext aNext pNext rNext) :
    IsFeasibleP1 cfg Vh qI qF qNext aNext pNext rNext := by
  rcases hstep with ⟨rMid, rLb, hOptP3, hOptP41, hrNext⟩
  rw [isOptimalP3_def, isFeasibleP3_def, isFeasibleP2_iff] at hOptP3
  rw [isOptimalP41_iff, isFeasibleP41_iff] at hOptP41
  rw [isFeasibleP1_iff, isFeasibleP2_iff]
  exact ⟨⟨fun k ↦ hrNext ▸ Finset.inf'_le _ (Finset.mem_univ k),
    hOptP3.1.2.1, hOptP3.1.2.2.1, hOptP3.1.2.2.2.1, hOptP3.1.2.2.2.2⟩, hOptP41.1.2⟩

/-- Uniform objective upper bound for any `(P1)`-feasible point when `K ≥ 1`, `N ≥ 1`, `z n ≠ 0`,
`0 ≤ α`, and `0 ≤ γ₀`. -/
theorem feasibleP1_rate_le_bound {K N : ℕ} [NeZero K] [NeZero N] (cfg : SystemConfig K N)
    {Vh : ℝ} {qI qF : PlanePos} {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ}
    (hz : ∀ n : Fin N, cfg.z n ≠ 0) (hα : 0 ≤ cfg.α) (hγ : 0 ≤ cfg.γ₀)
    (hfeas : IsFeasibleP1 cfg Vh qI qF q a p r) :
    r ≤ (1 / (N : ℝ)) * ∑ n : Fin N,
      Real.logb 2 (1 + (cfg.M : ℝ) * ((N : ℝ) * cfg.Pbar) * cfg.γ₀ /
        (cfg.z n ^ 2) ^ (cfg.α / 2)) := by
  rw [isFeasibleP1_iff, isFeasibleP2_iff, isBinarySchedule_def] at hfeas
  let k₀ : Fin K := ⟨0, NeZero.pos K⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hslot_le : ∀ n : Fin N,
      approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k₀ n ≤
        Real.logb 2 (1 + (cfg.M : ℝ) * ((N : ℝ) * cfg.Pbar) * cfg.γ₀ /
          (cfg.z n ^ 2) ^ (cfg.α / 2)) := fun n ↦ by
    have hsum_le : ∑ m : Fin N, p k₀ m ≤ (N : ℝ) * cfg.Pbar := by
      have hmul := mul_le_mul_of_nonneg_left (hfeas.1.2.2.2.1 k₀) hNpos.le
      have : (N : ℝ) * ((1 / (N : ℝ)) * ∑ m : Fin N, p k₀ m) = ∑ m : Fin N, p k₀ m := by
        field_simp [hNpos.ne']
      linarith
    have hp_le : p k₀ n ≤ (N : ℝ) * cfg.Pbar :=
      (Finset.single_le_sum (fun m _ ↦ hfeas.1.2.2.2.2 k₀ m) (Finset.mem_univ n)).trans hsum_le
    have hdenom_pos : 0 < (cfg.z n ^ 2) ^ (cfg.α / 2) :=
      Real.rpow_pos_of_pos (sq_pos_of_ne_zero (hz n)) _
    have hsnr_nonneg : 0 ≤ (cfg.M : ℝ) * p k₀ n * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hfeas.1.2.2.2.2 k₀ n)) hγ)
        hdenom_pos.le
    have hsnr_le : (cfg.M : ℝ) * p k₀ n * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2) ≤
        (cfg.M : ℝ) * ((N : ℝ) * cfg.Pbar) * cfg.γ₀ / (cfg.z n ^ 2) ^ (cfg.α / 2) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le (Nat.cast_nonneg _)) hγ)
        hdenom_pos.le
    exact (approxSlotRate_le_logb_bound_sca cfg q hfeas.1.2.2.1 hfeas.1.2.1 hfeas.1.2.2.2.2
      hγ hα hz k₀ n).trans (Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith))
  calc r ≤ approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k₀ := hfeas.1.1 k₀
    _ = (1 / (N : ℝ)) * ∑ n : Fin N, approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k₀ n :=
        approxAvgRate_def _ _ _ _ _ _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hslot_le n) (by positivity)

/-- Monotonicity of a single Algorithm 2 (BCD + SCA) step: `rPrev ≤ rNext` whenever the previous
iterate `(qPrev, aPrev, pPrev, rPrev)` is feasible for `(P1)`, `z[n] ≠ 0`, `α > 0`, and `γ₀ ≥ 0`
(Section IV-C, Algorithm 2). -/
theorem algorithm2_step_monotone {K N : ℕ} [NeZero K] [NeZero N] (cfg : SystemConfig K N)
    {Vh : ℝ} {qI qF : PlanePos}
    {qPrev : Fin N → PlanePos} {aPrev pPrev : Fin K → Fin N → ℝ} {rPrev : ℝ}
    {qNext : Fin N → PlanePos} {aNext pNext : Fin K → Fin N → ℝ} {rNext : ℝ}
    (hz : ∀ n : Fin N, cfg.z n ≠ 0) (hα : 0 < cfg.α) (hγ : 0 ≤ cfg.γ₀)
    (hfeasPrev : IsFeasibleP1 cfg Vh qI qF qPrev aPrev pPrev rPrev)
    (hstep : IsAlgorithm2Step cfg Vh qI qF qPrev qNext aNext pNext rNext) :
    rPrev ≤ rNext := by
  rcases hstep with ⟨rMid, rLb, hOptP3, hOptP41, hrNext⟩
  rw [isFeasibleP1_iff] at hfeasPrev; rw [isOptimalP3_def, isFeasibleP3_def] at hOptP3
  rw [isOptimalP41_iff] at hOptP41
  have h1 : rPrev ≤ rMid :=
    hOptP3.2 aPrev pPrev rPrev ((isFeasibleP3_def cfg qPrev aPrev pPrev rPrev).mpr hfeasPrev.1)
  have hP41_prev : IsFeasibleP41 cfg Vh qI qF aNext pNext qPrev qPrev rMid := by
    rw [isFeasibleP41_iff]
    refine ⟨fun k ↦ ?_, hfeasPrev.2⟩
    have heq : scaLowerBoundAvgRate cfg aNext pNext qPrev qPrev k =
        approxAvgRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z qPrev aNext pNext k := by
      simp only [scaLowerBoundAvgRate_def, approxAvgRate_apply, approxSlotRate_apply,
        trajectoryEps_apply, lemma1_sca_tight_at_basepoint]
    rw [heq]; rw [isFeasibleP2_iff] at hOptP3; exact hOptP3.1.1 k
  have h2 : rMid ≤ rLb := hOptP41.2 qPrev rMid hP41_prev
  have h3 : rLb ≤ rNext := by
    rw [hrNext]
    refine Finset.le_inf' _ _ fun k _ ↦ (hOptP41.1.1 k).trans ?_
    rw [scaLowerBoundAvgRate_def, approxAvgRate_apply]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
    rw [isFeasibleP2_iff, isBinarySchedule_def] at hOptP3
    have ha_bin := hOptP3.1.2.2.1
    have ha_nonneg : 0 ≤ aNext k n := by rcases ha_bin k n with h0 | h1 <;> linarith
    have hKn_le : (numActiveUsers (fun j ↦ aNext j n) : ℝ) ≤ (cfg.M : ℝ) := by
      rw [← sum_eq_numActiveUsers_of_binary (fun j ↦ ha_bin j n)]; exact hOptP3.1.2.1 n
    have heps : 0 ≤ trajectoryEps cfg.M cfg.γ₀ aNext pNext k n := by
      rw [trajectoryEps_apply]
      exact mul_nonneg (mul_nonneg (muxGain_nonneg_and_le_sca hKn_le).1 (hOptP3.1.2.2.2.2 k n)) hγ
    simpa [approxSlotRate_apply, trajectoryEps_apply] using
      lemma1_sca_lower_bound ha_nonneg heps hα (hz n) (cfg.d k) (qPrev n) (qNext n)
  exact h1.trans (h2.trans h3)

/-- Monotone convergence of Algorithm 2 (BCD + SCA): any sequence `(q_j, a_j, p_j, r_j)` generated
by `IsAlgorithm2Step` from an initially `(P1)`-feasible point produces monotone non-decreasing,
bounded-above objectives `r_j` converging to `⨆ j, r j` (Section IV-C, line 684). -/
theorem algorithm2_sequence_converges {K N : ℕ} [NeZero K] [NeZero N] (cfg : SystemConfig K N)
    {Vh : ℝ} {qI qF : PlanePos}
    (q : ℕ → Fin N → PlanePos) (a p : ℕ → Fin K → Fin N → ℝ) (r : ℕ → ℝ)
    (hz : ∀ n : Fin N, cfg.z n ≠ 0) (hα : 0 < cfg.α) (hγ : 0 ≤ cfg.γ₀)
    (hinit : IsFeasibleP1 cfg Vh qI qF (q 0) (a 0) (p 0) (r 0))
    (hstep : ∀ j : ℕ, IsAlgorithm2Step cfg Vh qI qF (q j) (q (j + 1)) (a (j + 1)) (p (j + 1))
      (r (j + 1))) :
    Monotone r ∧ BddAbove (Set.range r) ∧ Filter.Tendsto r Filter.atTop (nhds (⨆ j, r j)) := by
  have hfeas : ∀ j : ℕ, IsFeasibleP1 cfg Vh qI qF (q j) (a j) (p j) (r j)
    | 0 => hinit
    | j + 1 => algorithm2_step_preserves_feasibleP1 (hstep j)
  have hmono : Monotone r := monotone_nat_of_le_succ fun j ↦
    algorithm2_step_monotone cfg hz hα hγ (hfeas j) (hstep j)
  have hbdd : BddAbove (Set.range r) :=
    ⟨(1 / (N : ℝ)) * ∑ n : Fin N, Real.logb 2 (1 + (cfg.M : ℝ) * ((N : ℝ) * cfg.Pbar) * cfg.γ₀ /
      (cfg.z n ^ 2) ^ (cfg.α / 2)),
      by rintro _ ⟨j, rfl⟩; exact feasibleP1_rate_le_bound cfg hz hα.le hγ (hfeas j)⟩
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono hbdd⟩

/-! ### 3. Propulsion Energy Properties (Section V, eq. (38)) and Joint Non-Vacuity -/

/-- Universal blade-profile lower bound `prm.P₀ ≤ propulsionPower prm v` for `v ≥ 0`. -/
theorem propulsionPower_ge_bladeProfile (prm : PropulsionParams)
    (hP₀ : 0 ≤ prm.P₀) (hPᵢ : 0 ≤ prm.Pᵢ) (hd₁ : 0 ≤ prm.d₁)
    (hρ : 0 ≤ prm.ρ) (hs : 0 ≤ prm.s) (hA : 0 ≤ prm.A) {v : ℝ} (hv : 0 ≤ v) :
    prm.P₀ ≤ propulsionPower prm v := by
  rw [propulsionPower_def]
  have h1 : prm.P₀ ≤ prm.P₀ * (1 + 3 * v ^ 2 / prm.Utip ^ 2) := by
    nlinarith [show 0 ≤ 3 * v ^ 2 / prm.Utip ^ 2 by positivity]
  have h2 := mul_nonneg hPᵢ (Real.sqrt_nonneg
    (Real.sqrt (1 + v ^ 4 / (4 * prm.v₀ ^ 4)) - v ^ 2 / (2 * prm.v₀ ^ 2)))
  have h3 : 0 ≤ (1 / 2) * prm.d₁ * prm.ρ * prm.s * prm.A * v ^ 3 := by positivity
  linarith

/-- Strict positivity of rotary-wing UAV propulsion power `propulsionPower prm v` for `v ≥ 0`
whenever `0 < prm.P₀` and the remaining physical parameters are nonnegative
(Section V, eq. (38)). -/
theorem propulsionPower_pos (prm : PropulsionParams)
    (hP₀ : 0 < prm.P₀) (hPᵢ : 0 ≤ prm.Pᵢ) (hd₁ : 0 ≤ prm.d₁)
    (hρ : 0 ≤ prm.ρ) (hs : 0 ≤ prm.s) (hA : 0 ≤ prm.A) {v : ℝ} (hv : 0 ≤ v) :
    0 < propulsionPower prm v :=
  lt_of_lt_of_le hP₀ (propulsionPower_ge_bladeProfile prm hP₀.le hPᵢ hd₁ hρ hs hA hv)

/-- Universal blade-profile energy lower bound `(N : ℝ) * δ * prm.P₀ ≤ propulsionEnergy prm δ q`
for any trajectory `q` when `0 ≤ δ` and physical parameters are nonnegative. -/
theorem propulsionEnergy_ge_bladeProfile {N : ℕ} (prm : PropulsionParams)
    (hP₀ : 0 ≤ prm.P₀) (hPᵢ : 0 ≤ prm.Pᵢ) (hd₁ : 0 ≤ prm.d₁)
    (hρ : 0 ≤ prm.ρ) (hs : 0 ≤ prm.s) (hA : 0 ≤ prm.A) {δ : ℝ} (hδ : 0 ≤ δ)
    (q : Fin (N + 1) → PlanePos) :
    (N : ℝ) * δ * prm.P₀ ≤ propulsionEnergy prm δ q := by
  rw [propulsionEnergy_def, show (N : ℝ) * δ * prm.P₀ = ∑ _n : Fin N, δ * prm.P₀ by
    simp [mul_assoc]]
  refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
    (propulsionPower_ge_bladeProfile prm hP₀ hPᵢ hd₁ hρ hs hA
      (by rw [uavHorizSpeed_apply]; exact div_nonneg (norm_nonneg _) hδ)) hδ

/-- Exact propulsion energy `(N : ℝ) * δ * (prm.P₀ + prm.Pᵢ)` when the UAV hovers at a constant
location `q₀` (`uavHorizSpeed = 0`). -/
theorem propulsionEnergy_hover {N : ℕ} (prm : PropulsionParams) (δ : ℝ) (q₀ : PlanePos) :
    propulsionEnergy prm δ (fun _ : Fin (N + 1) ↦ q₀) = (N : ℝ) * δ * (prm.P₀ + prm.Pᵢ) := by
  simp [propulsionEnergy_def, uavHorizSpeed_apply, propulsionPower_zero, mul_assoc]

/-- Translational lift phenomenon (eq. (38)): at moderate forward speed (`v = 5` m/s under the
Section V parameters), induced-power reduction causes total propulsion power to be strictly less
than hovering power `P₀ + Pᵢ` (showing `(N * δ) * (P₀ + Pᵢ)` is not a general lower bound). -/
theorem propulsionPower_lt_hover_at_moderate_speed (prm : PropulsionParams)
    (hP₀ : prm.P₀ = 79.8563) (hPᵢ : prm.Pᵢ = 88.6279) (hUtip : prm.Utip = 120)
    (hv₀ : prm.v₀ = 4.03) (hd₁ : prm.d₁ = 0.6) (hρ : prm.ρ = 1.225)
    (hs : prm.s = 0.05) (hA : prm.A = 0.503) :
    propulsionPower prm 5 < prm.P₀ + prm.Pᵢ := by
  rw [propulsionPower_def, hP₀, hPᵢ, hUtip, hv₀, hd₁, hρ, hs, hA]
  let x : ℝ := (5 : ℝ) ^ 2 / (2 * (4.03 : ℝ) ^ 2)
  have hx_ge : (3 / 4 : ℝ) ≤ x := by dsimp [x]; norm_num
  have hsqrt_gt : (5 / 4 : ℝ) < Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hinner_eq : Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) -
      (5 : ℝ) ^ 2 / (2 * (4.03 : ℝ) ^ 2) =
      1 / (Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) + x) := by
    have hdiff : (Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) - x) *
        (Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) + x) = 1 := by
      have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4))
      calc _ = Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) ^ 2 - x ^ 2 := by ring
        _ = 1 := by rw [hsq]; dsimp [x]; norm_num
    exact eq_div_of_mul_eq (by linarith) hdiff
  have hinner_lt : Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) -
      (5 : ℝ) ^ 2 / (2 * (4.03 : ℝ) ^ 2) < 1 / 2 := by
    rw [hinner_eq, div_lt_div_iff₀ (by linarith) two_pos]; linarith
  have hsqrt_lt : Real.sqrt (Real.sqrt (1 + (5 : ℝ) ^ 4 / (4 * (4.03 : ℝ) ^ 4)) -
      (5 : ℝ) ^ 2 / (2 * (4.03 : ℝ) ^ 2)) < 3 / 4 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [show (1 / 2 : ℝ) < (3 / 4) ^ 2 by norm_num])
  linarith [mul_lt_mul_of_pos_left hsqrt_lt (by norm_num : (0 : ℝ) < 88.6279)]

/-- Explicit moving-trajectory counterexample showing `(N : ℝ) * δ * (P₀ + Pᵢ) ≤ propulsionEnergy`
fails for moving trajectories under the Section V rotary-wing propulsion model (eq. (38)). -/
theorem propulsionEnergy_lt_hover_counterexample :
    ∃ (prm : PropulsionParams) (δ : ℝ) (q : Fin 2 → PlanePos),
      prm.P₀ = 79.8563 ∧ prm.Pᵢ = 88.6279 ∧ prm.Utip = 120 ∧ prm.v₀ = 4.03 ∧
      prm.d₁ = 0.6 ∧ prm.ρ = 1.225 ∧ prm.s = 0.05 ∧ prm.A = 0.503 ∧
      0 < δ ∧ propulsionEnergy prm δ q < (1 : ℝ) * δ * (prm.P₀ + prm.Pᵢ) := by
  let prm : PropulsionParams := {
    P₀ := 79.8563, Pᵢ := 88.6279, Utip := 120, v₀ := 4.03,
    d₁ := 0.6, ρ := 1.225, s := 0.05, A := 0.503
  }
  let q : Fin 2 → PlanePos := ![0, WithLp.toLp 2 ![5, 0]]
  refine ⟨prm, 1, q, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, one_pos, ?_⟩
  have hspd : uavHorizSpeed 1 q 0 = 5 := by
    rw [uavHorizSpeed_apply, div_one, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [q, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; norm_num
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [propulsionEnergy_def, Fin.sum_univ_one, hspd, one_mul, one_mul, one_mul]
  exact propulsionPower_lt_hover_at_moderate_speed prm rfl rfl rfl rfl rfl rfl rfl rfl

/-- Increasing the sensor average transmit power limit `Pbar` preserves feasibility of `(P1)`
(modeling the SN transmit power vs. UAV flight time / propulsion energy trade-off in Section V). -/
theorem feasibleP1_mono_Pbar {K N : ℕ} [NeZero N] (cfg : SystemConfig K N)
    {Vh Pbar' : ℝ} (hP : cfg.Pbar ≤ Pbar') {qI qF : PlanePos}
    {q : Fin N → PlanePos} {a p : Fin K → Fin N → ℝ} {r : ℝ}
    (hfeas : IsFeasibleP1 cfg Vh qI qF q a p r) :
    IsFeasibleP1 {cfg with Pbar := Pbar'} Vh qI qF q a p r := by
  rw [isFeasibleP1_iff, isFeasibleP2_iff] at hfeas ⊢
  exact ⟨⟨hfeas.1.1, hfeas.1.2.1, hfeas.1.2.2.1,
    fun k ↦ (hfeas.1.2.2.2.1 k).trans hP, hfeas.1.2.2.2.2⟩, hfeas.2⟩

/-- Joint non-vacuity witness on a non-degenerate multi-antenna WSN (`K = 2, M = 4, N = 2`,
`H_min = 130`, `α = 2`, `P̄ = 0.01`, `V_h = 10`) with distinct sensor positions, moving
trajectory `q ≠ qBase`, simultaneous multi-user scheduling (`K_n = 2`), and positive max-min
rate `r > 0` satisfying `(P1)`, `(P2)`, `(P3)`, `(P4.1)`, and Lemma 1 simultaneously. -/
theorem joint_nonvacuity_multiAntenna_wsn :
    ∃ (cfg : SystemConfig 2 2) (Vh : ℝ) (qI qF : PlanePos)
      (qBase q : Fin 2 → PlanePos) (a p : Fin 2 → Fin 2 → ℝ) (r : ℝ),
      cfg.M = 4 ∧ cfg.α = 2 ∧ cfg.Pbar = 1 / 100 ∧ Vh = 10 ∧
      (∀ n : Fin 2, cfg.z n = 130) ∧
      cfg.d 0 ≠ cfg.d 1 ∧
      qBase ≠ q ∧
      (∀ n : Fin 2, numActiveUsers (fun j ↦ a j n) = 2) ∧
      0 < r ∧
      IsFeasibleP1 cfg Vh qI qF q a p r ∧
      IsFeasibleP2 cfg q a p r ∧
      IsFeasibleP3 cfg q a p r ∧
      IsFeasibleP41 cfg Vh qI qF a p qBase q r ∧
      (∀ k n : Fin 2,
        scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
          cfg.α (cfg.z n) (cfg.d k) (qBase n) (q n) ≤
        approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n) := by
  let d0 : PlanePos := WithLp.toLp 2 ![0, 0]
  let d1 : PlanePos := WithLp.toLp 2 ![10, 0]
  let cfg : SystemConfig 2 2 := {
    M := 4, γ₀ := 10000000, α := 2, Pbar := 1 / 100, d := ![d0, d1], z := fun _ ↦ 130
  }
  let qI : PlanePos := d0; let qF : PlanePos := WithLp.toLp 2 ![6, 0]
  let qBase : Fin 2 → PlanePos := fun _ ↦ d0; let q : Fin 2 → PlanePos := ![qI, qF]
  let a : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1; let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 100
  let r : ℝ := 1
  have hKn : ∀ n : Fin 2, numActiveUsers (fun j ↦ a j n) = 2 := fun n ↦ by
    have hact : activeUsers (fun j ↦ a j n) = Finset.univ := by ext j; simp [a]
    rw [numActiveUsers_apply, hact, Finset.card_univ, Fintype.card_fin]
  have hmux : ∀ n : Fin 2, muxGain cfg.M (numActiveUsers fun j ↦ a j n) = 2 := fun n ↦ by
    rw [hKn n, muxGain_of_two_le _ le_rfl]; norm_num [cfg]
  have heps : ∀ k n : Fin 2, trajectoryEps cfg.M cfg.γ₀ a p k n = 200000 := fun k n ↦ by
    rw [trajectoryEps_apply, hmux n]; norm_num [p, cfg]
  have hnorm_le : ∀ k n : Fin 2, ‖q n - cfg.d k‖ ^ 2 ≤ 100 := fun k n ↦ by
    fin_cases k <;> fin_cases n <;>
      simp [q, qI, qF, cfg, d0, d1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> norm_num
  have hnormBase_le : ∀ k n : Fin 2, ‖qBase n - cfg.d k‖ ^ 2 ≤ 100 := fun k n ↦ by
    fin_cases k <;> fin_cases n <;>
      simp [qBase, cfg, d0, d1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] <;> norm_num
  have hlog3 : ∀ u : ℝ, 0 ≤ u → u ≤ 100 → (3 : ℝ) ≤ Real.logb 2 (1 + 200000 / (16900 + u)) :=
    fun u hu0 hu100 ↦ by
      have hdiv : (200000 : ℝ) / 17000 ≤ 200000 / (16900 + u) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      have hlog := Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (by linarith [show (2 : ℝ) ^ (3 : ℕ) ≤ 1 + 200000 / 17000 by norm_num] :
          (2 : ℝ) ^ (3 : ℕ) ≤ 1 + 200000 / (16900 + u))
      rwa [show (2 : ℝ) ^ (3 : ℕ) = (2 : ℝ) ^ (3 : ℝ) by norm_cast,
        Real.logb_rpow two_pos (by norm_num)] at hlog
  have hslot_ge : ∀ k n : Fin 2,
      (3 : ℝ) ≤ approxSlotRate cfg.M cfg.γ₀ cfg.α cfg.d cfg.z q a p k n := fun k n ↦ by
    rw [approxSlotRate_apply, hmux n,
      show (cfg.z n ^ 2 + ‖q n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) = 16900 + ‖q n - cfg.d k‖ ^ 2 by
        simp [cfg]; norm_num,
      show 2 * p k n * cfg.γ₀ = 200000 by norm_num [p, cfg]]
    simp only [a, one_mul]; exact hlog3 _ (sq_nonneg _) (hnorm_le k n)
  have hsca_ge : ∀ k n : Fin 2, (1 : ℝ) ≤
      scaLowerBoundSlotRate (a k n) (trajectoryEps cfg.M cfg.γ₀ a p k n)
        cfg.α (cfg.z n) (cfg.d k) (qBase n) (q n) := fun k n ↦ by
    rw [scaLowerBoundSlotRate_def, heps k n]
    have hpowBase : (cfg.z n ^ 2 + ‖qBase n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) =
        16900 + ‖qBase n - cfg.d k‖ ^ 2 := by simp [cfg]; norm_num
    have hlog_ge : 3 ≤ a k n * Real.logb 2
        (1 + 200000 / (cfg.z n ^ 2 + ‖qBase n - cfg.d k‖ ^ 2) ^ (cfg.α / 2)) := by
      rw [show a k n = 1 from rfl, one_mul, hpowBase]
      exact hlog3 _ (sq_nonneg _) (hnormBase_le k n)
    have hlog2e_lt : Real.logb 2 (Real.exp 1) < 2 := by
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        simpa [Real.log_exp] using
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 4)
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [Real.logb, Real.log_exp, div_lt_iff₀ (Real.log_pos one_lt_two)]
      linarith
    have hc_nonneg := scaCoeff_nonneg (a := a k n) (eps := 200000) (α := cfg.α)
      (by norm_num [a]) (by norm_num) (by norm_num [cfg]) (cfg.z n) (cfg.d k) (qBase n)
    have hc_le : scaCoeff (a k n) 200000 cfg.α (cfg.z n) (cfg.d k) (qBase n) ≤ 1 / 1000 := by
      rw [scaCoeff_def]
      have hnum_lt : a k n * Real.logb 2 (Real.exp 1) * 200000 * (cfg.α / 2) < 400000 := by
        simp only [a, cfg]; norm_num; linarith
      have hden_ge : (16900 : ℝ) * 216900 ≤ (cfg.z n ^ 2 + ‖qBase n - cfg.d k‖ ^ 2) *
          ((cfg.z n ^ 2 + ‖qBase n - cfg.d k‖ ^ 2) ^ (cfg.α / 2) + 200000) := by
        rw [hpowBase]
        nlinarith [show 16900 ≤ cfg.z n ^ 2 + ‖qBase n - cfg.d k‖ ^ 2 by
            simp [cfg]; linarith [sq_nonneg ‖qBase n - cfg.d k‖],
          show 216900 ≤ 16900 + ‖qBase n - cfg.d k‖ ^ 2 + 200000 by
            linarith [sq_nonneg ‖qBase n - cfg.d k‖]]
      exact (div_le_div₀ (by norm_num) hnum_lt.le (by norm_num) hden_ge).trans (by norm_num)
    have hdiff_le : ‖q n - cfg.d k‖ ^ 2 - ‖qBase n - cfg.d k‖ ^ 2 ≤ 100 := by
      linarith [hnorm_le k n, sq_nonneg ‖qBase n - cfg.d k‖]
    linarith [mul_le_mul_of_nonneg_left hdiff_le hc_nonneg,
      mul_le_mul_of_nonneg_right hc_le (by norm_num : (0 : ℝ) ≤ 100)]
  have hfeasP2 : IsFeasibleP2 cfg q a p r := by
    rw [isFeasibleP2_iff, isBinarySchedule_def]
    refine ⟨fun k ↦ ?_, fun n ↦ ?_, fun _ _ ↦ Or.inr rfl, fun k ↦ ?_, fun _ _ ↦ by norm_num [p]⟩
    · rw [approxAvgRate_apply, Fin.sum_univ_two]; linarith [hslot_ge k 0, hslot_ge k 1]
    · simp [a, cfg]; norm_num
    · simp [p, cfg]
  have hspeed : IsSpeedEndpointFeasible 10 qI qF q := by
    rw [isSpeedEndpointFeasible_iff]
    refine ⟨fun n hn ↦ ?_, rfl, rfl⟩
    have hn0 : n = 0 := Fin.ext (by omega); subst hn0
    simp [q, qI, qF, d0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hfeasP41 : IsFeasibleP41 cfg 10 qI qF a p qBase q r := by
    rw [isFeasibleP41_iff]
    refine ⟨fun k ↦ ?_, hspeed⟩
    rw [scaLowerBoundAvgRate_def, Fin.sum_univ_two]; linarith [hsca_ge k 0, hsca_ge k 1]
  refine ⟨cfg, 10, qI, qF, qBase, q, a, p, r, rfl, rfl, rfl, rfl, fun _ ↦ rfl,
    ?_, ?_, hKn, by norm_num [r], isFeasibleP1_iff.mpr ⟨hfeasP2, hspeed⟩, hfeasP2,
    (isFeasibleP3_def cfg q a p r).mpr hfeasP2, hfeasP41, ?_⟩
  · intro heq; have := congrArg (fun x : PlanePos ↦ x 0) heq; norm_num [cfg, d0, d1] at this
  · intro heq
    have := congrArg (fun x : PlanePos ↦ x 0) (congrFun heq 1)
    norm_num [qBase, q, qI, qF, d0] at this
  · intro k n
    have heps_nonneg : 0 ≤ trajectoryEps cfg.M cfg.γ₀ a p k n := by rw [heps k n]; norm_num
    simpa [approxSlotRate_apply, trajectoryEps_apply] using
      lemma1_sca_lower_bound (by norm_num [a]) heps_nonneg
        (by norm_num [cfg]) (by norm_num [cfg]) (cfg.d k) (qBase n) (q n)

end Papers.arxiv_2002_09849
