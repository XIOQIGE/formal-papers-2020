module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hieu Tran-Dinh, Sumit Gautam, Symeon
   Chatzinotas, Bjorn Ottersten, "Throughput Maximization for Wireless Communication systems
   with Backscatter- and Cache-assisted UAV Technology", arXiv:2011.07955 (v1),
   https://arxiv.org/abs/2011.07955. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07955.NonLinearEH
public import Papers.arxiv_2011_07955.LinearEHTrajectory

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# NLEH Trajectory Optimization, SCA Convexification, Algorithm 2, and Convergence

Formalization of Section IV-C (Eqs. (61)–(67) and Algorithm 2, lines 675–725)
of `arXiv:2011.07955v1` (`Main_Arxiv.tex`) under standard Lean
axioms, plus a 2-slot separation showing cumulative NLEH feasibility strictly beats slot-wise NLEH.

## Main declarations

- **NLEH trajectory & slack**: `IsP2QFeasible`, `isP2QFeasible_iff`,
  `isP2Feasible_iff_isP2QFeasible`, `nlehSlackEnergy`, `nlehSlackEnergy_def`,
  `nlehSlackEnergy_eq_mul_nlehHarvestedPower`, `nlehSlackEnergy_canonical_eq`, `IsP21QFeasible`,
  `isP21QFeasible_iff`, `isP21QFeasible_of_isP2QFeasible`.
- **NLEH convexity & Taylor surrogate**: `theta3`, `theta4`, `logisticF1`,
  `concaveOn_logisticF1_Iic`, `convexOn_logisticF1_Ici`, `tildeF1`,
  `eq63_tildeF1_le_logisticF1_of_Ici`, `eq63_tildeF1_le_logisticF1`,
  `eq63_reverse_of_Iic`, `eq63_counterexample_outside_convex_region`,
  `eq63_counterexample_from_convex_basepoint`, `eq63_preserves_from_convex_basepoint`,
  `logisticF1_le_exact_sigmoid`.
- **Linearized trajectory SCA & Algorithm 2**: `nlehEnergyKernel`, `IsP22QFeasible`,
  `isP22QFeasible_self`, `isDemand_and_energy_feasible_of_isP22QFeasible`, `IsAlg2Step`,
  `alg2_step_tau_mono`, `alg2_step_eta_chain`, `alg2_step_q_chain`, `alg2_step_throughput_mono`,
  `IsAlg2IterateSeq`, `alg2_seq_partial_feasible`, `alg2_seq_isP2Feasible_of_cache`,
  `alg2_seq_throughput_monotone`, `alg2_seq_throughput_converges`,
  `exists_isAlg2IterateSeq_nondegenerate`, `twoSlot_cumulative_nleh_beats_slotwise`.

## Source correspondence & formalization notes

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`), lines 675–725 and Algorithm 2.
Eqs. (62c), (63c), (64), and (67) write
`\sum_{i=1}^n` with summand index `n`; this module sums over `i ∈ Finset.Iic n` with index `i`.
Inequality Eq. (66) (`tildeF1 ≤ logisticF1`) holds on the convex region
`[-\Theta_4 / \Theta_3, ∞)` (`0 ≤ \Theta_3 z + \Theta_4`), reverses unconditionally when both
`z1j` and `z₁ ≠ z1j` lie in `(-∞, -\Theta_4 / \Theta_3]` (`eq63_reverse_of_Iic`), and can either
reverse (`eq63_counterexample_from_convex_basepoint`) or preserve order
(`eq63_preserves_from_convex_basepoint`) from a convex-region basepoint
`0 < \Theta_3 z1j + \Theta_4` when `z₁` enters `\Theta_3 z₁ + \Theta_4 < 0`. Moreover,
Eq. (53c) does not enforce
`IsCacheFeasible` at `qNext`, so `alg2_seq_throughput_monotone` and
`alg2_seq_throughput_converges` explicitly assume `IsCacheFeasible` and the convex NLEH regime.
-/

public section

namespace Papers.arxiv_2011_07955

open Filter
open scoped Topology

section NLEHTrajectoryAndSlack

/-- Feasibility predicate for `\mathcal{P}_2^{\mathbf{q}}` with fixed `(η, τ)`. -/
def IsP2QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ) (ws wd qI qF : HorizPos)
    (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
    IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws ∧
    IsTrajectoryFeasible q qI qF Vmax δt

/-- Characterization of `IsP2QFeasible`. -/
@[simp, grind =]
theorem isP2QFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ)
    (ws wd qI qF : HorizPos) (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) :
    IsP2QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ q ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
        IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws ∧
        IsTrajectoryFeasible q qI qF Vmax δt := Iff.rfl

/-- Bridge relating full `IsP2Feasible` to the trajectory subproblem `IsP2QFeasible`. -/
theorem isP2Feasible_iff_isP2QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP2QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ q ∧
        IsDTSBoxFeasible τ ∧ IsBackscatterBoxFeasible ηmax η := by
  rw [isP2Feasible_iff, isP2QFeasible_iff]; tauto

/-- Slack-variable NLEH harvested energy in one time slot as a function of `z₁`. -/
noncomputable def nlehSlackEnergy (τ δt Ξ β ν Ps ω0 z₁ : ℝ) : ℝ :=
  (1 - τ) * δt * (Ξ / (1 - nlehOffset β ν)) *
    (1 / (1 + Real.exp (-β * Ps * ω0 / z₁ + β * ν)) - nlehOffset β ν)

/-- Unfolding lemma for `nlehSlackEnergy`. -/
theorem nlehSlackEnergy_def (τ δt Ξ β ν Ps ω0 z₁ : ℝ) :
    nlehSlackEnergy τ δt Ξ β ν Ps ω0 z₁ = (1 - τ) * δt * (Ξ / (1 - nlehOffset β ν)) *
      (1 / (1 + Real.exp (-β * Ps * ω0 / z₁ + β * ν)) - nlehOffset β ν) := by rfl

/-- Expresses `nlehSlackEnergy` in terms of `nlehHarvestedPower` at `Ps * ω0 / z₁`. -/
theorem nlehSlackEnergy_eq_mul_nlehHarvestedPower (τ δt Ξ β ν Ps ω0 z₁ : ℝ) :
    nlehSlackEnergy τ δt Ξ β ν Ps ω0 z₁ =
      (1 - τ) * δt * nlehHarvestedPower Ξ β ν (Ps * ω0 / z₁) := by
  rw [nlehSlackEnergy_def, nlehHarvestedPower_def]
  rw [show -β * (Ps * ω0 / z₁) + β * ν = -β * Ps * ω0 / z₁ + β * ν by ring]; ring

/-- Evaluating `nlehSlackEnergy` at `canonicalSlackZ1` recovers `nlehHarvestedEnergy`. -/
theorem nlehSlackEnergy_canonical_eq {N : ℕ} (τ δt Ξ β ν Ps ω0 α H : ℝ) (ws : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) :
    nlehSlackEnergy τ δt Ξ β ν Ps ω0 (canonicalSlackZ1 α H ws q n) =
      nlehHarvestedEnergy τ δt Ξ β ν Ps ω0 α H (activeSlotPos q n) ws := by
  rw [nlehSlackEnergy_def, nlehHarvestedEnergy_def, canonicalSlackZ1_def]

/-- Feasibility predicate for the slack-variable NLEH trajectory reformulation
`\mathcal{P}_{2.1}^{\mathbf{q}}`. -/
def IsP21QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ) (ws wd qI qF : HorizPos)
    (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) (z₁ z₂ : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
    slackThroughput B δt Θ Ps τ η z₁ z₂ ≤ slackUplinkData B δt ω0 Ps τ z₁ + σ * S ∧
    S ≤ slackThroughput B δt Θ Ps τ η z₁ z₂ ∧
    (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
      ∑ i ∈ Finset.Iic n, nlehSlackEnergy (τ i) δt Ξ β ν Ps ω0 (z₁ i)) ∧
    IsTrajectoryFeasible q qI qF Vmax δt

/-- Characterization of `IsP21QFeasible`. -/
@[simp, grind =]
theorem isP21QFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ)
    (ws wd qI qF : HorizPos) (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos)
    (z₁ z₂ : Fin N → ℝ) :
    IsP21QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ q z₁ z₂ ↔
      (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
        slackThroughput B δt Θ Ps τ η z₁ z₂ ≤ slackUplinkData B δt ω0 Ps τ z₁ + σ * S ∧
        S ≤ slackThroughput B δt Θ Ps τ η z₁ z₂ ∧
        (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
          ∑ i ∈ Finset.Iic n, nlehSlackEnergy (τ i) δt Ξ β ν Ps ω0 (z₁ i)) ∧
        IsTrajectoryFeasible q qI qF Vmax δt := Iff.rfl

private lemma rpow_half_mul_two_div {d α : ℝ} (hd : 0 ≤ d) (hα : α ≠ 0) :
    (d ^ (α / 2)) ^ (2 / α) = d := by
  rw [← Real.rpow_mul hd, show α / 2 * (2 / α) = 1 by field_simp [hα], Real.rpow_one]

private lemma rpow_le_of_le_rpow_two_div {d z α : ℝ} (hα : 0 < α) (hd : 0 ≤ d) (hz : 0 < z)
    (hle : d ≤ z ^ (2 / α)) : d ^ (α / 2) ≤ z := by
  have h1 := Real.rpow_le_rpow hd hle (div_nonneg hα.le zero_le_two)
  rw [← Real.rpow_mul hz.le, show 2 / α * (α / 2) = 1 by field_simp [hα.ne'],
    Real.rpow_one] at h1
  exact h1

/-- Lifting any `IsP2QFeasible` trajectory via canonical slack variables yields an
`IsP21QFeasible` point when `0 < α` and `0 < H`. -/
theorem isP21QFeasible_of_isP2QFeasible {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ}
    {ws wd qI qF : HorizPos} {η τ : Fin N → ℝ} {q : Fin (N + 1) → HorizPos}
    (hα : 0 < α) (hH : 0 < H)
    (h : IsP2QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ q) :
    IsP21QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ q
      (canonicalSlackZ1 α H ws q) (canonicalSlackZ2 α H wd q) := by
  rcases (isP2QFeasible_iff ..).mp h with ⟨hCache, hDem, hEng, hTraj⟩
  refine (isP21QFeasible_iff ..).mpr ⟨fun n ↦ ⟨canonicalSlackZ1_pos α hH ws q n,
      canonicalSlackZ2_pos α hH wd q n⟩,
    fun n ↦ by rw [canonicalSlackZ1_def, rpow_half_mul_two_div (by positivity) hα.ne'],
    fun n ↦ by rw [canonicalSlackZ2_def, rpow_half_mul_two_div (by positivity) hα.ne'], ?_, ?_, ?_,
    hTraj⟩
  · rw [slackThroughput_canonical_eq, slackUplinkData_canonical_eq]
    exact (isCacheFeasible_iff ..).mp hCache
  · rw [slackThroughput_canonical_eq]; exact (isDemandFeasible_iff ..).mp hDem
  · rw [isCumulativeNLEHEnergyFeasible_iff] at hEng
    intro n; simpa only [nlehSlackEnergy_canonical_eq] using hEng n

end NLEHTrajectoryAndSlack

section NLEHSurrogateAndConvexity

/-- Linearized NLEH exponent slope coefficient `\Theta_3 = \beta P_s \omega_0 / z_{1,j}^2`. -/
noncomputable def theta3 (β Ps ω0 z1j : ℝ) : ℝ := β * Ps * ω0 / z1j ^ 2

/-- Unfolding lemma for `theta3`. -/
theorem theta3_def (β Ps ω0 z1j : ℝ) : theta3 β Ps ω0 z1j = β * Ps * ω0 / z1j ^ 2 := by rfl

/-- Non-negativity of `theta3` under non-negative `β`, `Ps`, `ω0`. -/
theorem theta3_nonneg {β Ps ω0 : ℝ} (hβ : 0 ≤ β) (hPs : 0 ≤ Ps) (hω0 : 0 ≤ ω0) (z1j : ℝ) :
    0 ≤ theta3 β Ps ω0 z1j := by
  rw [theta3_def]; exact div_nonneg (mul_nonneg (mul_nonneg hβ hPs) hω0) (sq_nonneg _)

/-- Strict positivity of `theta3` under positive `β`, `Ps`, `ω0` and nonzero `z1j`. -/
theorem theta3_pos {β Ps ω0 z1j : ℝ} (hβ : 0 < β) (hPs : 0 < Ps) (hω0 : 0 < ω0)
    (hz1j : z1j ≠ 0) : 0 < theta3 β Ps ω0 z1j := by
  rw [theta3_def]; exact div_pos (mul_pos (mul_pos hβ hPs) hω0) (sq_pos_of_ne_zero hz1j)

/-- Linearized NLEH exponent offset `\Theta_4 = -\beta P_s \omega_0 (2 / z_{1,j}) + \beta \nu`.
-/
noncomputable def theta4 (β Ps ω0 ν z1j : ℝ) : ℝ := -β * Ps * ω0 * (2 / z1j) + β * ν

/-- Unfolding lemma for `theta4`. -/
theorem theta4_def (β Ps ω0 ν z1j : ℝ) :
    theta4 β Ps ω0 ν z1j = -β * Ps * ω0 * (2 / z1j) + β * ν := by rfl

/-- Sigmoidal energy-harvesting kernel `F_1(z) = 1 / (1 + \exp(\Theta_3 z + \Theta_4))`. -/
noncomputable def logisticF1 (θ₃ θ₄ z₁ : ℝ) : ℝ := 1 / (1 + Real.exp (θ₃ * z₁ + θ₄))

/-- Unfolding lemma for `logisticF1`. -/
theorem logisticF1_def (θ₃ θ₄ z₁ : ℝ) :
    logisticF1 θ₃ θ₄ z₁ = 1 / (1 + Real.exp (θ₃ * z₁ + θ₄)) := by rfl

/-- Positivity of `logisticF1`. -/
theorem logisticF1_pos (θ₃ θ₄ z₁ : ℝ) : 0 < logisticF1 θ₃ θ₄ z₁ := by
  rw [logisticF1_def]; positivity

/-- Strict upper bound `logisticF1 < 1`. -/
theorem logisticF1_lt_one (θ₃ θ₄ z₁ : ℝ) : logisticF1 θ₃ θ₄ z₁ < 1 := by
  rw [logisticF1_def]
  have hexp := Real.exp_pos (θ₃ * z₁ + θ₄)
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Exact correspondence between `logisticF1` at `(theta3, theta4)` and `z1Tilde` for `z1j ≠ 0`.
-/
theorem logisticF1_eq_exp_z1Tilde {β Ps ω0 ν z1j z₁ : ℝ} (hz1j : z1j ≠ 0) :
    logisticF1 (theta3 β Ps ω0 z1j) (theta4 β Ps ω0 ν z1j) z₁ =
      1 / (1 + Real.exp (-β * Ps * ω0 * z1Tilde z1j z₁ + β * ν)) := by
  rw [logisticF1_def, theta3_def, theta4_def, z1Tilde_def]
  rw [show β * Ps * ω0 / z1j ^ 2 * z₁ + (-β * Ps * ω0 * (2 / z1j) + β * ν) =
      -β * Ps * ω0 * (1 / z1j - (z₁ - z1j) / z1j ^ 2) + β * ν by field_simp [hz1j]; ring]

private lemma hasDerivAt_logisticF1 (θ₃ θ₄ x : ℝ) :
    HasDerivAt (logisticF1 θ₃ θ₄)
      (-θ₃ * Real.exp (θ₃ * x + θ₄) / (1 + Real.exp (θ₃ * x + θ₄)) ^ 2) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ θ₃ * y + θ₄) θ₃ x := by
    simpa using ((hasDerivAt_id x).const_mul θ₃).add_const θ₄
  have hden := hlin.exp.const_add 1
  have hq := (hasDerivAt_const x (1 : ℝ)).div hden (add_pos zero_lt_one (Real.exp_pos _)).ne'
  have hval : (0 * (1 + Real.exp (θ₃ * x + θ₄)) - 1 * (Real.exp (θ₃ * x + θ₄) * θ₃)) /
      (1 + Real.exp (θ₃ * x + θ₄)) ^ 2 =
      -θ₃ * Real.exp (θ₃ * x + θ₄) / (1 + Real.exp (θ₃ * x + θ₄)) ^ 2 := by ring
  change HasDerivAt (fun y ↦ 1 / (1 + Real.exp (θ₃ * y + θ₄))) _ x
  exact hval ▸ hq

private lemma hasDerivAt_logisticF1_deriv (θ₃ θ₄ x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -θ₃ * Real.exp (θ₃ * y + θ₄) / (1 + Real.exp (θ₃ * y + θ₄)) ^ 2)
      (θ₃ ^ 2 * Real.exp (θ₃ * x + θ₄) * (Real.exp (θ₃ * x + θ₄) - 1) /
        (1 + Real.exp (θ₃ * x + θ₄)) ^ 3) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ θ₃ * y + θ₄) θ₃ x := by
    simpa using ((hasDerivAt_id x).const_mul θ₃).add_const θ₄
  have hexp := hlin.exp
  have hpos : 0 < 1 + Real.exp (θ₃ * x + θ₄) := add_pos zero_lt_one (Real.exp_pos _)
  have hq := (hexp.const_mul (-θ₃)).div ((hexp.const_add 1).pow 2) (sq_pos_of_pos hpos).ne'
  have hval : (-θ₃ * (Real.exp (θ₃ * x + θ₄) * θ₃) * (1 + Real.exp (θ₃ * x + θ₄)) ^ 2 -
      -θ₃ * Real.exp (θ₃ * x + θ₄) *
        (2 * (1 + Real.exp (θ₃ * x + θ₄)) ^ (2 - 1) * (Real.exp (θ₃ * x + θ₄) * θ₃))) /
      ((1 + Real.exp (θ₃ * x + θ₄)) ^ 2) ^ 2 =
      θ₃ ^ 2 * Real.exp (θ₃ * x + θ₄) * (Real.exp (θ₃ * x + θ₄) - 1) /
        (1 + Real.exp (θ₃ * x + θ₄)) ^ 3 := by norm_num; field_simp [hpos.ne']; ring
  exact hval ▸ hq

/-- Concavity of `logisticF1` on `(-∞, -Θ₄ / Θ₃]` when `0 < Θ₃`. -/
theorem concaveOn_logisticF1_Iic {θ₃ θ₄ : ℝ} (hθ₃ : 0 < θ₃) :
    ConcaveOn ℝ (Set.Iic (-θ₄ / θ₃)) (logisticF1 θ₃ θ₄) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Iic _)
    (fun x _ ↦ (hasDerivAt_logisticF1 θ₃ θ₄ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_logisticF1 θ₃ θ₄ x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_logisticF1_deriv θ₃ θ₄ x).hasDerivWithinAt) fun x hx ↦ ?_
  have hmul := mul_le_mul_of_nonneg_left (interior_subset hx : x ≤ -θ₄ / θ₃) hθ₃.le
  rw [mul_div_cancel₀ (-θ₄) hθ₃.ne'] at hmul
  have hexp := sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by linarith : θ₃ * x + θ₄ ≤ 0))
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hexp)
    (by positivity)

/-- Convexity of `logisticF1` on `[-Θ₄ / Θ₃, ∞)` when `0 < Θ₃`. -/
theorem convexOn_logisticF1_Ici {θ₃ θ₄ : ℝ} (hθ₃ : 0 < θ₃) :
    ConvexOn ℝ (Set.Ici (-θ₄ / θ₃)) (logisticF1 θ₃ θ₄) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici _)
    (fun x _ ↦ (hasDerivAt_logisticF1 θ₃ θ₄ x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hasDerivAt_logisticF1 θ₃ θ₄ x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_logisticF1_deriv θ₃ θ₄ x).hasDerivWithinAt) fun x hx ↦ ?_
  have hmul := mul_le_mul_of_nonneg_left (interior_subset hx : -θ₄ / θ₃ ≤ x) hθ₃.le
  rw [mul_div_cancel₀ (-θ₄) hθ₃.ne'] at hmul
  have hexp := sub_nonneg.mpr (Real.one_le_exp (by linarith : 0 ≤ θ₃ * x + θ₄))
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hexp) (by positivity)

/-- First-order Taylor lower-bound surrogate `\tilde{F}_1` for `logisticF1` at `z1j`. -/
noncomputable def tildeF1 (θ₃ θ₄ z1j z₁ : ℝ) : ℝ :=
  logisticF1 θ₃ θ₄ z1j -
    θ₃ * Real.exp (θ₃ * z1j + θ₄) * (z₁ - z1j) / (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2

/-- Unfolding lemma for `tildeF1`. -/
theorem tildeF1_def (θ₃ θ₄ z1j z₁ : ℝ) : tildeF1 θ₃ θ₄ z1j z₁ = logisticF1 θ₃ θ₄ z1j -
    θ₃ * Real.exp (θ₃ * z1j + θ₄) * (z₁ - z1j) / (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2 := by rfl

/-- Tightness of `tildeF1` at its expansion point `z₁ = z1j`. -/
@[simp]
theorem tildeF1_self (θ₃ θ₄ z1j : ℝ) : tildeF1 θ₃ θ₄ z1j z1j = logisticF1 θ₃ θ₄ z1j := by
  rw [tildeF1_def, sub_self, mul_zero, zero_div, sub_zero]

/-- First-order convexity lower bound on `[-Θ₄ / Θ₃, ∞)` when `0 < Θ₃`. -/
theorem eq63_tildeF1_le_logisticF1_of_Ici {θ₃ θ₄ z1j z₁ : ℝ} (hθ₃ : 0 < θ₃)
    (hz1j : -θ₄ / θ₃ ≤ z1j) (hz1 : -θ₄ / θ₃ ≤ z₁) :
    tildeF1 θ₃ θ₄ z1j z₁ ≤ logisticF1 θ₃ θ₄ z₁ := by
  have hconv := convexOn_logisticF1_Ici (θ₄ := θ₄) hθ₃
  have hderiv := hasDerivAt_logisticF1 θ₃ θ₄ z1j
  rw [tildeF1_def]
  rcases lt_trichotomy z1j z₁ with hlt | rfl | hgt
  · have hsl := hconv.le_slope_of_hasDerivAt hz1j hz1 hlt hderiv
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    nlinarith [show -(θ₃ * Real.exp (θ₃ * z1j + θ₄) * (z₁ - z1j) /
        (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2) =
        (-θ₃ * Real.exp (θ₃ * z1j + θ₄) / (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2) * (z₁ - z1j)
      by ring]
  · simp
  · have hsl := hconv.slope_le_of_hasDerivAt hz1 hz1j hgt hderiv
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    nlinarith [show -(θ₃ * Real.exp (θ₃ * z1j + θ₄) * (z₁ - z1j) /
        (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2) =
        -((-θ₃ * Real.exp (θ₃ * z1j + θ₄) / (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2) *
          (z1j - z₁)) by ring]

/-- First-order convexity lower bound under non-negative exponent assumptions `0 ≤ Θ₃ z + Θ₄`. -/
theorem eq63_tildeF1_le_logisticF1 {θ₃ θ₄ z1j z₁ : ℝ} (hθ₃ : 0 ≤ θ₃)
    (hz1j : 0 ≤ θ₃ * z1j + θ₄) (hz1 : 0 ≤ θ₃ * z₁ + θ₄) :
    tildeF1 θ₃ θ₄ z1j z₁ ≤ logisticF1 θ₃ θ₄ z₁ := by
  rcases eq_or_lt_of_le hθ₃ with rfl | hpos
  · rw [tildeF1_def, logisticF1_def, logisticF1_def]; simp
  · exact eq63_tildeF1_le_logisticF1_of_Ici hpos
      ((div_le_iff₀ hpos).mpr (by linarith)) ((div_le_iff₀ hpos).mpr (by linarith))

/-- On `(-∞, -Θ₄ / Θ₃]` (`Θ₃ * z + Θ₄ ≤ 0`), `logisticF1` is strictly concave, so the tangent
approximation `tildeF1` strictly overestimates `logisticF1` at any distinct point `z₁ ≠ z1j` in
`(-∞, -Θ₄ / Θ₃]`. -/
theorem eq63_reverse_of_Iic {θ₃ θ₄ z1j z₁ : ℝ} (hθ₃ : 0 < θ₃)
    (hz1j : θ₃ * z1j + θ₄ ≤ 0) (hz1 : θ₃ * z₁ + θ₄ ≤ 0) (hne : z₁ ≠ z1j) :
    logisticF1 θ₃ θ₄ z₁ < tildeF1 θ₃ θ₄ z1j z₁ := by
  let g : ℝ → ℝ :=
    fun x ↦ -θ₃ * Real.exp (θ₃ * x + θ₄) / (1 + Real.exp (θ₃ * x + θ₄)) ^ 2
  let g' : ℝ → ℝ := fun x ↦
    θ₃ ^ 2 * Real.exp (θ₃ * x + θ₄) * (Real.exp (θ₃ * x + θ₄) - 1) /
      (1 + Real.exp (θ₃ * x + θ₄)) ^ 3
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_logisticF1_deriv θ₃ θ₄ x).continuousAt
  have hf_cont : Continuous (logisticF1 θ₃ θ₄) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_logisticF1 θ₃ θ₄ x).continuousAt
  have hg'_neg : ∀ x : ℝ, θ₃ * x + θ₄ < 0 → g' x < 0 := fun x hx ↦ by
    have hexp_lt : Real.exp (θ₃ * x + θ₄) < 1 := Real.exp_lt_one_iff.mpr hx
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hθ₃) (Real.exp_pos _)) (sub_neg.mpr hexp_lt))
      (pow_pos (add_pos zero_lt_one (Real.exp_pos _)) 3)
  have htilde_eq :
      -(θ₃ * Real.exp (θ₃ * z1j + θ₄) * (z₁ - z1j) / (1 + Real.exp (θ₃ * z1j + θ₄)) ^ 2) =
        g z1j * (z₁ - z1j) := by
    dsimp [g]; ring
  rw [tildeF1_def]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (logisticF1 θ₃ θ₄) g hlt
      hf_cont.continuousOn fun x _ ↦ hasDerivAt_logisticF1 θ₃ θ₄ x
    obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope g g' hc_mem.2
      hg_cont.continuousOn fun x _ ↦ hasDerivAt_logisticF1_deriv θ₃ θ₄ x
    have hd_lt : θ₃ * d + θ₄ < 0 := by nlinarith only [hθ₃, hz1j, hd_mem.2]
    have hg'_d : g' d < 0 := hg'_neg d hd_lt
    have hgc_gt : g z1j < g c := by
      rw [hd_eq, div_lt_iff₀ (sub_pos.mpr hc_mem.2), zero_mul] at hg'_d
      linarith only [hg'_d]
    have hdiff_eq : logisticF1 θ₃ θ₄ z1j - logisticF1 θ₃ θ₄ z₁ = g c * (z1j - z₁) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    have hmul : g z1j * (z1j - z₁) < g c * (z1j - z₁) :=
      mul_lt_mul_of_pos_right hgc_gt (sub_pos.mpr hlt)
    linarith [hdiff_eq, hmul, htilde_eq, show g z1j * (z₁ - z1j) = -(g z1j * (z1j - z₁)) by ring]
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (logisticF1 θ₃ θ₄) g hlt
      hf_cont.continuousOn fun x _ ↦ hasDerivAt_logisticF1 θ₃ θ₄ x
    obtain ⟨d, hd_mem, hd_eq⟩ := exists_hasDerivAt_eq_slope g g' hc_mem.1
      hg_cont.continuousOn fun x _ ↦ hasDerivAt_logisticF1_deriv θ₃ θ₄ x
    have hd_lt : θ₃ * d + θ₄ < 0 := by nlinarith only [hθ₃, hz1, hd_mem.2, hc_mem.2]
    have hg'_d : g' d < 0 := hg'_neg d hd_lt
    have hgc_lt : g c < g z1j := by
      rw [hd_eq, div_lt_iff₀ (sub_pos.mpr hc_mem.1), zero_mul] at hg'_d
      linarith only [hg'_d]
    have hdiff_eq : logisticF1 θ₃ θ₄ z₁ - logisticF1 θ₃ θ₄ z1j = g c * (z₁ - z1j) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
    have hmul : g c * (z₁ - z1j) < g z1j * (z₁ - z1j) :=
      mul_lt_mul_of_pos_right hgc_lt (sub_pos.mpr hlt)
    linarith [hdiff_eq, hmul, htilde_eq]

/-- Counterexample showing that Eq. (66) reverses when `z1j` and `z₁` lie in the concave
region (`Θ₃ z + Θ₄ < 0`). -/
theorem eq63_counterexample_outside_convex_region :
    ∃ (β Ps ω0 ν z1j z₁ : ℝ),
      0 < β ∧ 0 < Ps ∧ 0 < ω0 ∧ 0 < ν ∧ 0 < z1j ∧ 0 < z₁ ∧
        let θ₃ := theta3 β Ps ω0 z1j; let θ₄ := theta4 β Ps ω0 ν z1j
        θ₃ * z₁ + θ₄ < 0 ∧ logisticF1 θ₃ θ₄ z₁ < tildeF1 θ₃ θ₄ z1j z₁ := by
  refine ⟨4, 1, 1, 1, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by simp [theta3_def, theta4_def]; norm_num, ?_⟩
  have hexp_lt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp_pos : 0 < Real.exp (-4) := Real.exp_pos (-4)
  have htilde_gt : 1 < tildeF1 (theta3 4 1 1 (1 / 2)) (theta4 4 1 1 1 (1 / 2)) (1 / 2) (1 / 4) := by
    rw [tildeF1_def, logisticF1_def, theta3_def, theta4_def, ← sub_pos]
    rw [show (4 : ℝ) * 1 * 1 / (1 / 2) ^ 2 * (1 / 2) + (-(4 : ℝ) * 1 * 1 * (2 / (1 / 2)) + 4 * 1) =
        -4 by norm_num,
      show (4 : ℝ) * 1 * 1 / (1 / 2) ^ 2 * Real.exp (-4) * (1 / 4 - 1 / 2) =
        -(4 * Real.exp (-4)) by norm_num; ring]
    rw [show 1 / (1 + Real.exp (-4)) - -(4 * Real.exp (-4)) / (1 + Real.exp (-4)) ^ 2 - 1 =
        Real.exp (-4) * (3 - Real.exp (-4)) / (1 + Real.exp (-4)) ^ 2 by
      field_simp [(add_pos zero_lt_one hexp_pos).ne']; ring]
    exact div_pos (mul_pos hexp_pos (by linarith)) (by positivity)
  exact (logisticF1_lt_one _ _ _).trans htilde_gt

/-- Counterexample starting from a convex-region basepoint (`0 < Θ₃ z1j + Θ₄`) where stepping into
`Θ₃ z₁ + Θ₄ < 0` still causes Eq. (66) to reverse (`logisticF1 < tildeF1`). -/
theorem eq63_counterexample_from_convex_basepoint :
    ∃ (β Ps ω0 ν z1j z₁ : ℝ),
      0 < β ∧ 0 < Ps ∧ 0 < ω0 ∧ 0 < ν ∧ 0 < z1j ∧ 0 < z₁ ∧
        let θ₃ := theta3 β Ps ω0 z1j; let θ₄ := theta4 β Ps ω0 ν z1j
        0 < θ₃ * z1j + θ₄ ∧ θ₃ * z₁ + θ₄ < 0 ∧
          logisticF1 θ₃ θ₄ z₁ < tildeF1 θ₃ θ₄ z1j z₁ := by
  refine ⟨32, 1, 1, 1, 33 / 32, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [theta3_def, theta4_def],
    by norm_num [theta3_def, theta4_def], ?_⟩
  have h13 : (2 : ℝ) / 3 < Real.exp (-1 / 3) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 3 : ℝ) ≠ 0)]
  have hexp_neg1 : (8 : ℝ) / 27 < Real.exp (-1) := by
    have hpow : Real.exp (-1 / 3) ^ 3 = Real.exp (-1) := by rw [← Real.exp_nat_mul]; ring_nf
    rw [← hpow]
    exact lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ h13 (by norm_num) (by norm_num))
  have hexp1 : Real.exp 1 < 27 / 8 := by
    rw [Real.exp_neg] at hexp_neg1
    nlinarith [mul_inv_cancel₀ (Real.exp_pos (1 : ℝ)).ne']
  have hexp_lt : Real.exp (32 / 33) < 27 / 8 :=
    (Real.exp_lt_exp.mpr (by norm_num)).trans hexp1
  have hexp_pos : 0 < Real.exp (32 / 33) := Real.exp_pos (32 / 33)
  have htilde_gt :
      1 < tildeF1 (theta3 32 1 1 (33 / 32)) (theta4 32 1 1 1 (33 / 32)) (33 / 32) (1 / 2) := by
    rw [tildeF1_def, logisticF1_def, theta3_def, theta4_def, ← sub_pos]
    rw [show (32 : ℝ) * 1 * 1 / (33 / 32) ^ 2 * (33 / 32) +
        (-(32 : ℝ) * 1 * 1 * (2 / (33 / 32)) + 32 * 1) = 32 / 33 by norm_num,
      show (32 : ℝ) * 1 * 1 / (33 / 32) ^ 2 * Real.exp (32 / 33) * (1 / 2 - 33 / 32) =
        -(17408 / 1089 * Real.exp (32 / 33)) by norm_num; ring]
    rw [show 1 / (1 + Real.exp (32 / 33)) -
        -(17408 / 1089 * Real.exp (32 / 33)) / (1 + Real.exp (32 / 33)) ^ 2 - 1 =
        Real.exp (32 / 33) * (16319 / 1089 - Real.exp (32 / 33)) /
          (1 + Real.exp (32 / 33)) ^ 2 by
      field_simp [(add_pos zero_lt_one hexp_pos).ne']; ring]
    exact div_pos (mul_pos hexp_pos (by linarith)) (by positivity)
  exact (logisticF1_lt_one _ _ _).trans htilde_gt

/-- Witness showing that Eq. (66) does not reverse universally when only `Θ₃ z₁ + Θ₄ < 0`:
starting from `0 < Θ₃ z1j + Θ₄`, `tildeF1 < logisticF1` can still hold at `Θ₃ z₁ + Θ₄ < 0`. -/
theorem eq63_preserves_from_convex_basepoint :
    ∃ (β Ps ω0 ν z1j z₁ : ℝ),
      0 < β ∧ 0 < Ps ∧ 0 < ω0 ∧ 0 < ν ∧ 0 < z1j ∧ 0 < z₁ ∧
        let θ₃ := theta3 β Ps ω0 z1j; let θ₄ := theta4 β Ps ω0 ν z1j
        0 < θ₃ * z1j + θ₄ ∧ θ₃ * z₁ + θ₄ < 0 ∧
          tildeF1 θ₃ θ₄ z1j z₁ < logisticF1 θ₃ θ₄ z₁ := by
  refine ⟨1, 10, 1, 15, 1, 1 / 10, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num [theta3_def, theta4_def],
    by norm_num [theta3_def, theta4_def], ?_⟩
  have hexp5 : (32 : ℝ) < Real.exp 5 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h5 : Real.exp 1 ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [← h5]
    exact lt_of_eq_of_lt (by norm_num) (pow_lt_pow_left₀ h2 (by norm_num) (by norm_num))
  have hexp_neg4 : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlog_gt : 1 / 2 < logisticF1 (theta3 1 10 1 1) (theta4 1 10 1 15 1) (1 / 10) := by
    rw [logisticF1_def, theta3_def, theta4_def]
    rw [show (1 : ℝ) * 10 * 1 / 1 ^ 2 * (1 / 10) + (-(1 : ℝ) * 10 * 1 * (2 / 1) + 1 * 15) = -4
      by norm_num]
    rw [lt_div_iff₀ (add_pos zero_lt_one (Real.exp_pos _))]
    linarith
  have htilde_lt : tildeF1 (theta3 1 10 1 1) (theta4 1 10 1 15 1) 1 (1 / 10) < 1 / 2 := by
    rw [tildeF1_def, logisticF1_def, theta3_def, theta4_def]
    rw [show (1 : ℝ) * 10 * 1 / 1 ^ 2 * 1 + (-(1 : ℝ) * 10 * 1 * (2 / 1) + 1 * 15) = 5 by norm_num,
      show (1 : ℝ) * 10 * 1 / 1 ^ 2 * Real.exp 5 * (1 / 10 - 1) = -(9 * Real.exp 5) by
        norm_num; ring]
    have hden_pos : 0 < (1 + Real.exp 5) ^ 2 := by positivity
    rw [show 1 / (1 + Real.exp 5) - -(9 * Real.exp 5) / (1 + Real.exp 5) ^ 2 =
        (1 + 10 * Real.exp 5) / (1 + Real.exp 5) ^ 2 by
      field_simp [(add_pos zero_lt_one (Real.exp_pos 5)).ne']; ring]
    rw [div_lt_iff₀ hden_pos]
    nlinarith only [hexp5]
  exact htilde_lt.trans hlog_gt

/-- Upper bound relating `logisticF1` at `(theta3, theta4)` to the exact NLEH sigmoid. -/
theorem logisticF1_le_exact_sigmoid {β Ps ω0 ν z1j z₁ : ℝ} (hβ : 0 ≤ β) (hPs : 0 ≤ Ps)
    (hω0 : 0 ≤ ω0) (hz1j : 0 < z1j) (hz1 : 0 < z₁) :
    logisticF1 (theta3 β Ps ω0 z1j) (theta4 β Ps ω0 ν z1j) z₁ ≤
      1 / (1 + Real.exp (-β * Ps * ω0 / z₁ + β * ν)) := by
  rw [logisticF1_eq_exp_z1Tilde hz1j.ne']
  have hmul := mul_le_mul_of_nonneg_left (lemma3_z1Tilde_le hz1j hz1)
    (mul_nonneg (mul_nonneg hβ hPs) hω0)
  have hlin : -β * Ps * ω0 / z₁ + β * ν ≤ -β * Ps * ω0 * z1Tilde z1j z₁ + β * ν := by
    linarith [show -β * Ps * ω0 / z₁ = -(β * Ps * ω0 * (1 / z₁)) by ring,
      show -β * Ps * ω0 * z1Tilde z1j z₁ = -(β * Ps * ω0 * z1Tilde z1j z₁) by ring]
  exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.exp_le_exp.mpr hlin])

end NLEHSurrogateAndConvexity

section NLEHLinearizedTrajectorySCA

/-- Linearized NLEH sigmoidal energy kernel `\tilde{F}_1` in `\mathcal{P}_{2.2}^{\mathbf{q}}`.
-/
noncomputable def nlehEnergyKernel (β ν Ps ω0 z1j z₁ : ℝ) : ℝ :=
  tildeF1 (theta3 β Ps ω0 z1j) (theta4 β Ps ω0 ν z1j) z1j z₁

/-- Unfolding lemma for `nlehEnergyKernel`. -/
theorem nlehEnergyKernel_def (β ν Ps ω0 z1j z₁ : ℝ) : nlehEnergyKernel β ν Ps ω0 z1j z₁ =
    tildeF1 (theta3 β Ps ω0 z1j) (theta4 β Ps ω0 ν z1j) z1j z₁ := by rfl

/-- Tightness of `nlehEnergyKernel` at `z₁ = z1j` whenever `z1j ≠ 0`. -/
theorem nlehEnergyKernel_self {β ν Ps ω0 z1j : ℝ} (hz1j : z1j ≠ 0) :
    nlehEnergyKernel β ν Ps ω0 z1j z1j = 1 / (1 + Real.exp (-β * Ps * ω0 / z1j + β * ν)) := by
  rw [nlehEnergyKernel_def, tildeF1_self, logisticF1_eq_exp_z1Tilde hz1j, z1Tilde_self]; ring_nf

/-- In the convex regime, `nlehEnergyKernel` lower-bounds the exact NLEH sigmoid in `z₁`. -/
theorem nlehEnergyKernel_le_exact {β ν Ps ω0 z1j z₁ : ℝ} (hβ : 0 ≤ β) (hPs : 0 ≤ Ps)
    (hω0 : 0 ≤ ω0) (hz1j : 0 < z1j) (hz1 : 0 < z₁)
    (hRegJ : 0 ≤ theta3 β Ps ω0 z1j * z1j + theta4 β Ps ω0 ν z1j)
    (hReg1 : 0 ≤ theta3 β Ps ω0 z1j * z₁ + theta4 β Ps ω0 ν z1j) :
    nlehEnergyKernel β ν Ps ω0 z1j z₁ ≤ 1 / (1 + Real.exp (-β * Ps * ω0 / z₁ + β * ν)) := by
  rw [nlehEnergyKernel_def]
  exact (eq63_tildeF1_le_logisticF1 (theta3_nonneg hβ hPs hω0 z1j) hRegJ hReg1).trans
    (logisticF1_le_exact_sigmoid hβ hPs hω0 hz1j hz1)

/-- Feasibility predicate for the linearized convex SCA trajectory subproblem
`\mathcal{P}_{2.2}^{\mathbf{q}}`. -/
def IsP22QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ) (ws wd qI qF : HorizPos)
    (η τ z1j z2j : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) (z₁ z₂ : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
    scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ≤ scaUplinkDataQ B δt ω0 Ps τ z1j z₁ + σ * S ∧
    S ≤ scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ∧
    (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
      ∑ i ∈ Finset.Iic n, (1 - τ i) * δt * (Ξ / (1 - nlehOffset β ν)) *
        (tildeF1 (theta3 β Ps ω0 (z1j i)) (theta4 β Ps ω0 ν (z1j i)) (z1j i) (z₁ i) -
          nlehOffset β ν)) ∧
    IsTrajectoryFeasible q qI qF Vmax δt

/-- Characterization of `IsP22QFeasible`. -/
@[simp, grind =]
theorem isP22QFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ)
    (ws wd qI qF : HorizPos) (η τ z1j z2j : Fin N → ℝ) (q : Fin (N + 1) → HorizPos)
    (z₁ z₂ : Fin N → ℝ) :
    IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ z1j z2j q z₁ z₂ ↔
      (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
        scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ≤
          scaUplinkDataQ B δt ω0 Ps τ z1j z₁ + σ * S ∧
        S ≤ scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ∧
        (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
          ∑ i ∈ Finset.Iic n, (1 - τ i) * δt * (Ξ / (1 - nlehOffset β ν)) *
            (tildeF1 (theta3 β Ps ω0 (z1j i)) (theta4 β Ps ω0 ν (z1j i)) (z1j i) (z₁ i) -
              nlehOffset β ν)) ∧
        IsTrajectoryFeasible q qI qF Vmax δt := Iff.rfl

/-- Any `IsP2QFeasible` trajectory lifted via canonical slack variables is feasible for
`\mathcal{P}_{2.2}^{\mathbf{q}}` expanded at itself. -/
theorem isP22QFeasible_self {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ}
    {ws wd qI qF : HorizPos} {η τ : Fin N → ℝ} {q : Fin (N + 1) → HorizPos}
    (hα : 0 < α) (hH : 0 < H)
    (h : IsP2QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ q) :
    let z1 := canonicalSlackZ1 α H ws q; let z2 := canonicalSlackZ2 α H wd q
    IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ z1 z2 q z1 z2 := by
  rcases (isP2QFeasible_iff ..).mp h with ⟨hCache, hDem, hEng, hTraj⟩
  refine (isP22QFeasible_iff ..).mpr ⟨fun n ↦ ⟨canonicalSlackZ1_pos α hH ws q n,
      canonicalSlackZ2_pos α hH wd q n⟩,
    fun n ↦ by rw [canonicalSlackZ1_def, rpow_half_mul_two_div (by positivity) hα.ne'],
    fun n ↦ by rw [canonicalSlackZ2_def, rpow_half_mul_two_div (by positivity) hα.ne'], ?_, ?_, ?_,
    hTraj⟩
  · rw [scaThroughputQ_self, scaUplinkDataQ_self, slackThroughput_canonical_eq,
      slackUplinkData_canonical_eq]
    exact (isCacheFeasible_iff ..).mp hCache
  · rw [scaThroughputQ_self, slackThroughput_canonical_eq]; exact (isDemandFeasible_iff ..).mp hDem
  · rw [isCumulativeNLEHEnergyFeasible_iff] at hEng
    refine fun n ↦ (hEng n).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hk := nlehEnergyKernel_self (β := β) (ν := ν) (Ps := Ps) (ω0 := ω0)
      (canonicalSlackZ1_pos α hH ws q i).ne'
    rw [nlehEnergyKernel_def] at hk
    rw [nlehHarvestedEnergy_def, hk, canonicalSlackZ1_def]

/-- In the convex NLEH regime, every `IsP22QFeasible` tuple satisfies destination demand,
cumulative NLEH energy feasibility, and UAV trajectory feasibility. -/
theorem isDemand_and_energy_feasible_of_isP22QFeasible {N : ℕ}
    {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax : ℝ} {ws wd qI qF : HorizPos}
    {η τ z1j z2j : Fin N → ℝ} {q : Fin (N + 1) → HorizPos} {z₁ z₂ : Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β) (hτ : IsDTSBoxFeasible τ)
    (hη : ∀ n : Fin N, 0 ≤ η n) (hz1j : ∀ n : Fin N, 0 < z1j n) (hz2j : ∀ n : Fin N, 0 < z2j n)
    (hRegJ : ∀ n : Fin N, 0 ≤ theta3 β Ps ω0 (z1j n) * z1j n + theta4 β Ps ω0 ν (z1j n))
    (hReg1 : ∀ n : Fin N, 0 ≤ theta3 β Ps ω0 (z1j n) * z₁ n + theta4 β Ps ω0 ν (z1j n))
    (h : IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF η τ z1j z2j q z₁ z₂) :
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
      IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws ∧
      IsTrajectoryFeasible q qI qF Vmax δt := by
  rcases (isP22QFeasible_iff ..).mp h with ⟨hzpos, hq1, hq2, _, hDem, hEng, hTraj⟩
  have hτ_box := (isDTSBoxFeasible_iff ..).mp hτ
  have hDemand : IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) :=
    (isDemandFeasible_iff ..).mpr (hDem.trans (scaThroughputQ_le_totalThroughput hα hH hB hδt hΘ hPs
      (fun n ↦ (hτ_box n).1) hη hz1j hz2j (fun n ↦ (hzpos n).1) (fun n ↦ (hzpos n).2) hq1 hq2))
  have hEnergy : IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws := by
    rw [isCumulativeNLEHEnergyFeasible_iff]
    refine fun n ↦ (hEng n).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hc1 := canonicalSlackZ1_pos α hH ws q i
    rw [canonicalSlackZ1_def] at hc1
    have hle1 := rpow_le_of_le_rpow_two_div hα (by positivity) (hzpos i).1 (hq1 i)
    have hk_le : tildeF1 (theta3 β Ps ω0 (z1j i)) (theta4 β Ps ω0 ν (z1j i)) (z1j i) (z₁ i) ≤
        1 / (1 + Real.exp (-β * Ps * ω0 / z₁ i + β * ν)) := by
      simpa only [nlehEnergyKernel_def] using
        nlehEnergyKernel_le_exact hβ hPs hω0 (hz1j i) (hzpos i).1 (hRegJ i) (hReg1 i)
    have hmul := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hc1 hle1)
      (mul_nonneg (mul_nonneg hβ hPs) hω0)
    have hexp_arg : -β * Ps * ω0 / (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2) + β * ν ≤
        -β * Ps * ω0 / z₁ i + β * ν := by
      linarith [show -β * Ps * ω0 / (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2) =
          -(β * Ps * ω0 * (1 / (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2))) by ring,
        show -β * Ps * ω0 / z₁ i = -(β * Ps * ω0 * (1 / z₁ i)) by ring]
    have hsig_le : 1 / (1 + Real.exp (-β * Ps * ω0 / z₁ i + β * ν)) ≤
        1 / (1 + Real.exp (-β * Ps * ω0 /
          (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2) + β * ν)) :=
      one_div_le_one_div_of_le (add_pos zero_lt_one (Real.exp_pos _))
        (by linarith [Real.exp_le_exp.mpr hexp_arg])
    have hcoeff_nn := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hτ_box i).2) hδt)
      (div_nonneg hΞ (one_sub_nlehOffset_pos β ν).le)
    rw [nlehHarvestedEnergy_def]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hk_le.trans hsig_le) _) hcoeff_nn
  exact ⟨hDemand, hEnergy, hTraj⟩

end NLEHLinearizedTrajectorySCA

section Algorithm2AndConvergence

/-- One outer block-coordinate / SCA iteration `(ηCur, qCur) ↦ (τNext, ηNext, qNext)` of
Algorithm 2. -/
def IsAlg2Step {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (ηCur : Fin N → ℝ) (qCur : Fin (N + 1) → HorizPos)
    (τNext ηNext : Fin N → ℝ) (qNext : Fin (N + 1) → HorizPos)
    (z₁Next z₂Next : Fin N → ℝ) : Prop :=
  IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos qCur) ηCur τNext ∧
    (∀ τ, IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos qCur) ηCur τ →
      totalThroughput B δt Θ Ps α H ws wd τ ηCur (activeSlotPos qCur) ≤
        totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur)) ∧
    IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur ηNext ∧
    (∀ η, IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur η →
      varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) η ≤
        varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) ηNext) ∧
    IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF ηNext τNext
      (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) qNext z₁Next z₂Next ∧
    (∀ q z₁ z₂, IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF ηNext τNext
      (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) q z₁ z₂ →
      scaThroughputQ B δt Θ Ps τNext ηNext
        (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁ z₂ ≤
        scaThroughputQ B δt Θ Ps τNext ηNext
          (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁Next z₂Next)

/-- Characterization of `IsAlg2Step`. -/
@[simp, grind =]
theorem isAlg2Step_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (ηCur : Fin N → ℝ) (qCur : Fin (N + 1) → HorizPos)
    (τNext ηNext : Fin N → ℝ) (qNext : Fin (N + 1) → HorizPos)
    (z₁Next z₂Next : Fin N → ℝ) :
    IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF ηCur qCur
        τNext ηNext qNext z₁Next z₂Next ↔
      IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos qCur) ηCur τNext ∧
        (∀ τ, IsP2TauFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S ws wd (activeSlotPos qCur) ηCur τ →
          totalThroughput B δt Θ Ps α H ws wd τ ηCur (activeSlotPos qCur) ≤
            totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur)) ∧
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur ηNext ∧
        (∀ η, IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur η →
          varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) η ≤
            varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) ηNext) ∧
        IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF ηNext τNext
          (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) qNext z₁Next z₂Next ∧
        (∀ q z₁ z₂, IsP22QFeasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ws wd qI qF ηNext τNext
          (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) q z₁ z₂ →
          scaThroughputQ B δt Θ Ps τNext ηNext
            (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁ z₂ ≤
            scaThroughputQ B δt Θ Ps τNext ηNext
              (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁Next z₂Next) :=
  Iff.rfl

/-- Optimizing the NLEH DTS block preserves or increases total throughput from `IsP2Feasible`. -/
theorem alg2_step_tau_mono {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hCur : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    totalThroughput B δt Θ Ps α H ws wd τCur ηCur (activeSlotPos qCur) ≤
      totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur) :=
  ((isAlg2Step_iff ..).mp hStep).2.1 τCur ((isP2Feasible_iff_isP2TauFeasible ..).mp hCur).1

/-- Exact SCA lower-bound chain for the backscatter update block of Algorithm 2. -/
theorem alg2_step_eta_chain {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hCur : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    let φ1 := fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd
    totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur) =
        varphi4 B δt τNext φ1 ηCur ∧
      varphi4 B δt τNext φ1 ηCur ≤ varphi4 B δt τNext φ1 ηNext ∧
      varphi4 B δt τNext φ1 ηNext ≤
        totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qCur) := by
  rcases (isP2Feasible_iff ..).mp hCur with ⟨_, _, _, _, _, hCurBox⟩
  rcases (isAlg2Step_iff ..).mp hStep with ⟨hTauFeas, _, _, hEtaOpt, _⟩
  rcases (isP2TauFeasible_iff ..).mp hTauFeas with ⟨hTauCache, hTauDem, _, _⟩
  exact ⟨totalThroughput_eq_varphi4 .., hEtaOpt ηCur (isP11EtaFeasible_self
    ((isP1EtaFeasible_iff ..).mpr ⟨hTauCache, hTauDem, hCurBox⟩)),
    (totalThroughput_eq_varphi4 ..).symm.le⟩

/-- Exact Taylor-and-slack lower-bound chain for the NLEH trajectory update block of Algorithm 2.
-/
theorem alg2_step_q_chain {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hCur : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    let z1Cur := canonicalSlackZ1 α H ws qCur; let z2Cur := canonicalSlackZ2 α H wd qCur
    totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qCur) =
        scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z1Cur z2Cur ∧
      scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z1Cur z2Cur ≤
        scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z₁Next z₂Next ∧
      scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z₁Next z₂Next ≤
        slackThroughput B δt Θ Ps τNext ηNext z₁Next z₂Next ∧
      slackThroughput B δt Θ Ps τNext ηNext z₁Next z₂Next ≤
        totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qNext) := by
  intro z1Cur z2Cur
  rcases (isP2Feasible_iff ..).mp hCur with ⟨_, _, _, hCurTraj, _, hCurBox⟩
  rcases (isAlg2Step_iff ..).mp hStep with ⟨hTauFeas, _, hEtaFeas, _, hQFeas, hQOpt⟩
  rcases (isP2TauFeasible_iff ..).mp hTauFeas with ⟨_, _, hTauEng, hTauBox⟩
  have hτ_nn : ∀ n, 0 ≤ τNext n := fun n ↦ ((isDTSBoxFeasible_iff ..).mp hTauBox n).1
  have hηCur_nn : ∀ n, 0 ≤ ηCur n := fun n ↦ ((isBackscatterBoxFeasible_iff ..).mp hCurBox).2 n |>.1
  rcases (isP1EtaFeasible_iff ..).mp
      (isP1EtaFeasible_of_isP11EtaFeasible hB hδt hΘ hPs hτ_nn hηCur_nn hEtaFeas) with
    ⟨hNextCache, hNextDem, hNextBox⟩
  have hηNext_nn : ∀ n, 0 ≤ ηNext n :=
    fun n ↦ ((isBackscatterBoxFeasible_iff ..).mp hNextBox).2 n |>.1
  have hCurP22Q := isP22QFeasible_self hα hH
    ((isP2QFeasible_iff ..).mpr ⟨hNextCache, hNextDem, hTauEng, hCurTraj⟩)
  rcases (isP22QFeasible_iff ..).mp hQFeas with ⟨hzpos, hq1, hq2, _⟩
  exact ⟨by rw [scaThroughputQ_self, slackThroughput_canonical_eq],
    hQOpt qCur z1Cur z2Cur hCurP22Q,
    scaThroughputQ_le_slackThroughput hB hδt hΘ hPs hτ_nn hηNext_nn
      (fun n ↦ canonicalSlackZ1_pos α hH ws qCur n) (fun n ↦ canonicalSlackZ2_pos α hH wd qCur n)
      (fun n ↦ (hzpos n).1) (fun n ↦ (hzpos n).2),
    slackThroughput_le_totalThroughput hα hH hB hδt hΘ hPs hτ_nn hηNext_nn
      (fun n ↦ (hzpos n).1) (fun n ↦ (hzpos n).2) hq1 hq2⟩

/-- Single-step throughput monotonicity of Algorithm 2 from any `IsP2Feasible` iterate. -/
theorem alg2_step_throughput_mono {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hCur : IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    totalThroughput B δt Θ Ps α H ws wd τCur ηCur (activeSlotPos qCur) ≤
      totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qNext) := by
  have h1 := alg2_step_tau_mono hCur hStep
  obtain ⟨h2a, h2b, h2c⟩ := alg2_step_eta_chain hCur hStep
  obtain ⟨h3a, h3b, h3c, h3d⟩ := alg2_step_q_chain hα hH hB hδt hΘ hPs hCur hStep
  linarith

/-- An infinite sequence of Algorithm 2 iterates starting from an `IsP2Feasible` initial point
and advancing by `IsAlg2Step` at every step `j : ℕ`. -/
def IsAlg2IterateSeq {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (τ η : ℕ → Fin N → ℝ) (q : ℕ → Fin (N + 1) → HorizPos)
    (z₁ z₂ : ℕ → Fin N → ℝ) : Prop :=
  IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF (q 0) (η 0) (τ 0) ∧
    ∀ j : ℕ, IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF
      (η j) (q j) (τ (j + 1)) (η (j + 1)) (q (j + 1)) (z₁ (j + 1)) (z₂ (j + 1))

/-- Characterization of `IsAlg2IterateSeq`. -/
@[simp, grind =]
theorem isAlg2IterateSeq_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (τ η : ℕ → Fin N → ℝ) (q : ℕ → Fin (N + 1) → HorizPos)
    (z₁ z₂ : ℕ → Fin N → ℝ) :
    IsAlg2IterateSeq B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂ ↔
      IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF (q 0) (η 0) (τ 0) ∧
        ∀ j : ℕ, IsAlg2Step B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF
          (η j) (q j) (τ (j + 1)) (η (j + 1)) (q (j + 1)) (z₁ (j + 1)) (z₂ (j + 1)) :=
  Iff.rfl

/-- In the convex NLEH regime, every iterate of `IsAlg2IterateSeq` satisfies demand, cumulative
NLEH energy, trajectory, DTS box, and backscatter box feasibility. -/
theorem alg2_seq_partial_feasible {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β)
    (hRegJ : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) *
      canonicalSlackZ1 α H ws (q k) i + theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hReg1 : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) * z₁ (k + 1) i +
      theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hSeq : IsAlg2IterateSeq B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (j : ℕ) :
    IsDemandFeasible B δt Θ Ps α H S ws wd (τ j) (η j) (activeSlotPos (q j)) ∧
      IsCumulativeNLEHEnergyFeasible (τ j) (activeSlotPos (q j)) δt Pc Ξ β ν Ps ω0 α H ws ∧
      IsTrajectoryFeasible (q j) qI qF Vmax δt ∧
      IsDTSBoxFeasible (τ j) ∧ IsBackscatterBoxFeasible ηmax (η j) := by
  rcases (isAlg2IterateSeq_iff ..).mp hSeq with ⟨h0, hStep⟩
  cases j with
  | zero =>
    rcases (isP2Feasible_iff ..).mp h0 with ⟨_, hD, hE, hT, hB1, hB2⟩; exact ⟨hD, hE, hT, hB1, hB2⟩
  | succ k =>
    rcases (isAlg2Step_iff ..).mp (hStep k) with ⟨hTau, _, hEta, _, hQ, _⟩
    have hTauBox := ((isP2TauFeasible_iff ..).mp hTau).2.2.2
    have hEtaBox := ((isP11EtaFeasible_iff ..).mp hEta).2.2
    have hDE := isDemand_and_energy_feasible_of_isP22QFeasible hα hH hB hδt hω0 hΘ hPs hΞ hβ
      hTauBox (fun n ↦ ((isBackscatterBoxFeasible_iff ..).mp hEtaBox).2 n |>.1)
      (fun n ↦ canonicalSlackZ1_pos α hH ws (q k) n)
      (fun n ↦ canonicalSlackZ2_pos α hH wd (q k) n) (hRegJ k) (hReg1 k) hQ
    exact ⟨hDE.1, hDE.2.1, hDE.2.2, hTauBox, hEtaBox⟩

/-- When `IsCacheFeasible` and the convex NLEH regime hold along the iterate sequence, every iterate
is `IsP2Feasible`. -/
theorem alg2_seq_isP2Feasible_of_cache {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β)
    (hRegJ : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) *
      canonicalSlackZ1 α H ws (q k) i + theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hReg1 : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) * z₁ (k + 1) i +
      theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hSeq : IsAlg2IterateSeq B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (hCache : ∀ j, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) (η j) (activeSlotPos (q j)))
    (j : ℕ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF (q j) (η j) (τ j) := by
  obtain ⟨hD, hE, hT, hB1, hB2⟩ :=
    alg2_seq_partial_feasible hα hH hB hδt hω0 hΘ hPs hΞ hβ hRegJ hReg1 hSeq j
  exact (isP2Feasible_iff ..).mpr ⟨hCache j, hD, hE, hT, hB1, hB2⟩

/-- Total throughput along an `IsAlg2IterateSeq` satisfying `IsCacheFeasible` and the convex NLEH
regime at each iterate is non-decreasing. -/
theorem alg2_seq_throughput_monotone {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β)
    (hRegJ : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) *
      canonicalSlackZ1 α H ws (q k) i + theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hReg1 : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) * z₁ (k + 1) i +
      theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hSeq : IsAlg2IterateSeq B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (hCache : ∀ j, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) (η j) (activeSlotPos (q j))) :
    Monotone (fun j : ℕ ↦
      totalThroughput B δt Θ Ps α H ws wd (τ j) (η j) (activeSlotPos (q j))) :=
  monotone_nat_of_le_succ fun j ↦
    alg2_step_throughput_mono hα hH hB hδt hΘ hPs
      (alg2_seq_isP2Feasible_of_cache hα hH hB hδt hω0 hΘ hPs hΞ hβ hRegJ hReg1 hSeq hCache j)
      (((isAlg2IterateSeq_iff ..).mp hSeq).2 j)

/-- Convergence of the total throughput sequence along any cache-feasible `IsAlg2IterateSeq` in the
convex NLEH regime. -/
theorem alg2_seq_throughput_converges {N : ℕ} {B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hΞ : 0 ≤ Ξ) (hβ : 0 ≤ β)
    (hRegJ : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) *
      canonicalSlackZ1 α H ws (q k) i + theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hReg1 : ∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) * z₁ (k + 1) i +
      theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i))
    (hSeq : IsAlg2IterateSeq B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (hCache : ∀ j, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) (η j) (activeSlotPos (q j))) :
    ∃ L : ℝ, Tendsto
      (fun j : ℕ ↦ totalThroughput B δt Θ Ps α H ws wd (τ j) (η j) (activeSlotPos (q j)))
      atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun j ↦ totalThroughput B δt Θ Ps α H ws wd (τ j) (η j) (activeSlotPos (q j))
  have hMono := alg2_seq_throughput_monotone hα hH hB hδt hω0 hΘ hPs hΞ hβ hRegJ hReg1 hSeq hCache
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨(N : ℝ) * δt * (B * Real.logb 2
      (1 + Θ * ηmax * Ps / ((H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2)))), ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨_, _, _, hτBox, hηBox⟩ :=
      alg2_seq_partial_feasible hα hH hB hδt hω0 hΘ hPs hΞ hβ hRegJ hReg1 hSeq j
    exact totalThroughput_le_upperBound_of_isBackscatterBoxFeasible hB hδt hΘ hPs hα.le hH
      hτBox hηBox
  exact ⟨⨆ j, f j, tendsto_atTop_ciSup hMono hBdd⟩

private lemma thetaFactor_one_one_bounds : 1 / 3 < thetaFactor 1 1 ∧ thetaFactor 1 1 < 1 := by
  rw [thetaFactor_def]
  have hE := Real.eulerMascheroniConstant_lt_two_thirds
  have h1 : Real.exp (-Real.eulerMascheroniConstant) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have h2 : 1 / 3 < Real.exp (-Real.eulerMascheroniConstant) := by
    linarith [Real.add_one_le_exp (-Real.eulerMascheroniConstant)]
  simp only [one_pow, mul_one, div_one]; exact ⟨h2, h1⟩

private lemma vec2_ne_of_x {x1 y1 x2 y2 : ℝ} (h : x1 ≠ x2) : vec2 x1 y1 ≠ vec2 x2 y2 := fun heq ↦
  h (by simpa using congrArg (fun v : HorizPos ↦ v 0) heq)

private lemma norm_sq_vec2_x {x1 x2 : ℝ} : ‖vec2 x1 0 - vec2 x2 0‖ ^ 2 = (x1 - x2) ^ 2 := by
  rw [norm_sq_vec2_sub]; ring

/-- Non-vacuity witness showing that `IsAlg2IterateSeq`, `∀ j, IsCacheFeasible`, and the convex
NLEH regime are jointly inhabited on a non-degenerate 2D instance. -/
theorem exists_isAlg2IterateSeq_nondegenerate :
    ∃ (B δt ω0 σdSq Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
      (τ η : ℕ → Fin 1 → ℝ) (q : ℕ → Fin 2 → HorizPos) (z₁ z₂ : ℕ → Fin 1 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < Ξ ∧ 0 < β ∧ 0 < ν ∧
        0 < α ∧ 0 < H ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧
        ws ≠ wd ∧ qI ≠ qF ∧
        IsAlg2IterateSeq B δt ω0 (thetaFactor ω0 σdSq) Ps Pc Ξ β ν α H σ S Vmax ηmax
          ws wd qI qF τ η q z₁ z₂ ∧
        (∀ j, IsCacheFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps α H σ S
          ws wd (τ j) (η j) (activeSlotPos (q j))) ∧
        (∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) *
          canonicalSlackZ1 α H ws (q k) i + theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i)) ∧
        (∀ k i, 0 ≤ theta3 β Ps ω0 (canonicalSlackZ1 α H ws (q k) i) * z₁ (k + 1) i +
          theta4 β Ps ω0 ν (canonicalSlackZ1 α H ws (q k) i)) := by
  let Θ := thetaFactor 1 1; let ws := vec2 0 0; let wd := vec2 1 0
  let qI := vec2 0 0; let qF := vec2 1 0; let q0 : Fin 2 → HorizPos := ![vec2 0 0, vec2 1 0]
  let Pc := chi2 1 1 1 7 12 1 2 1 (activeSlotPos q0 0) ws
  let τ0 : Fin 1 → ℝ := fun _ ↦ 1 / 2; let η0 : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let z10 := canonicalSlackZ1 2 1 ws q0; let z20 := canonicalSlackZ2 2 1 wd q0
  have hPc_pos : 0 < Pc :=
    chi2_pos one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos one_pos _ _
  have hΘ := thetaFactor_one_one_bounds
  have hns : ‖activeSlotPos q0 0 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1; rw [norm_sq_vec2_x]; norm_num
  have hnd : ‖activeSlotPos q0 0 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0; rw [norm_sq_vec2_x]; norm_num
  have hz10_val : z10 0 = 2 := by dsimp [z10]; rw [canonicalSlackZ1_def, hns]; norm_num
  have hz20_val : z20 0 = 1 := by dsimp [z20]; rw [canonicalSlackZ2_def, hnd]; norm_num
  have hcache0 : IsCacheFeasible 1 1 1 Θ 12 2 1 1 (1 / 4) ws wd τ0 η0 (activeSlotPos q0) := by
    rw [isCacheFeasible_iff, totalThroughput_def, totalUplinkData_def, Fin.sum_univ_one,
      Fin.sum_univ_one, one_mul, one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      Real.rpow_one, hns, hnd]
    have hpos : 0 < 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) := by
      have : 1 / 3 < Θ := hΘ.1; norm_num [η0]; positivity
    have hle : 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) ≤ 1 + 1 * 12 / (1 ^ 2 + 1) := by
      have : Θ < 1 := hΘ.2; norm_num [η0]; linarith
    have hlog := Real.logb_le_logb_of_le one_lt_two hpos hle
    norm_num [τ0] at hlog ⊢; linarith
  have hdem0 : IsDemandFeasible 1 1 Θ 12 2 1 (1 / 4) ws wd τ0 η0 (activeSlotPos q0) := by
    rw [isDemandFeasible_iff, totalThroughput_def, Fin.sum_univ_one, one_mul,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hns, hnd]
    have hge : 2 ≤ 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) := by
      have : 1 / 3 < Θ := hΘ.1; norm_num [η0]; linarith
    have hlog := (Real.logb_self_eq_one one_lt_two).symm.trans_le
      (Real.logb_le_logb_of_le one_lt_two zero_lt_two hge)
    norm_num [τ0]; linarith
  have heng0 : IsCumulativeNLEHEnergyFeasible τ0 (activeSlotPos q0) 1 Pc 1 1 7 12 1 2 1 ws :=
    IsSlotNLEHEnergyFeasible.isCumulativeNLEHEnergyFeasible
      ((isSlotNLEHEnergyFeasible_iff ..).mpr fun n ↦ by
        rw [Fin.eq_zero n, backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_chi2_mul]
        change τ0 0 * 1 * Pc ≤ (1 - τ0 0) * Pc; norm_num [τ0])
  have htraj0 : IsTrajectoryFeasible q0 qI qF 2 1 :=
    (isTrajectoryFeasible_iff ..).mpr ⟨fun n ↦ by
      rw [Fin.eq_zero n, maxStepDist_def]
      have hsq : ‖q0 1 - q0 0‖ ^ 2 = 1 := by
        change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1; rw [norm_sq_vec2_x]; norm_num
      have hn : ‖q0 1 - q0 0‖ = 1 := by nlinarith [norm_nonneg (q0 1 - q0 0)]
      simpa using hn.le.trans (by norm_num), rfl, rfl⟩
  have hτ0 : IsDTSBoxFeasible τ0 := (isDTSBoxFeasible_iff ..).mpr fun _ ↦ by norm_num [τ0]
  have hη0 : IsBackscatterBoxFeasible (1 / 2) η0 :=
    (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η0]⟩
  have hP2_0 : IsP2Feasible 1 1 1 Θ 12 Pc 1 1 7 2 1 1 (1 / 4) 2 (1 / 2) ws wd qI qF q0 η0 τ0 :=
    (isP2Feasible_iff ..).mpr ⟨hcache0, hdem0, heng0, htraj0, hτ0, hη0⟩
  have hStep0 : IsAlg2Step 1 1 1 Θ 12 Pc 1 1 7 2 1 1 (1 / 4) 2 (1 / 2) ws wd qI qF
      η0 q0 τ0 η0 q0 z10 z20 := by
    refine (isAlg2Step_iff ..).mpr ⟨((isP2Feasible_iff_isP2TauFeasible ..).mp hP2_0).1, ?_,
      isP11EtaFeasible_self ((isP1EtaFeasible_iff ..).mpr ⟨hcache0, hdem0, hη0⟩), ?_,
      isP22QFeasible_self zero_lt_two one_pos ((isP2Feasible_iff_isP2QFeasible ..).mp hP2_0).1, ?_⟩
    · intro τ hτ
      have h0 := ((isCumulativeNLEHEnergyFeasible_iff ..).mp
        ((isP2TauFeasible_iff ..).mp hτ).2.2.1) 0
      rw [show Finset.Iic (0 : Fin 1) = {0} from by ext i; simp [Fin.eq_zero i],
        Finset.sum_singleton, Finset.sum_singleton, backcomEnergyConsumption_def,
        nlehHarvestedEnergy_eq_chi2_mul] at h0
      have hτ_le : τ 0 ≤ 1 / 2 := by change τ 0 * 1 * Pc ≤ (1 - τ 0) * Pc at h0; nlinarith [hPc_pos]
      rw [totalThroughput_def, totalThroughput_def, Fin.sum_univ_one, Fin.sum_univ_one, one_mul,
        one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hns, hnd]
      have hge : 1 ≤ 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) := by
        have : 1 / 3 < Θ := hΘ.1; norm_num [η0]; linarith
      simpa [τ0] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le zero_le_one)
        (Real.logb_nonneg one_lt_two hge)
    · intro η hη
      have hη_box := ((isBackscatterBoxFeasible_iff ..).mp
        ((isP11EtaFeasible_iff ..).mp hη).2.2).2 0
      have hφ1_nn : 0 ≤ varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd :=
        varphi1_nonneg (by linarith [hΘ.1]) (by norm_num) (activeSlotPos q0 0) ws wd
      rw [varphi4_def, varphi4_def, Fin.sum_univ_one, Fin.sum_univ_one, one_mul, one_mul]
      have harg_le : 1 + varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd * η 0 ≤
          1 + varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd * η0 0 := by
        have : η 0 ≤ η0 0 := hη_box.2
        gcongr
      have hlog_le := Real.logb_le_logb_of_le one_lt_two (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg hφ1_nn hη_box.1)) harg_le
      exact mul_le_mul_of_nonneg_left hlog_le (by norm_num [τ0])
    · intro q z₁ z₂ hQ
      rcases (isP22QFeasible_iff ..).mp hQ with ⟨_, hq1, hq2, _, _, _, hqT⟩
      have hq_act : activeSlotPos q 0 = activeSlotPos q0 0 := by
        rw [activeSlotPos_apply, activeSlotPos_apply]
        exact ((isTrajectoryFeasible_iff ..).mp hqT).2.2
      have hz1_ge : z10 0 ≤ z₁ 0 := by
        have h1 := hq1 0; rw [hq_act, hns, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
        linarith [hz10_val]
      have hz2_ge : z20 0 ≤ z₂ 0 := by
        have h2 := hq2 0; rw [hq_act, hnd, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h2
        linarith [hz20_val]
      rw [scaThroughputQ_def, scaThroughputQ_def, Fin.sum_univ_one, Fin.sum_univ_one, one_mul,
        one_mul, theta2_self, theta2_def]
      have hlog2 := Real.log_pos one_lt_two
      have hΘ_nn' : 0 ≤ Θ * η0 0 * 12 := by norm_num [η0]; linarith [hΘ.1]
      have ht1 : 0 ≤ Θ * η0 0 * 12 * (z₁ 0 - z10 0) /
          (z10 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2) :=
        div_nonneg (mul_nonneg hΘ_nn' (sub_nonneg.mpr hz1_ge))
          (by rw [hz10_val, hz20_val]; positivity)
      have ht2 : 0 ≤ Θ * η0 0 * 12 * (z₂ 0 - z20 0) /
          (z20 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2) :=
        div_nonneg (mul_nonneg hΘ_nn' (sub_nonneg.mpr hz2_ge))
          (by rw [hz10_val, hz20_val]; positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num [τ0])
  have hReg0 : ∀ i : Fin 1, 0 ≤ theta3 1 12 1 (z10 i) * z10 i + theta4 1 12 1 7 (z10 i) :=
    fun i ↦ by rw [Fin.eq_zero i, theta3_def, theta4_def, hz10_val]; norm_num
  exact ⟨1, 1, 1, 1, 12, Pc, 1, 1, 7, 2, 1, 1, 1 / 4, 2, 1 / 2, ws, wd, qI, qF,
    fun _ ↦ τ0, fun _ ↦ η0, fun _ ↦ q0, fun _ ↦ z10, fun _ ↦ z20,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hPc_pos, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, vec2_ne_of_x (by norm_num), vec2_ne_of_x (by norm_num),
    (isAlg2IterateSeq_iff ..).mpr ⟨hP2_0, fun _ ↦ hStep0⟩, fun _ ↦ hcache0,
    fun _ i ↦ hReg0 i, fun _ i ↦ hReg0 i⟩

end Algorithm2AndConvergence

section CumulativeVsSlotwiseNLEH

/-- Two-slot separation showing cumulative NLEH feasibility strictly outperforms every slot-wise
NLEH feasible schedule in `totalThroughput` on a genuine `N = 2` trajectory. -/
theorem twoSlot_cumulative_nleh_beats_slotwise :
    ∃ (B δt ω0 σdSq Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
      (ws wd qI qF : HorizPos) (q : Fin 3 → HorizPos) (η τCum : Fin 2 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < Ξ ∧ 0 < β ∧ 0 < ν ∧
        0 < α ∧ 0 < H ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧
        ws ≠ wd ∧ qI ≠ qF ∧
        IsP2Feasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc Ξ β ν α H σ S Vmax ηmax
          ws wd qI qF q η τCum ∧
        ∀ τSlot : Fin 2 → ℝ, IsDTSBoxFeasible τSlot →
          IsSlotNLEHEnergyFeasible τSlot (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws →
          totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd τSlot η (activeSlotPos q) <
            totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd τCum η (activeSlotPos q) := by
  let Θ := thetaFactor 1 1; let ws := vec2 0 0; let wd := vec2 2 0
  let qI := vec2 0 0; let qF := vec2 1 0
  let q : Fin 3 → HorizPos := ![vec2 0 0, vec2 0 0, vec2 1 0]
  let η : Fin 2 → ℝ := fun _ ↦ 1 / 2; let τCum : Fin 2 → ℝ := ![0, 1]
  let Pc := chi2 1 1 1 1 12 1 2 1 (activeSlotPos q 0) ws
  have hPc_pos : 0 < Pc :=
    chi2_pos one_pos one_pos one_pos one_pos (by norm_num) one_pos one_pos _ _
  have hΘ := thetaFactor_one_one_bounds
  have hns0 : ‖activeSlotPos q 0 - ws‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 0 - vec2 0 0‖ ^ 2 = 0; rw [norm_sq_vec2_x]; norm_num
  have hnd0 : ‖activeSlotPos q 0 - wd‖ ^ 2 = 4 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 0 - vec2 2 0‖ ^ 2 = 4; rw [norm_sq_vec2_x]; norm_num
  have hns1 : ‖activeSlotPos q 1 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1; rw [norm_sq_vec2_x]; norm_num
  have hnd1 : ‖activeSlotPos q 1 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 2 0‖ ^ 2 = 1; rw [norm_sq_vec2_x]; norm_num
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hchi_le : chi2 1 1 1 1 12 1 2 1 (activeSlotPos q 1) ws ≤ Pc := by
    dsimp [Pc]
    rw [chi2_eq_mul_nlehHarvestedPower, chi2_eq_mul_nlehHarvestedPower, one_mul, one_mul,
      hpow2, Real.rpow_one, Real.rpow_one, hns0, hns1]
    exact (nlehHarvestedPower_strictMono one_pos one_pos one_pos).monotone (by norm_num)
  have hcache : IsCacheFeasible 1 1 1 Θ 12 2 1 (1 / 2) (1 / 4) ws wd τCum η (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_def, totalUplinkData_def, Fin.sum_univ_two,
      Fin.sum_univ_two, one_mul, one_mul, hpow2]
    simp only [Real.rpow_one, τCum, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      one_mul, hns1, hnd1]
    have hpos : 0 < 1 + Θ * η 1 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 1)) := by
      have : 1 / 3 < Θ := hΘ.1; norm_num [η]; positivity
    have hle : 1 + Θ * η 1 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 1)) ≤ 1 + 1 * 12 / (1 ^ 2 + 1) := by
      have : Θ < 1 := hΘ.2; norm_num [η]; linarith
    linarith [Real.logb_le_logb_of_le one_lt_two hpos hle]
  have hdemand : IsDemandFeasible 1 1 Θ 12 2 1 (1 / 4) ws wd τCum η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_def, Fin.sum_univ_two, one_mul, hpow2]
    simp only [Real.rpow_one, τCum, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
      one_mul, hns1, hnd1]
    have h2 := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) < (3 / 2 : ℝ) ^ 2)
    rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at h2; push_cast at h2
    have hge : 3 / 2 ≤ 1 + Θ * η 1 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 1)) := by
      have : 1 / 3 < Θ := hΘ.1; norm_num [η]; linarith
    linarith [Real.logb_le_logb_of_le one_lt_two (by norm_num) hge]
  have heng : IsCumulativeNLEHEnergyFeasible τCum (activeSlotPos q) 1 Pc 1 1 1 12 1 2 1 ws := by
    rw [isCumulativeNLEHEnergyFeasible_iff]
    refine Fin.cases ?_ (fun k ↦ ?_)
    · have hIic0 : Finset.Iic (0 : Fin 2) = {0} := by decide
      rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, backcomEnergyConsumption_def,
        nlehHarvestedEnergy_eq_chi2_mul]
      norm_num [τCum]
      exact (chi2_pos one_pos one_pos one_pos one_pos (by norm_num) one_pos one_pos _ _).le
    · rw [Fin.eq_zero k]
      have hIic1 : Finset.Iic (Fin.succ (0 : Fin 1)) = Finset.univ := by decide
      rw [hIic1, Fin.sum_univ_two, Fin.sum_univ_two, backcomEnergyConsumption_def,
        backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_chi2_mul,
        nlehHarvestedEnergy_eq_chi2_mul]
      norm_num [τCum, Pc]
  have htraj : IsTrajectoryFeasible q qI qF 2 1 :=
    (isTrajectoryFeasible_iff ..).mpr ⟨Fin.cases (by rw [maxStepDist_def]; simp [q]) fun k ↦ by
      rw [Fin.eq_zero k, maxStepDist_def]
      have hsq : ‖q 2 - q 1‖ ^ 2 = 1 := by
        change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1; rw [norm_sq_vec2_x]; norm_num
      have hn : ‖q 2 - q 1‖ = 1 := by nlinarith [norm_nonneg (q 2 - q 1)]
      simpa using hn.le.trans (by norm_num), rfl, rfl⟩
  refine ⟨1, 1, 1, 1, 12, Pc, 1, 1, 1, 2, 1, 1 / 2, 1 / 4, 2, 1 / 2, ws, wd, qI, qF, q, η, τCum,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hPc_pos, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, vec2_ne_of_x (by norm_num), vec2_ne_of_x (by norm_num),
    (isP2Feasible_iff ..).mpr ⟨hcache, hdemand, heng, htraj,
      (isDTSBoxFeasible_iff ..).mpr (Fin.cases (by norm_num [τCum])
        fun k ↦ by rw [Fin.eq_zero k]; norm_num [τCum]),
      (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩,
        fun _ ↦ by norm_num [η]⟩⟩, fun τSlot hBox hSlot ↦ ?_⟩
  rw [isSlotNLEHEnergyFeasible_iff] at hSlot
  rw [isDTSBoxFeasible_iff] at hBox
  have hs0 := hSlot 0; have hs1 := hSlot 1
  rw [backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_chi2_mul, mul_one] at hs0 hs1
  have hτ0_le : τSlot 0 ≤ 1 / 2 := by
    change τSlot 0 * Pc ≤ (1 - τSlot 0) * Pc at hs0; nlinarith [hPc_pos]
  have hτ1_le : τSlot 1 ≤ 1 / 2 := by
    have hle := mul_le_mul_of_nonneg_left hchi_le (sub_nonneg.mpr (hBox 1).2)
    nlinarith [hs1.trans hle, hPc_pos]
  rw [totalThroughput_def, totalThroughput_def, Fin.sum_univ_two, Fin.sum_univ_two, one_mul,
    one_mul, hpow2]
  simp only [Real.rpow_one, τCum, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add,
    one_mul, mul_one, hns0, hnd0, hns1, hnd1]
  have hR0_pos : 0 < 1 + Θ * η 0 * 12 / ((1 ^ 2 + 0) * (1 ^ 2 + 4)) := by
    have : 1 / 3 < Θ := hΘ.1; norm_num [η]; positivity
  have hR_lt_arg : 1 + Θ * η 0 * 12 / ((1 ^ 2 + 0) * (1 ^ 2 + 4)) <
      1 + Θ * η 1 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 1)) := by
    have : 1 / 3 < Θ := hΘ.1; norm_num [η]; linarith
  have hR_lt := Real.logb_lt_logb one_lt_two hR0_pos hR_lt_arg
  have hR0_nn := Real.logb_nonneg one_lt_two (by
    have : 1 / 3 < Θ := hΘ.1; norm_num [η]; linarith :
    1 ≤ 1 + Θ * η 0 * 12 / ((1 ^ 2 + 0) * (1 ^ 2 + 4)))
  have hR1_nn := hR0_nn.trans hR_lt.le
  dsimp [Θ] at hR_lt hR0_nn hR1_nn
  nlinarith

end CumulativeVsSlotwiseNLEH

end Papers.arxiv_2011_07955
