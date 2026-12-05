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

public import Papers.arxiv_2011_07955.LinearEHDTS
public import Papers.arxiv_2011_07955.LinearEHBackscatter

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Trajectory Optimization, SCA Subproblem, Algorithm 1, and Proposition 1 (LEH)

Formalization of Sections III-C and III-D (Eqs. (46)–(56), lines 491–567, 569–583, 589–614)
of `arXiv:2011.07955v1` (`Main_Arxiv.tex`), proved under standard Lean axioms.

## Main declarations

- **Trajectory subproblem `\mathcal{P}_1^{\mathbf{q}}`**: `IsP1QFeasible`, `isP1QFeasible_iff`,
  `isP1Feasible_iff_isP1QFeasible`.
- **Slack reformulation `\mathcal{P}_{1.1}^{\mathbf{q}}`**: `slackThroughput`,
  `slackThroughput_def`, `slackUplinkData`, `slackUplinkData_def`, `canonicalSlackZ1`,
  `canonicalSlackZ1_def`, `canonicalSlackZ1_pos`, `canonicalSlackZ2`, `canonicalSlackZ2_def`,
  `canonicalSlackZ2_pos`, `IsP11QFeasible`, `isP11QFeasible_iff`, `slackThroughput_canonical_eq`,
  `slackUplinkData_canonical_eq`, `isP11QFeasible_of_isP1QFeasible`,
  `slackThroughput_le_totalThroughput`.
- **Lemmas 2 & 3**: `theta1`, `theta1_def`, `theta1_self`, `theta2`, `theta2_def`, `theta2_self`,
  `z1Tilde`, `z1Tilde_def`, `z1Tilde_self`, `lemma2_theta1_le`, `lemma2_theta2_le`,
  `lemma3_z1Tilde_le`.
- **Linearized SCA subproblem `\mathcal{P}_{1.2}^{\mathbf{q}}`**: `scaThroughputQ`,
  `scaThroughputQ_def`, `scaThroughputQ_self`, `scaUplinkDataQ`, `scaUplinkDataQ_def`,
  `scaUplinkDataQ_self`, `IsP12QFeasible`, `isP12QFeasible_iff`, `isP12QFeasible_self`,
  `scaThroughputQ_le_slackThroughput`, `scaThroughputQ_le_totalThroughput`,
  `isDemand_and_energy_feasible_of_isP12QFeasible`.
- **Algorithm 1 & Proposition 1**: `IsAlg1Step`, `isAlg1Step_iff`, `alg1_step_tau_mono`,
  `alg1_step_eta_chain`, `alg1_step_q_chain`, `alg1_step_throughput_mono`, `IsAlg1IterateSeq`,
  `isAlg1IterateSeq_iff`, `alg1_seq_partial_feasible`, `alg1_seq_isP1Feasible_of_cache`,
  `alg1_seq_throughput_monotone`, `alg1_seq_throughput_converges`,
  `exists_isAlg1IterateSeq_nondegenerate`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`), lines 491–567, 569–583, and 589–614:
- Section III-C (Eqs. (46)–(47)): `IsP1QFeasible` through
  `slackThroughput_le_totalThroughput`.
- Lemmas 2 & 3 (Eqs. (48)–(49), Eq. (52)): `theta1` through `lemma3_z1Tilde_le`.
- Linearized trajectory subproblem `\mathcal{P}_{1.2}^{\mathbf{q}}` (Eq. (53)):
  `scaThroughputQ` through `isDemand_and_energy_feasible_of_isP12QFeasible`.
- Algorithm 1 & Proposition 1 (Eqs. (54)–(56)): `IsAlg1Step` through
  `exists_isAlg1IterateSeq_nondegenerate`.

## Implementation notes

- Eqs. (46b), (47d), and Lemma 2 write `P_s^n` for constant `P_s`,
  and Eqs. (46d), (47f), and (53e) write `\sum_{i=1}^n` with
  summand index `n`; this module uses constant `Ps` and sums over `i ∈ Finset.Iic n`.

## Formalization notes

- Replacing both sides of the slack cache constraint Eq. (47d) with first-order Taylor
  lower bounds `\Theta_1` and `\Theta_2` in `\mathcal{P}_{1.2}^{\mathbf{q}}` (Eq. (53c))
  guarantees demand, cumulative energy, and trajectory feasibility
  (`isDemand_and_energy_feasible_of_isP12QFeasible`), but does not preserve `IsCacheFeasible` at
  `qNext` (`erratum3_p12q_violates_cache_feasibility` in `ErrataSCA.lean`). Moreover, Proposition 1
  asserts convergence to a locally optimal solution, whereas its proof yields objective monotonicity
  and convergence (`alg1_seq_throughput_monotone`, `alg1_seq_throughput_converges`) under
  `IsCacheFeasible`, and even with `∀ j, IsCacheFeasible`, fixed points of `IsAlg1IterateSeq` need
  not be locally optimal and non-unique maximizers permit non-convergent iterates (witnessed in
  `ErrataSCA.lean`).
-/

public section

namespace Papers.arxiv_2011_07955

open Filter
open scoped Topology

section TrajectorySubproblem

/-- Feasibility predicate for the LEH trajectory optimization subproblem
`\mathcal{P}_1^{\mathbf{q}}` (Eq. (46)) with fixed `(η, τ)`. -/
def IsP1QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ) (ws wd qI qF : HorizPos)
    (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
    IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
    IsTrajectoryFeasible q qI qF Vmax δt

/-- Characterization of `IsP1QFeasible`. -/
@[simp, grind =]
theorem isP1QFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ)
    (ws wd qI qF : HorizPos) (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) :
    IsP1QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ q ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
        IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
        IsTrajectoryFeasible q qI qF Vmax δt := Iff.rfl

/-- Bridge relating full `IsP1Feasible` to the trajectory subproblem `IsP1QFeasible`. -/
theorem isP1Feasible_iff_isP1QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP1QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ q ∧
        IsDTSBoxFeasible τ ∧ IsBackscatterBoxFeasible ηmax η := by
  rw [isP1Feasible_iff, isP1QFeasible_iff]
  tauto

end TrajectorySubproblem

section SlackReformulation

/-- Slack-variable destination throughput objective of `\mathcal{P}_{1.1}^{\mathbf{q}}`. -/
noncomputable def slackThroughput {N : ℕ} (B δt Θ Ps : ℝ) (τ η z₁ z₂ : Fin N → ℝ) : ℝ :=
  B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + Θ * η n * Ps / (z₁ n * z₂ n))

/-- Unfolding lemma for `slackThroughput`. -/
theorem slackThroughput_def {N : ℕ} (B δt Θ Ps : ℝ) (τ η z₁ z₂ : Fin N → ℝ) :
    slackThroughput B δt Θ Ps τ η z₁ z₂ =
      B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + Θ * η n * Ps / (z₁ n * z₂ n)) := by rfl

/-- Slack-variable uplink data transferred from the source to the UAV. -/
noncomputable def slackUplinkData {N : ℕ} (B δt ω0 Ps : ℝ) (τ z₁ : Fin N → ℝ) : ℝ :=
  B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + ω0 * Ps / z₁ n)

/-- Unfolding lemma for `slackUplinkData`. -/
theorem slackUplinkData_def {N : ℕ} (B δt ω0 Ps : ℝ) (τ z₁ : Fin N → ℝ) :
    slackUplinkData B δt ω0 Ps τ z₁ =
      B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + ω0 * Ps / z₁ n) := by rfl

/-- Canonical source-to-UAV slack variable `(H² + ‖q_{n+1} - w_s‖²)^(α/2)`. -/
noncomputable def canonicalSlackZ1 {N : ℕ} (α H : ℝ) (ws : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) : ℝ :=
  (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2)

/-- Unfolding lemma for `canonicalSlackZ1`. -/
theorem canonicalSlackZ1_def {N : ℕ} (α H : ℝ) (ws : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) :
    canonicalSlackZ1 α H ws q n = (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2) := by rfl

/-- Strict positivity of `canonicalSlackZ1` whenever altitude `0 < H`. -/
theorem canonicalSlackZ1_pos {N : ℕ} (α : ℝ) {H : ℝ} (hH : 0 < H) (ws : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) : 0 < canonicalSlackZ1 α H ws q n := by
  rw [canonicalSlackZ1_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Canonical UAV-to-destination slack variable `(H² + ‖q_{n+1} - w_d‖²)^(α/2)`. -/
noncomputable def canonicalSlackZ2 {N : ℕ} (α H : ℝ) (wd : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) : ℝ :=
  (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2)

/-- Unfolding lemma for `canonicalSlackZ2`. -/
theorem canonicalSlackZ2_def {N : ℕ} (α H : ℝ) (wd : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) :
    canonicalSlackZ2 α H wd q n = (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2) := by rfl

/-- Strict positivity of `canonicalSlackZ2` whenever altitude `0 < H`. -/
theorem canonicalSlackZ2_pos {N : ℕ} (α : ℝ) {H : ℝ} (hH : 0 < H) (wd : HorizPos)
    (q : Fin (N + 1) → HorizPos) (n : Fin N) : 0 < canonicalSlackZ2 α H wd q n := by
  rw [canonicalSlackZ2_def]
  exact Real.rpow_pos_of_pos (by positivity) _

/-- Feasibility predicate for the slack-variable trajectory reformulation
`\mathcal{P}_{1.1}^{\mathbf{q}}` (Eq. (47)). -/
def IsP11QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ) (ws wd qI qF : HorizPos)
    (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) (z₁ z₂ : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
    slackThroughput B δt Θ Ps τ η z₁ z₂ ≤ slackUplinkData B δt ω0 Ps τ z₁ + σ * S ∧
    S ≤ slackThroughput B δt Θ Ps τ η z₁ z₂ ∧
    (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
      ∑ i ∈ Finset.Iic n, μ * (1 - τ i) * δt * ω0 * Ps / z₁ i) ∧
    IsTrajectoryFeasible q qI qF Vmax δt

/-- Characterization of `IsP11QFeasible`. -/
@[simp, grind =]
theorem isP11QFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ)
    (ws wd qI qF : HorizPos) (η τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos)
    (z₁ z₂ : Fin N → ℝ) :
    IsP11QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ q z₁ z₂ ↔
      (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
        slackThroughput B δt Θ Ps τ η z₁ z₂ ≤ slackUplinkData B δt ω0 Ps τ z₁ + σ * S ∧
        S ≤ slackThroughput B δt Θ Ps τ η z₁ z₂ ∧
        (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
          ∑ i ∈ Finset.Iic n, μ * (1 - τ i) * δt * ω0 * Ps / z₁ i) ∧
        IsTrajectoryFeasible q qI qF Vmax δt := Iff.rfl

/-- Evaluating `slackThroughput` at canonical slack variables recovers `totalThroughput`. -/
theorem slackThroughput_canonical_eq {N : ℕ} (B δt Θ Ps α H : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) :
    slackThroughput B δt Θ Ps τ η (canonicalSlackZ1 α H ws q) (canonicalSlackZ2 α H wd q) =
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) := by
  rw [slackThroughput_def, totalThroughput_def]
  simp_rw [canonicalSlackZ1_def, canonicalSlackZ2_def]

/-- Evaluating `slackUplinkData` at the canonical source slack variable recovers
`totalUplinkData`. -/
theorem slackUplinkData_canonical_eq {N : ℕ} (B δt ω0 Ps α H : ℝ) (ws : HorizPos)
    (τ : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) :
    slackUplinkData B δt ω0 Ps τ (canonicalSlackZ1 α H ws q) =
      totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos q) := by
  rw [slackUplinkData_def, totalUplinkData_def]
  simp_rw [canonicalSlackZ1_def]

private lemma rpow_half_mul_two_div {d α : ℝ} (hd : 0 ≤ d) (hα : α ≠ 0) :
    ((d ^ (α / 2)) ^ (2 / α)) = d := by
  rw [← Real.rpow_mul hd]
  have hexp : α / 2 * (2 / α) = 1 := by field_simp [hα]
  rw [hexp, Real.rpow_one]

private lemma rpow_le_of_le_rpow_two_div {d z α : ℝ} (hα : 0 < α) (hd : 0 ≤ d) (hz : 0 < z)
    (hle : d ≤ z ^ (2 / α)) : d ^ (α / 2) ≤ z := by
  have h1 : d ^ (α / 2) ≤ (z ^ (2 / α)) ^ (α / 2) :=
    Real.rpow_le_rpow hd hle (div_nonneg hα.le zero_le_two)
  rw [← Real.rpow_mul hz.le] at h1
  have hexp : 2 / α * (α / 2) = 1 := by field_simp [hα.ne']
  simpa [hexp, Real.rpow_one] using h1

/-- Lifting any `IsP1QFeasible` trajectory via `canonicalSlackZ1` and `canonicalSlackZ2` yields an
`IsP11QFeasible` point when `0 < α` and `0 < H`. -/
theorem isP11QFeasible_of_isP1QFeasible {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ}
    {ws wd qI qF : HorizPos} {η τ : Fin N → ℝ} {q : Fin (N + 1) → HorizPos}
    (hα : 0 < α) (hH : 0 < H)
    (h : IsP1QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ q) :
    IsP11QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ q
      (canonicalSlackZ1 α H ws q) (canonicalSlackZ2 α H wd q) := by
  rcases (isP1QFeasible_iff ..).mp h with ⟨hCache, hDem, hEng, hTraj⟩
  refine (isP11QFeasible_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, hTraj⟩
  · exact fun n ↦ ⟨canonicalSlackZ1_pos α hH ws q n, canonicalSlackZ2_pos α hH wd q n⟩
  · intro n
    rw [canonicalSlackZ1_def, rpow_half_mul_two_div (by positivity) hα.ne']
  · intro n
    rw [canonicalSlackZ2_def, rpow_half_mul_two_div (by positivity) hα.ne']
  · rw [slackThroughput_canonical_eq, slackUplinkData_canonical_eq]
    exact (isCacheFeasible_iff ..).mp hCache
  · rw [slackThroughput_canonical_eq]
    exact (isDemandFeasible_iff ..).mp hDem
  · rw [isCumulativeLEHEnergyFeasible_iff] at hEng
    intro n
    have hn := hEng n
    simp_rw [lehHarvestedEnergy_def, canonicalSlackZ1_def] at hn ⊢
    exact hn

/-- Slack throughput is always bounded above by exact `totalThroughput` under the slack distance
inequalities of `\mathcal{P}_{1.1}^{\mathbf{q}}`. -/
theorem slackThroughput_le_totalThroughput {N : ℕ} {B δt Θ Ps α H : ℝ} {ws wd : HorizPos}
    {τ η z₁ z₂ : Fin N → ℝ} {q : Fin (N + 1) → HorizPos}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hτ : ∀ n : Fin N, 0 ≤ τ n) (hη : ∀ n : Fin N, 0 ≤ η n)
    (hz1pos : ∀ n : Fin N, 0 < z₁ n) (hz2pos : ∀ n : Fin N, 0 < z₂ n)
    (hz1 : ∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α))
    (hz2 : ∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) :
    slackThroughput B δt Θ Ps τ η z₁ z₂ ≤
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) := by
  rw [slackThroughput_def, totalThroughput_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) hB
  have hc1 := canonicalSlackZ1_pos α hH ws q n
  have hc2 := canonicalSlackZ2_pos α hH wd q n
  have hle1 : (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2) ≤ z₁ n :=
    rpow_le_of_le_rpow_two_div hα (by positivity) (hz1pos n) (hz1 n)
  have hle2 : (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2) ≤ z₂ n :=
    rpow_le_of_le_rpow_two_div hα (by positivity) (hz2pos n) (hz2 n)
  rw [canonicalSlackZ1_def] at hc1
  rw [canonicalSlackZ2_def] at hc2
  have hprod_pos :
      0 < (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2) *
        (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2) := mul_pos hc1 hc2
  have hprod_le :
      (H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2) *
          (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2) ≤
        z₁ n * z₂ n :=
    mul_le_mul hle1 hle2 hc2.le (hz1pos n).le
  have hnum_nn : 0 ≤ Θ * η n * Ps := mul_nonneg (mul_nonneg hΘ (hη n)) hPs
  have hdiv_le :
      Θ * η n * Ps / (z₁ n * z₂ n) ≤
        Θ * η n * Ps /
          ((H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2) *
            (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2)) :=
    div_le_div_of_nonneg_left hnum_nn hprod_pos hprod_le
  have harg_pos : 0 < 1 + Θ * η n * Ps / (z₁ n * z₂ n) :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hnum_nn (mul_pos (hz1pos n) (hz2pos n)).le)
  have hlog_le :
      Real.logb 2 (1 + Θ * η n * Ps / (z₁ n * z₂ n)) ≤
        Real.logb 2
          (1 + Θ * η n * Ps /
            ((H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ (α / 2) *
              (H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ (α / 2))) :=
    Real.logb_le_logb_of_le one_lt_two harg_pos (add_le_add le_rfl hdiv_le)
  exact mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (hτ n) hδt)

end SlackReformulation

section Lemmas2And3

/-- First-order Taylor lower-bound surrogate `\Theta_1` for `log₂(1 + ω₀ P_s / z₁)` at `z1j`
(Lemma 2, Eq. (48)). -/
noncomputable def theta1 (ω0 Ps z1j z1 : ℝ) : ℝ :=
  Real.logb 2 (1 + ω0 * Ps / z1j) -
    ω0 * Ps * (z1 - z1j) / (z1j * (z1j + ω0 * Ps) * Real.log 2)

/-- Unfolding lemma for `theta1`. -/
theorem theta1_def (ω0 Ps z1j z1 : ℝ) :
    theta1 ω0 Ps z1j z1 =
      Real.logb 2 (1 + ω0 * Ps / z1j) -
        ω0 * Ps * (z1 - z1j) / (z1j * (z1j + ω0 * Ps) * Real.log 2) := by rfl

/-- Tightness of `theta1` at its expansion point `z1 = z1j`. -/
@[simp]
theorem theta1_self (ω0 Ps z1j : ℝ) :
    theta1 ω0 Ps z1j z1j = Real.logb 2 (1 + ω0 * Ps / z1j) := by
  rw [theta1_def, sub_self, mul_zero, zero_div, sub_zero]

/-- First-order Taylor lower-bound surrogate `\Theta_2` for `log₂(1 + Θ η P_s / (z₁ z₂))` at
`(z1j, z2j)` (Lemma 2, Eq. (49)). -/
noncomputable def theta2 (Θ η Ps z1j z2j z1 z2 : ℝ) : ℝ :=
  Real.logb 2 (1 + Θ * η * Ps / (z1j * z2j)) -
    Θ * η * Ps * (z1 - z1j) / (z1j * (z1j * z2j + Θ * η * Ps) * Real.log 2) -
    Θ * η * Ps * (z2 - z2j) / (z2j * (z1j * z2j + Θ * η * Ps) * Real.log 2)

/-- Unfolding lemma for `theta2`. -/
theorem theta2_def (Θ η Ps z1j z2j z1 z2 : ℝ) :
    theta2 Θ η Ps z1j z2j z1 z2 =
      Real.logb 2 (1 + Θ * η * Ps / (z1j * z2j)) -
        Θ * η * Ps * (z1 - z1j) / (z1j * (z1j * z2j + Θ * η * Ps) * Real.log 2) -
        Θ * η * Ps * (z2 - z2j) / (z2j * (z1j * z2j + Θ * η * Ps) * Real.log 2) := by rfl

/-- Tightness of `theta2` at its expansion point `(z1, z2) = (z1j, z2j)`. -/
@[simp]
theorem theta2_self (Θ η Ps z1j z2j : ℝ) :
    theta2 Θ η Ps z1j z2j z1j z2j = Real.logb 2 (1 + Θ * η * Ps / (z1j * z2j)) := by
  rw [theta2_def, sub_self, sub_self]
  simp

/-- First-order Taylor lower-bound surrogate `\tilde{z}_1` for `1 / z₁` at `z1j`
(Lemma 3, Eq. (52)). -/
noncomputable def z1Tilde (z1j z1 : ℝ) : ℝ := 1 / z1j - (z1 - z1j) / z1j ^ 2

/-- Unfolding lemma for `z1Tilde`. -/
theorem z1Tilde_def (z1j z1 : ℝ) :
    z1Tilde z1j z1 = 1 / z1j - (z1 - z1j) / z1j ^ 2 := by rfl

/-- Tightness of `z1Tilde` at its expansion point `z1 = z1j`. -/
@[simp]
theorem z1Tilde_self (z1j : ℝ) : z1Tilde z1j z1j = 1 / z1j := by
  rw [z1Tilde_def, sub_self, zero_div, sub_zero]

/-- Lemma 2 (first inequality, Eq. (48)): `theta1` globally lower-bounds
`log₂(1 + ω₀ P_s / z₁)` on `(0, ∞)`. -/
theorem lemma2_theta1_le {ω0 Ps z1j z1 : ℝ} (hω0 : 0 ≤ ω0) (hPs : 0 ≤ Ps) (hz1j : 0 < z1j)
    (hz1 : 0 < z1) : theta1 ω0 Ps z1j z1 ≤ Real.logb 2 (1 + ω0 * Ps / z1) := by
  let A : ℝ := ω0 * Ps
  have hA : 0 ≤ A := mul_nonneg hω0 hPs
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hz1A : 0 < z1 + A := by linarith
  have hz1jA : 0 < z1j + A := by linarith
  have ha : 0 < 1 + A / z1 := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hA hz1.le)
  have hb : 0 < 1 + A / z1j := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hA hz1j.le)
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog_le
  have h1_sub : 1 - (1 + A / z1j) / (1 + A / z1) ≤ Real.log (1 + A / z1) - Real.log (1 + A / z1j) :=
    by linarith
  have hdiff_id :
      (1 - (1 + A / z1j) / (1 + A / z1)) - A * (z1j - z1) / (z1j * (z1j + A)) =
        A * (z1j - z1) ^ 2 / (z1j * (z1 + A) * (z1j + A)) := by
    field_simp [hz1.ne', hz1j.ne', hz1A.ne', hz1jA.ne']
    ring
  have hdiff_nn : 0 ≤ A * (z1j - z1) ^ 2 / (z1j * (z1 + A) * (z1j + A)) :=
    div_nonneg (mul_nonneg hA (sq_nonneg _)) (mul_pos (mul_pos hz1j hz1A) hz1jA).le
  have hlin_le :
      A * (z1j - z1) / (z1j * (z1j + A)) ≤ Real.log (1 + A / z1) - Real.log (1 + A / z1j) := by
    linarith [hdiff_id, hdiff_nn]
  have hdiv : (A * (z1j - z1) / (z1j * (z1j + A))) / Real.log 2 ≤
      (Real.log (1 + A / z1) - Real.log (1 + A / z1j)) / Real.log 2 :=
    div_le_div_of_nonneg_right hlin_le hlog2.le
  have h_eq1 :
      (A * (z1j - z1) / (z1j * (z1j + A))) / Real.log 2 =
        -(ω0 * Ps * (z1 - z1j) / (z1j * (z1j + ω0 * Ps) * Real.log 2)) := by
    dsimp [A]
    rw [div_div]
    ring
  have h_eq2 :
      (Real.log (1 + A / z1) - Real.log (1 + A / z1j)) / Real.log 2 =
        Real.log (1 + ω0 * Ps / z1) / Real.log 2 -
          Real.log (1 + ω0 * Ps / z1j) / Real.log 2 := by
    dsimp [A]
    exact sub_div _ _ _
  rw [theta1_def, ← Real.log_div_log, ← Real.log_div_log]
  linarith [hdiv, h_eq1, h_eq2]

private lemma line_pos_on_Icc {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < a + t * (b - a) := by
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have h_eq : a + t * (b - a) = (1 - t) * a + t * b := by ring
  rw [h_eq]
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h1 ha.le) (mul_pos ht0 hb)

/-- Lemma 2 (second inequality, Eq. (49)): `theta2` globally lower-bounds
`log₂(1 + Θ η P_s / (z₁ z₂))` on `(0, ∞) × (0, ∞)`. -/
theorem lemma2_theta2_le {Θ η Ps z1j z2j z1 z2 : ℝ} (hΘ : 0 ≤ Θ) (hη : 0 ≤ η) (hPs : 0 ≤ Ps)
    (hz1j : 0 < z1j) (hz2j : 0 < z2j) (hz1 : 0 < z1) (hz2 : 0 < z2) :
    theta2 Θ η Ps z1j z2j z1 z2 ≤ Real.logb 2 (1 + Θ * η * Ps / (z1 * z2)) := by
  let A : ℝ := Θ * η * Ps
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hΘ hη) hPs
  let Δ1 : ℝ := z1 - z1j
  let Δ2 : ℝ := z2 - z2j
  let u : ℝ → ℝ := fun t ↦ z1j + t * Δ1
  let v : ℝ → ℝ := fun t ↦ z2j + t * Δ2
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + A / (u t * v t))
  let ψ : ℝ → ℝ := fun t ↦ -A * (Δ1 / u t + Δ2 / v t) / (u t * v t + A)
  let ψ' : ℝ → ℝ := fun t ↦
    (A * ((Δ1 / u t) ^ 2 + (Δ2 / v t) ^ 2) * (u t * v t + A) +
      A * (u t * v t) * (Δ1 / u t + Δ2 / v t) ^ 2) / (u t * v t + A) ^ 2
  have hu_deriv : ∀ t : ℝ, HasDerivAt u Δ1 t := fun t ↦ by
    have hd := (hasDerivAt_const t z1j).add ((hasDerivAt_id t).mul_const Δ1)
    convert hd using 1
    · rfl
    · ring
  have hv_deriv : ∀ t : ℝ, HasDerivAt v Δ2 t := fun t ↦ by
    have hd := (hasDerivAt_const t z2j).add ((hasDerivAt_id t).mul_const Δ2)
    convert hd using 1
    · rfl
    · ring
  have hu_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < u t := fun t ht ↦ line_pos_on_Icc hz1j hz1 ht
  have hv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < v t := fun t ht ↦ line_pos_on_Icc hz2j hz2 ht
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (ψ t) t := by
    intro t ht
    have hut : 0 < u t := hu_pos t ht
    have hvt : 0 < v t := hv_pos t ht
    have hp_pos : 0 < u t * v t := mul_pos hut hvt
    have hpA_pos : 0 < u t * v t + A := by linarith
    have harg_pos : 0 < 1 + A / (u t * v t) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hA hp_pos.le)
    have hp_deriv : HasDerivAt (fun y ↦ u y * v y) (Δ1 * v t + u t * Δ2) t :=
      (hu_deriv t).mul (hv_deriv t)
    have hinv_deriv :
        HasDerivAt (fun y ↦ A / (u y * v y))
          ((-A * (Δ1 * v t + u t * Δ2)) / (u t * v t) ^ 2) t := by
      have hd := (hasDerivAt_const t A).div hp_deriv hp_pos.ne'
      convert hd using 1
      ring
    have h1_deriv :
        HasDerivAt (fun y ↦ 1 + A / (u y * v y))
          ((-A * (Δ1 * v t + u t * Δ2)) / (u t * v t) ^ 2) t := by
      have hd := (hasDerivAt_const t (1 : ℝ)).add hinv_deriv
      convert hd using 1
      ring
    have hlog := h1_deriv.log harg_pos.ne'
    have hval :
        ((-A * (Δ1 * v t + u t * Δ2)) / (u t * v t) ^ 2) / (1 + A / (u t * v t)) = ψ t := by
      dsimp [ψ]
      field_simp [hut.ne', hvt.ne', hpA_pos.ne']
    exact hval ▸ hlog
  have hψ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hut : 0 < u t := hu_pos t ht
    have hvt : 0 < v t := hv_pos t ht
    have hp_pos : 0 < u t * v t := mul_pos hut hvt
    have hpA_pos : 0 < u t * v t + A := by linarith
    have huinv : HasDerivAt (fun y ↦ Δ1 / u y) (-(Δ1 ^ 2 / u t ^ 2)) t := by
      have hd := (hasDerivAt_const t Δ1).div (hu_deriv t) hut.ne'
      convert hd using 1
      ring
    have hvinv : HasDerivAt (fun y ↦ Δ2 / v y) (-(Δ2 ^ 2 / v t ^ 2)) t := by
      have hd := (hasDerivAt_const t Δ2).div (hv_deriv t) hvt.ne'
      convert hd using 1
      ring
    have hnum_deriv :
        HasDerivAt (fun y ↦ -A * (Δ1 / u y + Δ2 / v y))
          (A * ((Δ1 / u t) ^ 2 + (Δ2 / v t) ^ 2)) t := by
      have hd := (huinv.add hvinv).const_mul (-A)
      convert hd using 1
      ring
    have hden_deriv : HasDerivAt (fun y ↦ u y * v y + A) (Δ1 * v t + u t * Δ2) t := by
      have hd := ((hu_deriv t).mul (hv_deriv t)).add (hasDerivAt_const t A)
      convert hd using 1
      ring
    have hq := hnum_deriv.div hden_deriv hpA_pos.ne'
    have hval :
        (A * ((Δ1 / u t) ^ 2 + (Δ2 / v t) ^ 2) * (u t * v t + A) -
            -A * (Δ1 / u t + Δ2 / v t) * (Δ1 * v t + u t * Δ2)) /
          (u t * v t + A) ^ 2 = ψ' t := by
      dsimp [ψ']
      field_simp [hut.ne', hvt.ne', hpA_pos.ne']
      ring
    exact hval ▸ hq
  have hψ_mono : MonotoneOn ψ (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψ_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have hmem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hut : 0 < u t := hu_pos t hmem
    have hvt : 0 < v t := hv_pos t hmem
    have hp_pos : 0 < u t * v t := mul_pos hut hvt
    have hpA_pos : 0 < u t * v t + A := by linarith
    dsimp [ψ']
    exact div_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg hA (add_nonneg (sq_nonneg _) (sq_nonneg _))) hpA_pos.le)
        (mul_nonneg (mul_nonneg hA hp_pos.le) (sq_nonneg _)))
      (sq_nonneg _)
  let g : ℝ → ℝ := fun t ↦ φ t - ψ 0 * t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (ψ t - ψ 0) t := fun t ht ↦ by
    have hd := (hφ_deriv t ht).sub ((hasDerivAt_id t).const_mul (ψ 0))
    convert hd using 1
    · rfl
    · ring
  have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ ?_)
    have hmem : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    exact sub_nonneg.mpr (hψ_mono ⟨le_rfl, zero_le_one⟩ hmem hmem.1)
  have hg01 : g 0 ≤ g 1 := hg_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ01 : φ 0 + ψ 0 ≤ φ 1 := by
    dsimp [g] at hg01
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiv : (φ 0 + ψ 0) / Real.log 2 ≤ φ 1 / Real.log 2 :=
    div_le_div_of_nonneg_right hφ01 hlog2.le
  have hu0 : u 0 = z1j := by simp [u]
  have hv0 : v 0 = z2j := by simp [v]
  have hu1 : u 1 = z1 := by simp [u, Δ1]
  have hv1 : v 1 = z2 := by simp [v, Δ2]
  have hφ0_eq : φ 0 / Real.log 2 = Real.logb 2 (1 + Θ * η * Ps / (z1j * z2j)) := by
    simp [φ, hu0, hv0, A, Real.log_div_log]
  have hφ1_eq : φ 1 / Real.log 2 = Real.logb 2 (1 + Θ * η * Ps / (z1 * z2)) := by
    simp [φ, hu1, hv1, A, Real.log_div_log]
  have hψ0_eq :
      ψ 0 / Real.log 2 =
        -(Θ * η * Ps * (z1 - z1j) / (z1j * (z1j * z2j + Θ * η * Ps) * Real.log 2)) -
          Θ * η * Ps * (z2 - z2j) / (z2j * (z1j * z2j + Θ * η * Ps) * Real.log 2) := by
    have hpA0 : z1j * z2j + Θ * η * Ps ≠ 0 := by positivity
    simp only [ψ, hu0, hv0, A, Δ1, Δ2]
    field_simp [hz1j.ne', hz2j.ne', hpA0, hlog2.ne']
    ring
  rw [theta2_def, ← hφ1_eq, ← hφ0_eq]
  linarith [hdiv, hψ0_eq, show (φ 0 + ψ 0) / Real.log 2 = φ 0 / Real.log 2 + ψ 0 / Real.log 2
    from add_div _ _ _]

/-- Lemma 3 (Eq. (52)): `z1Tilde` globally lower-bounds `1 / z₁` on
`(0, ∞)`. -/
theorem lemma3_z1Tilde_le {z1j z1 : ℝ} (hz1j : 0 < z1j) (hz1 : 0 < z1) :
    z1Tilde z1j z1 ≤ 1 / z1 := by
  rw [z1Tilde_def, ← sub_nonneg]
  have h_eq : 1 / z1 - (1 / z1j - (z1 - z1j) / z1j ^ 2) = (z1 - z1j) ^ 2 / (z1 * z1j ^ 2) := by
    field_simp [hz1.ne', hz1j.ne']
    ring
  rw [h_eq]
  exact div_nonneg (sq_nonneg _) (mul_pos hz1 (sq_pos_of_pos hz1j)).le

end Lemmas2And3

section LinearizedSCATrajectory

/-- Linearized SCA destination throughput objective of `\mathcal{P}_{1.2}^{\mathbf{q}}`. -/
noncomputable def scaThroughputQ {N : ℕ} (B δt Θ Ps : ℝ)
    (τ η z1j z2j z₁ z₂ : Fin N → ℝ) : ℝ :=
  B * ∑ n : Fin N, τ n * δt * theta2 Θ (η n) Ps (z1j n) (z2j n) (z₁ n) (z₂ n)

/-- Unfolding lemma for `scaThroughputQ`. -/
theorem scaThroughputQ_def {N : ℕ} (B δt Θ Ps : ℝ) (τ η z1j z2j z₁ z₂ : Fin N → ℝ) :
    scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ =
      B * ∑ n : Fin N, τ n * δt * theta2 Θ (η n) Ps (z1j n) (z2j n) (z₁ n) (z₂ n) := by rfl

/-- Tightness of `scaThroughputQ` at its expansion point `(z₁, z₂) = (z1j, z2j)`. -/
@[simp]
theorem scaThroughputQ_self {N : ℕ} (B δt Θ Ps : ℝ) (τ η z1j z2j : Fin N → ℝ) :
    scaThroughputQ B δt Θ Ps τ η z1j z2j z1j z2j = slackThroughput B δt Θ Ps τ η z1j z2j := by
  rw [scaThroughputQ_def, slackThroughput_def]
  simp_rw [theta2_self]

/-- Linearized SCA uplink data surrogate appearing in Eq. (53c). -/
noncomputable def scaUplinkDataQ {N : ℕ} (B δt ω0 Ps : ℝ) (τ z1j z₁ : Fin N → ℝ) : ℝ :=
  B * ∑ n : Fin N, τ n * δt * theta1 ω0 Ps (z1j n) (z₁ n)

/-- Unfolding lemma for `scaUplinkDataQ`. -/
theorem scaUplinkDataQ_def {N : ℕ} (B δt ω0 Ps : ℝ) (τ z1j z₁ : Fin N → ℝ) :
    scaUplinkDataQ B δt ω0 Ps τ z1j z₁ =
      B * ∑ n : Fin N, τ n * δt * theta1 ω0 Ps (z1j n) (z₁ n) := by rfl

/-- Tightness of `scaUplinkDataQ` at its expansion point `z₁ = z1j`. -/
@[simp]
theorem scaUplinkDataQ_self {N : ℕ} (B δt ω0 Ps : ℝ) (τ z1j : Fin N → ℝ) :
    scaUplinkDataQ B δt ω0 Ps τ z1j z1j = slackUplinkData B δt ω0 Ps τ z1j := by
  rw [scaUplinkDataQ_def, slackUplinkData_def]
  simp_rw [theta1_self]

/-- Feasibility predicate for the linearized convex SCA trajectory subproblem
`\mathcal{P}_{1.2}^{\mathbf{q}}` (Eq. (53)). -/
def IsP12QFeasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ) (ws wd qI qF : HorizPos)
    (η τ z1j z2j : Fin N → ℝ) (q : Fin (N + 1) → HorizPos) (z₁ z₂ : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
    (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
    scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ≤ scaUplinkDataQ B δt ω0 Ps τ z1j z₁ + σ * S ∧
    S ≤ scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ∧
    (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
      ∑ i ∈ Finset.Iic n, μ * (1 - τ i) * δt * ω0 * Ps * z1Tilde (z1j i) (z₁ i)) ∧
    IsTrajectoryFeasible q qI qF Vmax δt

/-- Characterization of `IsP12QFeasible`. -/
@[simp, grind =]
theorem isP12QFeasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ)
    (ws wd qI qF : HorizPos) (η τ z1j z2j : Fin N → ℝ) (q : Fin (N + 1) → HorizPos)
    (z₁ z₂ : Fin N → ℝ) :
    IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ z1j z2j q z₁ z₂ ↔
      (∀ n : Fin N, 0 < z₁ n ∧ 0 < z₂ n) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α)) ∧
        (∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) ∧
        scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ≤
          scaUplinkDataQ B δt ω0 Ps τ z1j z₁ + σ * S ∧
        S ≤ scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ∧
        (∀ n : Fin N, ∑ i ∈ Finset.Iic n, backcomEnergyConsumption (τ i) δt Pc ≤
          ∑ i ∈ Finset.Iic n, μ * (1 - τ i) * δt * ω0 * Ps * z1Tilde (z1j i) (z₁ i)) ∧
        IsTrajectoryFeasible q qI qF Vmax δt := Iff.rfl

/-- Any `IsP1QFeasible` trajectory lifted via `canonicalSlackZ1` and `canonicalSlackZ2` is
feasible for `\mathcal{P}_{1.2}^{\mathbf{q}}` expanded at itself. -/
theorem isP12QFeasible_self {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ}
    {ws wd qI qF : HorizPos} {η τ : Fin N → ℝ} {q : Fin (N + 1) → HorizPos}
    (hα : 0 < α) (hH : 0 < H)
    (h : IsP1QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ q) :
    let z1 := canonicalSlackZ1 α H ws q
    let z2 := canonicalSlackZ2 α H wd q
    IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ z1 z2 q z1 z2 := by
  rcases (isP1QFeasible_iff ..).mp h with ⟨hCache, hDem, hEng, hTraj⟩
  refine (isP12QFeasible_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, hTraj⟩
  · exact fun n ↦ ⟨canonicalSlackZ1_pos α hH ws q n, canonicalSlackZ2_pos α hH wd q n⟩
  · intro n
    rw [canonicalSlackZ1_def, rpow_half_mul_two_div (by positivity) hα.ne']
  · intro n
    rw [canonicalSlackZ2_def, rpow_half_mul_two_div (by positivity) hα.ne']
  · rw [scaThroughputQ_self, scaUplinkDataQ_self, slackThroughput_canonical_eq,
      slackUplinkData_canonical_eq]
    exact (isCacheFeasible_iff ..).mp hCache
  · rw [scaThroughputQ_self, slackThroughput_canonical_eq]
    exact (isDemandFeasible_iff ..).mp hDem
  · rw [isCumulativeLEHEnergyFeasible_iff] at hEng
    intro n
    have hn := hEng n
    simp_rw [lehHarvestedEnergy_def] at hn
    simp_rw [canonicalSlackZ1_def, z1Tilde_self, mul_one_div]
    exact hn

/-- `scaThroughputQ` globally lower-bounds `slackThroughput` by Lemma 2. -/
theorem scaThroughputQ_le_slackThroughput {N : ℕ} {B δt Θ Ps : ℝ}
    {τ η z1j z2j z₁ z₂ : Fin N → ℝ} (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hτ : ∀ n : Fin N, 0 ≤ τ n) (hη : ∀ n : Fin N, 0 ≤ η n)
    (hz1j : ∀ n : Fin N, 0 < z1j n) (hz2j : ∀ n : Fin N, 0 < z2j n)
    (hz1 : ∀ n : Fin N, 0 < z₁ n) (hz2 : ∀ n : Fin N, 0 < z₂ n) :
    scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ≤ slackThroughput B δt Θ Ps τ η z₁ z₂ := by
  rw [scaThroughputQ_def, slackThroughput_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) hB
  exact mul_le_mul_of_nonneg_left
    (lemma2_theta2_le hΘ (hη n) hPs (hz1j n) (hz2j n) (hz1 n) (hz2 n)) (mul_nonneg (hτ n) hδt)

/-- `scaThroughputQ` globally lower-bounds exact `totalThroughput` under the slack distance
inequalities of `\mathcal{P}_{1.2}^{\mathbf{q}}`. -/
theorem scaThroughputQ_le_totalThroughput {N : ℕ} {B δt Θ Ps α H : ℝ} {ws wd : HorizPos}
    {τ η z1j z2j z₁ z₂ : Fin N → ℝ} {q : Fin (N + 1) → HorizPos}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hτ : ∀ n : Fin N, 0 ≤ τ n) (hη : ∀ n : Fin N, 0 ≤ η n)
    (hz1j : ∀ n : Fin N, 0 < z1j n) (hz2j : ∀ n : Fin N, 0 < z2j n)
    (hz1 : ∀ n : Fin N, 0 < z₁ n) (hz2 : ∀ n : Fin N, 0 < z₂ n)
    (hq1 : ∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ (z₁ n) ^ (2 / α))
    (hq2 : ∀ n : Fin N, H ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 ≤ (z₂ n) ^ (2 / α)) :
    scaThroughputQ B δt Θ Ps τ η z1j z2j z₁ z₂ ≤
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) :=
  (scaThroughputQ_le_slackThroughput hB hδt hΘ hPs hτ hη hz1j hz2j hz1 hz2).trans
    (slackThroughput_le_totalThroughput hα hH hB hδt hΘ hPs hτ hη hz1 hz2 hq1 hq2)

/-- Every `IsP12QFeasible` tuple satisfies destination data demand, cumulative LEH energy, and
UAV trajectory feasibility. (Exact `IsCacheFeasible` does not follow because both sides of
Eq. (53c) are lower bounds.) -/
theorem isDemand_and_energy_feasible_of_isP12QFeasible {N : ℕ}
    {B δt ω0 Θ Ps Pc μ α H σ S Vmax : ℝ} {ws wd qI qF : HorizPos}
    {η τ z1j z2j : Fin N → ℝ} {q : Fin (N + 1) → HorizPos} {z₁ z₂ : Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hμ : 0 ≤ μ) (hτ : IsDTSBoxFeasible τ) (hη : ∀ n : Fin N, 0 ≤ η n)
    (hz1j : ∀ n : Fin N, 0 < z1j n) (hz2j : ∀ n : Fin N, 0 < z2j n)
    (h : IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ z1j z2j q z₁ z₂) :
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
      IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
      IsTrajectoryFeasible q qI qF Vmax δt := by
  rcases (isP12QFeasible_iff ..).mp h with ⟨hzpos, hq1, hq2, _, hDem, hEng, hTraj⟩
  have hτ_box := (isDTSBoxFeasible_iff ..).mp hτ
  have hDemand : IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) := by
    rw [isDemandFeasible_iff]
    exact hDem.trans (scaThroughputQ_le_totalThroughput hα hH hB hδt hΘ hPs
      (fun n ↦ (hτ_box n).1) hη hz1j hz2j (fun n ↦ (hzpos n).1) (fun n ↦ (hzpos n).2) hq1 hq2)
  have hEnergy : IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws := by
    rw [isCumulativeLEHEnergyFeasible_iff]
    intro n
    refine (hEng n).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hc1 := canonicalSlackZ1_pos α hH ws q i
    rw [canonicalSlackZ1_def] at hc1
    have hle1 : (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2) ≤ z₁ i :=
      rpow_le_of_le_rpow_two_div hα (by positivity) (hzpos i).1 (hq1 i)
    have hinv_le : z1Tilde (z1j i) (z₁ i) ≤
        1 / (H ^ 2 + ‖activeSlotPos q i - ws‖ ^ 2) ^ (α / 2) :=
      (lemma3_z1Tilde_le (hz1j i) (hzpos i).1).trans (one_div_le_one_div_of_le hc1 hle1)
    have hcoeff_nn : 0 ≤ μ * (1 - τ i) * δt * ω0 * Ps :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hμ (sub_nonneg.mpr (hτ_box i).2)) hδt) hω0)
        hPs
    rw [lehHarvestedEnergy_def, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv_le hcoeff_nn
  exact ⟨hDemand, hEnergy, hTraj⟩

end LinearizedSCATrajectory

section Algorithm1AndProposition1

/-- One outer block-coordinate / SCA iteration `(ηCur, qCur) ↦ (τNext, ηNext, qNext)` of
Algorithm 1 (lines 563–567 and 569–583). -/
def IsAlg1Step {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (ηCur : Fin N → ℝ) (qCur : Fin (N + 1) → HorizPos)
    (τNext ηNext : Fin N → ℝ) (qNext : Fin (N + 1) → HorizPos)
    (z₁Next z₂Next : Fin N → ℝ) : Prop :=
  IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos qCur) ηCur τNext ∧
    (∀ τ : Fin N → ℝ,
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos qCur) ηCur τ →
        totalThroughput B δt Θ Ps α H ws wd τ ηCur (activeSlotPos qCur) ≤
          totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur)) ∧
    IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur ηNext ∧
    (∀ η : Fin N → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur η →
        varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) η ≤
          varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) ηNext) ∧
    IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF ηNext τNext
      (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) qNext z₁Next z₂Next ∧
    (∀ (q : Fin (N + 1) → HorizPos) (z₁ z₂ : Fin N → ℝ),
      IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF ηNext τNext
        (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) q z₁ z₂ →
        scaThroughputQ B δt Θ Ps τNext ηNext
          (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁ z₂ ≤
          scaThroughputQ B δt Θ Ps τNext ηNext
            (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁Next z₂Next)

/-- Characterization of `IsAlg1Step`. -/
@[simp, grind =]
theorem isAlg1Step_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (ηCur : Fin N → ℝ) (qCur : Fin (N + 1) → HorizPos)
    (τNext ηNext : Fin N → ℝ) (qNext : Fin (N + 1) → HorizPos)
    (z₁Next z₂Next : Fin N → ℝ) :
    IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF ηCur qCur
        τNext ηNext qNext z₁Next z₂Next ↔
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos qCur) ηCur τNext ∧
        (∀ τ : Fin N → ℝ,
          IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos qCur) ηCur τ →
            totalThroughput B δt Θ Ps α H ws wd τ ηCur (activeSlotPos qCur) ≤
              totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur)) ∧
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur ηNext ∧
        (∀ η : Fin N → ℝ,
          IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur) τNext ηCur η →
            varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) η ≤
              varphi4 B δt τNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd) ηNext) ∧
        IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF ηNext τNext
          (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) qNext z₁Next z₂Next ∧
        (∀ (q : Fin (N + 1) → HorizPos) (z₁ z₂ : Fin N → ℝ),
          IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF ηNext τNext
            (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) q z₁ z₂ →
            scaThroughputQ B δt Θ Ps τNext ηNext
              (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁ z₂ ≤
              scaThroughputQ B δt Θ Ps τNext ηNext
                (canonicalSlackZ1 α H ws qCur) (canonicalSlackZ2 α H wd qCur) z₁Next z₂Next) :=
  Iff.rfl

/-- Proposition 1, Eq. (54): optimizing the DTS block increases or preserves the total
throughput from any `IsP1Feasible` iterate. -/
theorem alg1_step_tau_mono {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hCur : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    totalThroughput B δt Θ Ps α H ws wd τCur ηCur (activeSlotPos qCur) ≤
      totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur) := by
  have hCurTau := ((isP1Feasible_iff_isP1TauFeasible ..).mp hCur).1
  exact ((isAlg1Step_iff ..).mp hStep).2.1 τCur hCurTau

/-- Proposition 1, Eq. (55): exact SCA lower-bound chain for the backscatter update
block. -/
theorem alg1_step_eta_chain {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hCur : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    let φ1 := fun n ↦ varphi1 Θ Ps α H (activeSlotPos qCur n) ws wd
    totalThroughput B δt Θ Ps α H ws wd τNext ηCur (activeSlotPos qCur) =
        varphi4 B δt τNext φ1 ηCur ∧
      varphi4 B δt τNext φ1 ηCur ≤ varphi4 B δt τNext φ1 ηNext ∧
      varphi4 B δt τNext φ1 ηNext ≤
        totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qCur) := by
  intro φ1
  rcases (isP1Feasible_iff ..).mp hCur with ⟨_, _, _, _, _, hCurBox⟩
  rcases (isAlg1Step_iff ..).mp hStep with ⟨hTauFeas, _, _, hEtaOpt, _⟩
  rcases (isP1TauFeasible_iff ..).mp hTauFeas with ⟨hTauCache, hTauDem, _, _⟩
  have hCurP1Eta : IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos qCur)
      τNext ηCur :=
    (isP1EtaFeasible_iff ..).mpr ⟨hTauCache, hTauDem, hCurBox⟩
  refine ⟨totalThroughput_eq_varphi4 .., ?_, (totalThroughput_eq_varphi4 ..).symm.le⟩
  exact hEtaOpt ηCur (isP11EtaFeasible_self hCurP1Eta)

/-- Proposition 1, Eq. (56): exact Taylor-and-slack lower-bound chain for the
trajectory update block. -/
theorem alg1_step_q_chain {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hCur : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    let z1Cur := canonicalSlackZ1 α H ws qCur
    let z2Cur := canonicalSlackZ2 α H wd qCur
    totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qCur) =
        scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z1Cur z2Cur ∧
      scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z1Cur z2Cur ≤
        scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z₁Next z₂Next ∧
      scaThroughputQ B δt Θ Ps τNext ηNext z1Cur z2Cur z₁Next z₂Next ≤
        slackThroughput B δt Θ Ps τNext ηNext z₁Next z₂Next ∧
      slackThroughput B δt Θ Ps τNext ηNext z₁Next z₂Next ≤
        totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qNext) := by
  intro z1Cur z2Cur
  rcases (isP1Feasible_iff ..).mp hCur with ⟨_, _, _, hCurTraj, _, hCurBox⟩
  rcases (isAlg1Step_iff ..).mp hStep with ⟨hTauFeas, _, hEtaFeas, _, hQFeas, hQOpt⟩
  rcases (isP1TauFeasible_iff ..).mp hTauFeas with ⟨_, _, hTauEng, hTauBox⟩
  have hτ_nn : ∀ n, 0 ≤ τNext n := fun n ↦ ((isDTSBoxFeasible_iff ..).mp hTauBox n).1
  have hηCur_nn : ∀ n, 0 ≤ ηCur n := fun n ↦ ((isBackscatterBoxFeasible_iff ..).mp hCurBox).2 n |>.1
  have hEtaP1 := isP1EtaFeasible_of_isP11EtaFeasible hB hδt hΘ hPs hτ_nn hηCur_nn hEtaFeas
  rcases (isP1EtaFeasible_iff ..).mp hEtaP1 with ⟨hNextCache, hNextDem, hNextBox⟩
  have hηNext_nn : ∀ n, 0 ≤ ηNext n :=
    fun n ↦ ((isBackscatterBoxFeasible_iff ..).mp hNextBox).2 n |>.1
  have hCurP1Q : IsP1QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF ηNext τNext qCur :=
    (isP1QFeasible_iff ..).mpr ⟨hNextCache, hNextDem, hTauEng, hCurTraj⟩
  have hCurP12Q := isP12QFeasible_self hα hH hCurP1Q
  rcases (isP12QFeasible_iff ..).mp hQFeas with ⟨hzpos, hq1, hq2, _⟩
  refine ⟨?_, hQOpt qCur z1Cur z2Cur hCurP12Q, ?_, ?_⟩
  · rw [scaThroughputQ_self, slackThroughput_canonical_eq]
  · exact scaThroughputQ_le_slackThroughput hB hδt hΘ hPs hτ_nn hηNext_nn
      (fun n ↦ canonicalSlackZ1_pos α hH ws qCur n)
      (fun n ↦ canonicalSlackZ2_pos α hH wd qCur n)
      (fun n ↦ (hzpos n).1) (fun n ↦ (hzpos n).2)
  · exact slackThroughput_le_totalThroughput hα hH hB hδt hΘ hPs hτ_nn hηNext_nn
      (fun n ↦ (hzpos n).1) (fun n ↦ (hzpos n).2) hq1 hq2

/-- Single-step throughput monotonicity of Algorithm 1 from any `IsP1Feasible` iterate. -/
theorem alg1_step_throughput_mono {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τCur ηCur : Fin N → ℝ} {qCur : Fin (N + 1) → HorizPos}
    {τNext ηNext : Fin N → ℝ} {qNext : Fin (N + 1) → HorizPos} {z₁Next z₂Next : Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hCur : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur ηCur τCur)
    (hStep : IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF ηCur qCur
      τNext ηNext qNext z₁Next z₂Next) :
    totalThroughput B δt Θ Ps α H ws wd τCur ηCur (activeSlotPos qCur) ≤
      totalThroughput B δt Θ Ps α H ws wd τNext ηNext (activeSlotPos qNext) := by
  have h1 := alg1_step_tau_mono hCur hStep
  obtain ⟨h2a, h2b, h2c⟩ := alg1_step_eta_chain hCur hStep
  obtain ⟨h3a, h3b, h3c, h3d⟩ := alg1_step_q_chain hα hH hB hδt hΘ hPs hCur hStep
  linarith

/-- An infinite sequence of Algorithm 1 iterates starting from an `IsP1Feasible` initial point
`(q 0, η 0, τ 0)` and advancing by `IsAlg1Step` at every step `j : ℕ`. -/
def IsAlg1IterateSeq {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (τ η : ℕ → Fin N → ℝ) (q : ℕ → Fin (N + 1) → HorizPos)
    (z₁ z₂ : ℕ → Fin N → ℝ) : Prop :=
  IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF (q 0) (η 0) (τ 0) ∧
    ∀ j : ℕ, IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
      (η j) (q j) (τ (j + 1)) (η (j + 1)) (q (j + 1)) (z₁ (j + 1)) (z₂ (j + 1))

/-- Characterization of `IsAlg1IterateSeq`. -/
@[simp, grind =]
theorem isAlg1IterateSeq_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (τ η : ℕ → Fin N → ℝ) (q : ℕ → Fin (N + 1) → HorizPos)
    (z₁ z₂ : ℕ → Fin N → ℝ) :
    IsAlg1IterateSeq B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂ ↔
      IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF (q 0) (η 0) (τ 0) ∧
        ∀ j : ℕ, IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
          (η j) (q j) (τ (j + 1)) (η (j + 1)) (q (j + 1)) (z₁ (j + 1)) (z₂ (j + 1)) :=
  Iff.rfl

/-- Every iterate of `IsAlg1IterateSeq` unconditionally satisfies demand, cumulative LEH energy,
trajectory, DTS box, and backscatter box feasibility. -/
theorem alg1_seq_partial_feasible {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hμ : 0 ≤ μ)
    (hSeq : IsAlg1IterateSeq B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (j : ℕ) :
    IsDemandFeasible B δt Θ Ps α H S ws wd (τ j) (η j) (activeSlotPos (q j)) ∧
      IsCumulativeLEHEnergyFeasible (τ j) (activeSlotPos (q j)) δt Pc μ Ps ω0 α H ws ∧
      IsTrajectoryFeasible (q j) qI qF Vmax δt ∧
      IsDTSBoxFeasible (τ j) ∧ IsBackscatterBoxFeasible ηmax (η j) := by
  rcases (isAlg1IterateSeq_iff ..).mp hSeq with ⟨h0, hStep⟩
  cases j with
  | zero =>
    rcases (isP1Feasible_iff ..).mp h0 with ⟨_, hD, hE, hT, hB1, hB2⟩
    exact ⟨hD, hE, hT, hB1, hB2⟩
  | succ k =>
    rcases (isAlg1Step_iff ..).mp (hStep k) with ⟨hTau, _, hEta, _, hQ, _⟩
    have hTauBox := ((isP1TauFeasible_iff ..).mp hTau).2.2.2
    have hEtaBox := ((isP11EtaFeasible_iff ..).mp hEta).2.2
    have hη_nn : ∀ n, 0 ≤ η (k + 1) n :=
      fun n ↦ ((isBackscatterBoxFeasible_iff ..).mp hEtaBox).2 n |>.1
    have hDE := isDemand_and_energy_feasible_of_isP12QFeasible hα hH hB hδt hω0 hΘ hPs hμ
      hTauBox hη_nn (fun n ↦ canonicalSlackZ1_pos α hH ws (q k) n)
      (fun n ↦ canonicalSlackZ2_pos α hH wd (q k) n) hQ
    exact ⟨hDE.1, hDE.2.1, hDE.2.2, hTauBox, hEtaBox⟩

/-- When `IsCacheFeasible` holds along the iterate sequence, every iterate is `IsP1Feasible`. -/
theorem alg1_seq_isP1Feasible_of_cache {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hμ : 0 ≤ μ)
    (hSeq : IsAlg1IterateSeq B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (hCache : ∀ j : ℕ, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) (η j)
      (activeSlotPos (q j)))
    (j : ℕ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF (q j) (η j) (τ j) := by
  obtain ⟨hD, hE, hT, hB1, hB2⟩ :=
    alg1_seq_partial_feasible hα hH hB hδt hω0 hΘ hPs hμ hSeq j
  exact (isP1Feasible_iff ..).mpr ⟨hCache j, hD, hE, hT, hB1, hB2⟩

/-- Proposition 1 monotonicity: the total throughput along an
`IsAlg1IterateSeq` satisfying `IsCacheFeasible` at each iterate is non-decreasing. -/
theorem alg1_seq_throughput_monotone {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hμ : 0 ≤ μ)
    (hSeq : IsAlg1IterateSeq B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (hCache : ∀ j : ℕ, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) (η j)
      (activeSlotPos (q j))) :
    Monotone (fun j : ℕ ↦
      totalThroughput B δt Θ Ps α H ws wd (τ j) (η j) (activeSlotPos (q j))) :=
  monotone_nat_of_le_succ fun j ↦
    alg1_step_throughput_mono hα hH hB hδt hΘ hPs
      (alg1_seq_isP1Feasible_of_cache hα hH hB hδt hω0 hΘ hPs hμ hSeq hCache j)
      (((isAlg1IterateSeq_iff ..).mp hSeq).2 j)

/-- Proposition 1 convergence: the total throughput sequence of any
cache-feasible `IsAlg1IterateSeq` is monotone and bounded above by the uniform upper bound, hence
converges to a finite limit `L : ℝ`. -/
theorem alg1_seq_throughput_converges {N : ℕ} {B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ}
    {ws wd qI qF : HorizPos} {τ η : ℕ → Fin N → ℝ} {q : ℕ → Fin (N + 1) → HorizPos}
    {z₁ z₂ : ℕ → Fin N → ℝ}
    (hα : 0 < α) (hH : 0 < H) (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hω0 : 0 ≤ ω0) (hΘ : 0 ≤ Θ)
    (hPs : 0 ≤ Ps) (hμ : 0 ≤ μ)
    (hSeq : IsAlg1IterateSeq B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF τ η q z₁ z₂)
    (hCache : ∀ j : ℕ, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) (η j)
      (activeSlotPos (q j))) :
    ∃ L : ℝ, Tendsto
      (fun j : ℕ ↦ totalThroughput B δt Θ Ps α H ws wd (τ j) (η j) (activeSlotPos (q j)))
      atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun j ↦ totalThroughput B δt Θ Ps α H ws wd (τ j) (η j) (activeSlotPos (q j))
  have hMono : Monotone f :=
    alg1_seq_throughput_monotone hα hH hB hδt hω0 hΘ hPs hμ hSeq hCache
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨(N : ℝ) * δt * (B * Real.logb 2
      (1 + Θ * ηmax * Ps / ((H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2)))), ?_⟩
    rintro _ ⟨j, rfl⟩
    obtain ⟨_, _, _, hτBox, hηBox⟩ :=
      alg1_seq_partial_feasible hα hH hB hδt hω0 hΘ hPs hμ hSeq j
    exact totalThroughput_le_upperBound_of_isBackscatterBoxFeasible hB hδt hΘ hPs hα.le hH
      hτBox hηBox
  exact ⟨⨆ j, f j, tendsto_atTop_ciSup hMono hBdd⟩

/-- Non-vacuity witness showing that `IsAlg1IterateSeq` together with `∀ j, IsCacheFeasible` is
jointly inhabited on a non-degenerate 2D instance with `ws ≠ wd`, `qI ≠ qF`, `Θ = thetaFactor`,
and strictly positive physical parameters. -/
theorem exists_isAlg1IterateSeq_nondegenerate :
    ∃ (B δt ω0 σdSq Ps Pc μ α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
      (τ η : ℕ → Fin 1 → ℝ) (q : ℕ → Fin 2 → HorizPos) (z₁ z₂ : ℕ → Fin 1 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < α ∧ 0 < H ∧
        0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧ ws ≠ wd ∧ qI ≠ qF ∧
        IsAlg1IterateSeq B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ηmax
          ws wd qI qF τ η q z₁ z₂ ∧
        ∀ j : ℕ, IsCacheFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps α H σ S
          ws wd (τ j) (η j) (activeSlotPos (q j)) := by
  let Θ : ℝ := thetaFactor 1 1
  let ws : HorizPos := vec2 0 0
  let wd : HorizPos := vec2 1 0
  let qI : HorizPos := vec2 0 0
  let qF : HorizPos := vec2 1 0
  let q0 : Fin 2 → HorizPos := ![vec2 0 0, vec2 1 0]
  let τ0 : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let η0 : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let z10 : Fin 1 → ℝ := canonicalSlackZ1 2 1 ws q0
  let z20 : Fin 1 → ℝ := canonicalSlackZ2 2 1 wd q0
  have hws_wd : ws ≠ wd := fun h ↦ by
    have h0 := congrArg (fun v : HorizPos ↦ v 0) h
    norm_num [ws, wd] at h0
  have hqI_qF : qI ≠ qF := fun h ↦ by
    have h0 := congrArg (fun v : HorizPos ↦ v 0) h
    norm_num [qI, qF] at h0
  have hΘ_bounds : 1 / 3 < Θ ∧ Θ < 1 := by
    dsimp [Θ]
    rw [thetaFactor_def]
    have hE_lt : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have hexp_lt : Real.exp (-Real.eulerMascheroniConstant) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hexp_gt : 1 / 3 < Real.exp (-Real.eulerMascheroniConstant) := by
      linarith [Real.add_one_le_exp (-Real.eulerMascheroniConstant)]
    simp only [one_pow, mul_one, div_one]
    exact ⟨hexp_gt, hexp_lt⟩
  have hΘ_nn : 0 ≤ Θ := by linarith [hΘ_bounds.1]
  have hns : ‖activeSlotPos q0 0 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    rw [norm_sq_vec2_sub]; norm_num
  have hnd : ‖activeSlotPos q0 0 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0
    rw [norm_sq_vec2_sub]; norm_num
  have hz10_val : z10 0 = 2 := by
    dsimp [z10]; rw [canonicalSlackZ1_def, hns]; norm_num
  have hz20_val : z20 0 = 1 := by
    dsimp [z20]; rw [canonicalSlackZ2_def, hnd]; norm_num
  have hcache0 : IsCacheFeasible 1 1 1 Θ 12 2 1 1 (1 / 4) ws wd τ0 η0 (activeSlotPos q0) := by
    rw [isCacheFeasible_iff, totalThroughput_def, totalUplinkData_def, Fin.sum_univ_one,
      Fin.sum_univ_one, one_mul, one_mul]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hns, hnd]
    have harg_le : 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) ≤ 1 + 1 * 12 / (1 ^ 2 + 1) := by
      have : Θ < 1 := hΘ_bounds.2
      norm_num [η0]; linarith
    have harg_pos : 0 < 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) := by
      have : 1 / 3 < Θ := hΘ_bounds.1
      norm_num [η0]; positivity
    have hlog_le := Real.logb_le_logb_of_le one_lt_two harg_pos harg_le
    norm_num [τ0] at hlog_le ⊢
    linarith
  have hdem0 : IsDemandFeasible 1 1 Θ 12 2 1 (1 / 4) ws wd τ0 η0 (activeSlotPos q0) := by
    rw [isDemandFeasible_iff, totalThroughput_def, Fin.sum_univ_one, one_mul]
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hns, hnd]
    have harg_ge : 2 ≤ 1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) := by
      have : 1 / 3 < Θ := hΘ_bounds.1
      norm_num [η0]; linarith
    have hlog_ge : 1 ≤ Real.logb 2 (1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0))) := by
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
        _ ≤ Real.logb 2 (1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0))) :=
          Real.logb_le_logb_of_le one_lt_two zero_lt_two harg_ge
    norm_num [τ0]; linarith
  have heng0 : IsCumulativeLEHEnergyFeasible τ0 (activeSlotPos q0) 1 6 1 12 1 2 1 ws := by
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible
      ((isSlotLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [Fin.eq_zero n, backcomEnergyConsumption_def, lehHarvestedEnergy_def, hns]
    norm_num [τ0]
  have htraj0 : IsTrajectoryFeasible q0 qI qF 2 1 := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨fun n ↦ ?_, rfl, rfl⟩
    rw [Fin.eq_zero n, maxStepDist_def]
    have hstep : ‖q0 1 - q0 0‖ ^ 2 = 1 := by
      change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1; rw [norm_sq_vec2_sub]; norm_num
    have hnorm : ‖q0 1 - q0 0‖ = 1 := by nlinarith [norm_nonneg (q0 1 - q0 0)]
    simpa using hnorm.le.trans (by norm_num)
  have hτ0 : IsDTSBoxFeasible τ0 := (isDTSBoxFeasible_iff ..).mpr fun _ ↦ by norm_num [τ0]
  have hη0 : IsBackscatterBoxFeasible (1 / 2) η0 :=
    (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η0]⟩
  have hP1_0 : IsP1Feasible 1 1 1 Θ 12 6 1 2 1 1 (1 / 4) 2 (1 / 2) ws wd qI qF q0 η0 τ0 :=
    (isP1Feasible_iff ..).mpr ⟨hcache0, hdem0, heng0, htraj0, hτ0, hη0⟩
  have hP1Q_0 := ((isP1Feasible_iff_isP1QFeasible ..).mp hP1_0).1
  have hP1Eta_0 : IsP1EtaFeasible 1 1 1 Θ 12 2 1 1 (1 / 4) (1 / 2) ws wd
      (activeSlotPos q0) τ0 η0 :=
    (isP1EtaFeasible_iff ..).mpr ⟨hcache0, hdem0, hη0⟩
  have hStep0 : IsAlg1Step 1 1 1 Θ 12 6 1 2 1 1 (1 / 4) 2 (1 / 2) ws wd qI qF
      η0 q0 τ0 η0 q0 z10 z20 := by
    refine (isAlg1Step_iff ..).mpr
      ⟨((isP1Feasible_iff_isP1TauFeasible ..).mp hP1_0).1, ?_,
        isP11EtaFeasible_self hP1Eta_0, ?_, isP12QFeasible_self zero_lt_two one_pos hP1Q_0, ?_⟩
    · intro τ hτ
      have hτ_eng := ((isP1TauFeasible_iff ..).mp hτ).2.2.1
      rw [isCumulativeLEHEnergyFeasible_iff] at hτ_eng
      have h0 := hτ_eng 0
      have hIic0 : Finset.Iic (0 : Fin 1) = {0} := by ext i; simp [Fin.eq_zero i]
      rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, backcomEnergyConsumption_def,
        lehHarvestedEnergy_def, hns] at h0
      norm_num at h0
      have hτ_le : τ 0 ≤ 1 / 2 := by linarith
      rw [totalThroughput_def, totalThroughput_def, Fin.sum_univ_one, Fin.sum_univ_one, one_mul,
        one_mul, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one, hns, hnd]
      have hlog_nn : 0 ≤ Real.logb 2 (1 + Θ * η0 0 * 12 / ((1 ^ 2 + 1) * (1 ^ 2 + 0))) := by
        apply Real.logb_nonneg one_lt_two
        have : 1 / 3 < Θ := hΘ_bounds.1
        norm_num [η0]; linarith
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le zero_le_one) hlog_nn
      simpa [τ0] using hmul
    · intro η hη
      have hη_box := ((isBackscatterBoxFeasible_iff ..).mp
        ((isP11EtaFeasible_iff ..).mp hη).2.2).2 0
      have hφ1_nn : 0 ≤ varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd :=
        varphi1_nonneg hΘ_nn (by norm_num) _ _ _
      rw [varphi4_def, varphi4_def, Fin.sum_univ_one, Fin.sum_univ_one, one_mul, one_mul]
      have harg_pos : 0 < 1 + varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd * η 0 :=
        add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1_nn hη_box.1)
      have hlog_le :
          Real.logb 2 (1 + varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd * η 0) ≤
            Real.logb 2 (1 + varphi1 Θ 12 2 1 (activeSlotPos q0 0) ws wd * η0 0) :=
        Real.logb_le_logb_of_le one_lt_two harg_pos (by
          have : η 0 ≤ η0 0 := by simpa [η0] using hη_box.2
          gcongr)
      exact mul_le_mul_of_nonneg_left hlog_le (by norm_num [τ0])
    · intro q z₁ z₂ hQ
      rcases (isP12QFeasible_iff ..).mp hQ with ⟨_, hq1, hq2, _, _, _, hqT⟩
      have hq_last : q (Fin.last 1) = qF := ((isTrajectoryFeasible_iff ..).mp hqT).2.2
      have hq_act : activeSlotPos q 0 = activeSlotPos q0 0 := by
        rw [activeSlotPos_apply, activeSlotPos_apply]
        change q (Fin.last 1) = qF
        exact hq_last
      have hz1_ge : z10 0 ≤ z₁ 0 := by
        have h1 := hq1 0
        rw [hq_act, hns, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h1
        linarith [hz10_val]
      have hz2_ge : z20 0 ≤ z₂ 0 := by
        have h2 := hq2 0
        rw [hq_act, hnd, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at h2
        linarith [hz20_val]
      rw [scaThroughputQ_def, scaThroughputQ_def, Fin.sum_univ_one, Fin.sum_univ_one, one_mul,
        one_mul, theta2_self, theta2_def]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hΘ_nn' : 0 ≤ Θ * η0 0 * 12 := by
        norm_num [η0]; positivity
      have hden1_pos : 0 < z10 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2 := by
        rw [hz10_val, hz20_val]; positivity
      have hden2_pos : 0 < z20 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2 := by
        rw [hz10_val, hz20_val]; positivity
      have ht1 : 0 ≤ Θ * η0 0 * 12 * (z₁ 0 - z10 0) /
          (z10 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2) :=
        div_nonneg (mul_nonneg hΘ_nn' (sub_nonneg.mpr hz1_ge)) hden1_pos.le
      have ht2 : 0 ≤ Θ * η0 0 * 12 * (z₂ 0 - z20 0) /
          (z20 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2) :=
        div_nonneg (mul_nonneg hΘ_nn' (sub_nonneg.mpr hz2_ge)) hden2_pos.le
      have hle :
          Real.logb 2 (1 + Θ * η0 0 * 12 / (z10 0 * z20 0)) -
              Θ * η0 0 * 12 * (z₁ 0 - z10 0) /
                (z10 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2) -
              Θ * η0 0 * 12 * (z₂ 0 - z20 0) /
                (z20 0 * (z10 0 * z20 0 + Θ * η0 0 * 12) * Real.log 2) ≤
            Real.logb 2 (1 + Θ * η0 0 * 12 / (z10 0 * z20 0)) := by linarith
      exact mul_le_mul_of_nonneg_left hle (by norm_num [τ0])
  exact ⟨1, 1, 1, 1, 12, 6, 1, 2, 1, 1, 1 / 4, 2, 1 / 2, ws, wd, qI, qF,
    fun _ ↦ τ0, fun _ ↦ η0, fun _ ↦ q0, fun _ ↦ z10, fun _ ↦ z20,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hws_wd, hqI_qF, (isAlg1IterateSeq_iff ..).mpr ⟨hP1_0, fun _ ↦ hStep0⟩,
    fun _ ↦ hcache0⟩

end Algorithm1AndProposition1

end Papers.arxiv_2011_07955
