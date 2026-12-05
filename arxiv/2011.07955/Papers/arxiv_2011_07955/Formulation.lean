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

public import Papers.arxiv_2011_07955.RateModel

/-!
# Problem Formulations, Global Throughput Bound, and Non-Vacuity Witnesses

Optimization problem formulations `\mathcal{P}_1` and `\mathcal{P}_2`, global uniform throughput
upper bound, and joint intended-domain non-vacuity witnesses for `arXiv:2011.07955v1`
(`Main_Arxiv.tex`).

## Main declarations

- **Problem formulations & global upper bound**: `activeSlotPos`, `totalThroughput`,
  `totalUplinkData`, `totalThroughput_eq_sum_approxRateDest`, `totalUplinkData_eq_sum_approxRateUB`,
  `IsCacheFeasible`, `IsDemandFeasible`, `IsDTSBoxFeasible`, `IsBackscatterBoxFeasible`,
  `IsP1Feasible`, `IsP2Feasible`, `totalThroughput_le_upperBound`,
  `totalThroughput_le_upperBound_of_isBackscatterBoxFeasible`.
- **Non-vacuity witnesses**: `exists_isP1Feasible_nondegenerate`,
  `exists_isP2Feasible_nondegenerate`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Problem formulations `\mathcal{P}_1` (Eq. (21)) and `\mathcal{P}_2` (Eq. (57)),
  plus the global throughput upper bound: `activeSlotPos` through
  `totalThroughput_le_upperBound_of_isBackscatterBoxFeasible`.

## Implementation notes

- Line 182 writes `\mathcal{N} = \{0, \dots, N\}` for trajectory waypoints `q_0, \dots, q_N`,
  whereas Eqs. (1), (8), (34a), (B.1), and (59a)
  index `N` active transmission slots of duration `\delta_t = T / N`; `activeSlotPos q n = q n.succ`
  (`n : Fin N`) tracks the `N` active slots consistently along `q : Fin (N + 1) → HorizPos`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_07955

section ProblemFormulations

/-- Active UAV horizontal position `q (n + 1)` associated with transmission slot `n : Fin N`
for a trajectory `q : Fin (N + 1) → HorizPos`. -/
def activeSlotPos {N : ℕ} (q : Fin (N + 1) → HorizPos) (n : Fin N) : HorizPos := q n.succ

/-- Unfolding lemma for `activeSlotPos`. -/
theorem activeSlotPos_def {N : ℕ} (q : Fin (N + 1) → HorizPos) (n : Fin N) :
    activeSlotPos q n = q n.succ := by rfl

/-- Evaluation lemma for `activeSlotPos`. -/
@[simp, grind =]
theorem activeSlotPos_apply {N : ℕ} (q : Fin (N + 1) → HorizPos) (n : Fin N) :
    activeSlotPos q n = q n.succ := by rfl

/-- Total approximated downlink throughput collected at the destination over `N` time slots. -/
noncomputable def totalThroughput {N : ℕ} (B δt Θ Ps α H : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) : ℝ :=
  B * ∑ n : Fin N, τ n * δt *
    Real.logb 2
      (1 + Θ * η n * Ps /
        ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)))

/-- Unfolding lemma for `totalThroughput`. -/
theorem totalThroughput_def {N : ℕ} (B δt Θ Ps α H : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) :
    totalThroughput B δt Θ Ps α H ws wd τ η q =
      B * ∑ n : Fin N, τ n * δt *
        Real.logb 2
          (1 + Θ * η n * Ps /
            ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) := by
  rfl

/-- Expresses `totalThroughput` as a weighted sum of per-slot `approxRateDest` values. -/
theorem totalThroughput_eq_sum_approxRateDest {N : ℕ} (B δt Θ Ps α H : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) :
    totalThroughput B δt Θ Ps α H ws wd τ η q =
      ∑ n : Fin N, τ n * δt * approxRateDest B Θ (η n) Ps α H (q n) ws wd := by
  rw [totalThroughput_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [approxRateDest_def]
  ring

/-- Total approximated uplink data transferred from the source to the UAV over `N` time slots. -/
noncomputable def totalUplinkData {N : ℕ} (B δt ω0 Ps α H : ℝ) (ws : HorizPos)
    (τ : Fin N → ℝ) (q : Fin N → HorizPos) : ℝ :=
  B * ∑ n : Fin N, τ n * δt *
    Real.logb 2 (1 + ω0 * Ps / (H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2))

/-- Unfolding lemma for `totalUplinkData`. -/
theorem totalUplinkData_def {N : ℕ} (B δt ω0 Ps α H : ℝ) (ws : HorizPos)
    (τ : Fin N → ℝ) (q : Fin N → HorizPos) :
    totalUplinkData B δt ω0 Ps α H ws τ q =
      B * ∑ n : Fin N, τ n * δt *
        Real.logb 2 (1 + ω0 * Ps / (H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2)) := by
  rfl

/-- Expresses `totalUplinkData` as a weighted sum of per-slot `approxRateUB` values. -/
theorem totalUplinkData_eq_sum_approxRateUB {N : ℕ} (B δt ω0 Ps α H : ℝ) (ws : HorizPos)
    (τ : Fin N → ℝ) (q : Fin N → HorizPos) :
    totalUplinkData B δt ω0 Ps α H ws τ q =
      ∑ n : Fin N, τ n * δt * approxRateUB B ω0 Ps α H (q n) ws := by
  rw [totalUplinkData_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [approxRateUB_def]
  ring

/-- Cache-conservation constraint: destination throughput cannot exceed uplink data plus cached
data `σ * S`. -/
def IsCacheFeasible {N : ℕ} (B δt ω0 Θ Ps α H σ S : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) : Prop :=
  totalThroughput B δt Θ Ps α H ws wd τ η q ≤ totalUplinkData B δt ω0 Ps α H ws τ q + σ * S

/-- Characterization of `IsCacheFeasible`. -/
@[simp, grind =]
theorem isCacheFeasible_iff {N : ℕ} (B δt ω0 Θ Ps α H σ S : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) :
    IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ↔
      totalThroughput B δt Θ Ps α H ws wd τ η q ≤
        totalUplinkData B δt ω0 Ps α H ws τ q + σ * S := Iff.rfl

/-- Destination data-demand constraint: total collected throughput is at least `S`. -/
def IsDemandFeasible {N : ℕ} (B δt Θ Ps α H S : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) : Prop :=
  S ≤ totalThroughput B δt Θ Ps α H ws wd τ η q

/-- Characterization of `IsDemandFeasible`. -/
@[simp, grind =]
theorem isDemandFeasible_iff {N : ℕ} (B δt Θ Ps α H S : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) :
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ↔
      S ≤ totalThroughput B δt Θ Ps α H ws wd τ η q := Iff.rfl

/-- Dynamic time-splitting (DTS) box constraint: `0 ≤ τ n ≤ 1` in every slot. -/
def IsDTSBoxFeasible {N : ℕ} (τ : Fin N → ℝ) : Prop := ∀ n : Fin N, 0 ≤ τ n ∧ τ n ≤ 1

/-- Characterization of `IsDTSBoxFeasible`. -/
@[simp, grind =]
theorem isDTSBoxFeasible_iff {N : ℕ} (τ : Fin N → ℝ) :
    IsDTSBoxFeasible τ ↔ ∀ n : Fin N, 0 ≤ τ n ∧ τ n ≤ 1 := Iff.rfl

/-- Backscatter reflection-coefficient box constraint: `0 < ηmax < 1` and `0 ≤ η n ≤ ηmax` in
every slot. -/
def IsBackscatterBoxFeasible {N : ℕ} (ηmax : ℝ) (η : Fin N → ℝ) : Prop :=
  (0 < ηmax ∧ ηmax < 1) ∧ ∀ n : Fin N, 0 ≤ η n ∧ η n ≤ ηmax

/-- Characterization of `IsBackscatterBoxFeasible`. -/
@[simp, grind =]
theorem isBackscatterBoxFeasible_iff {N : ℕ} (ηmax : ℝ) (η : Fin N → ℝ) :
    IsBackscatterBoxFeasible ηmax η ↔
      (0 < ηmax ∧ ηmax < 1) ∧ ∀ n : Fin N, 0 ≤ η n ∧ η n ≤ ηmax := Iff.rfl

/-- Full feasibility predicate for the linear energy harvesting optimization problem `P₁`. -/
def IsP1Feasible {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
    IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
    IsTrajectoryFeasible q qI qF Vmax δt ∧
    IsDTSBoxFeasible τ ∧ IsBackscatterBoxFeasible ηmax η

/-- Characterization of `IsP1Feasible`. -/
@[simp, grind =]
theorem isP1Feasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
        IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
        IsTrajectoryFeasible q qI qF Vmax δt ∧
        IsDTSBoxFeasible τ ∧ IsBackscatterBoxFeasible ηmax η := Iff.rfl

/-- Full feasibility predicate for the non-linear energy harvesting optimization problem `P₂`. -/
def IsP2Feasible {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
    IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws ∧
    IsTrajectoryFeasible q qI qF Vmax δt ∧
    IsDTSBoxFeasible τ ∧ IsBackscatterBoxFeasible ηmax η

/-- Characterization of `IsP2Feasible`. -/
@[simp, grind =]
theorem isP2Feasible_iff {N : ℕ} (B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
    (ws wd qI qF : HorizPos) (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP2Feasible B δt ω0 Θ Ps Pc Ξ β ν α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos q) ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos q) ∧
        IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) δt Pc Ξ β ν Ps ω0 α H ws ∧
        IsTrajectoryFeasible q qI qF Vmax δt ∧
        IsDTSBoxFeasible τ ∧ IsBackscatterBoxFeasible ηmax η := Iff.rfl

/-- Global uniform upper bound on total approximated throughput over `N` slots in terms of the
slot count, slot duration, altitude `H`, and maximum backscatter coefficient `ηmax`. -/
theorem totalThroughput_le_upperBound {N : ℕ} {B δt Θ Ps α H ηmax : ℝ} {ws wd : HorizPos}
    {τ η : Fin N → ℝ} {q : Fin N → HorizPos}
    (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps) (hα : 0 ≤ α) (hH : 0 < H)
    (hτ : IsDTSBoxFeasible τ) (hη : ∀ n : Fin N, 0 ≤ η n ∧ η n ≤ ηmax) :
    totalThroughput B δt Θ Ps α H ws wd τ η q ≤
      N * δt * (B * Real.logb 2 (1 + Θ * ηmax * Ps / ((H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2)))) := by
  rw [totalThroughput_def]
  have hH2_pos : 0 < H ^ 2 := sq_pos_of_pos hH
  have hHpow_pos : 0 < (H ^ 2) ^ (α / 2) := Real.rpow_pos_of_pos hH2_pos _
  have hden0_pos : 0 < (H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2) := mul_pos hHpow_pos hHpow_pos
  let ubLog := Real.logb 2 (1 + Θ * ηmax * Ps / ((H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2)))
  have h_slot_le : ∀ n : Fin N,
      τ n * δt * Real.logb 2
        (1 + Θ * η n * Ps /
          ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) ≤
        δt * ubLog := by
    intro n
    have hpow_s : (H ^ 2) ^ (α / 2) ≤ (H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) :=
      Real.rpow_le_rpow hH2_pos.le (le_add_of_nonneg_right (sq_nonneg _))
        (div_nonneg hα zero_le_two)
    have hpow_d : (H ^ 2) ^ (α / 2) ≤ (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2) :=
      Real.rpow_le_rpow hH2_pos.le (le_add_of_nonneg_right (sq_nonneg _))
        (div_nonneg hα zero_le_two)
    have hden_le : (H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2) ≤
        (H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2) :=
      mul_le_mul hpow_s hpow_d hHpow_pos.le (hHpow_pos.le.trans hpow_s)
    have hnum_nonneg : 0 ≤ Θ * η n * Ps := mul_nonneg (mul_nonneg hΘ (hη n).1) hPs
    have hnum_le : Θ * η n * Ps ≤ Θ * ηmax * Ps :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hη n).2 hΘ) hPs
    have hfrac_le :
        Θ * η n * Ps /
            ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)) ≤
          Θ * ηmax * Ps / ((H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2)) :=
      div_le_div₀ (hnum_nonneg.trans hnum_le) hnum_le hden0_pos hden_le
    have hfrac_nonneg : 0 ≤ Θ * η n * Ps /
        ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)) :=
      div_nonneg hnum_nonneg (hden0_pos.le.trans hden_le)
    have hlog_nonneg : 0 ≤ Real.logb 2 (1 + Θ * η n * Ps /
        ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) :=
      Real.logb_nonneg one_lt_two (by linarith)
    have hlog_le : Real.logb 2 (1 + Θ * η n * Ps /
        ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) ≤ ubLog :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    calc
      τ n * δt * Real.logb 2 (1 + Θ * η n * Ps /
          ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)))
          ≤ 1 * δt * Real.logb 2 (1 + Θ * η n * Ps /
            ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hτ n).2 hδt) hlog_nonneg
      _ = δt * Real.logb 2 (1 + Θ * η n * Ps /
            ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) := by
        rw [one_mul]
      _ ≤ δt * ubLog := mul_le_mul_of_nonneg_left hlog_le hδt
  have hsum_le :
      ∑ n : Fin N, τ n * δt * Real.logb 2
        (1 + Θ * η n * Ps /
          ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2))) ≤
        (N : ℝ) * (δt * ubLog) := by
    calc
      ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + Θ * η n * Ps /
          ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)))
          ≤ ∑ _ : Fin N, δt * ubLog := Finset.sum_le_sum (fun n _ ↦ h_slot_le n)
      _ = (N : ℝ) * (δt * ubLog) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + Θ * η n * Ps /
        ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)))
        ≤ B * ((N : ℝ) * (δt * ubLog)) := mul_le_mul_of_nonneg_left hsum_le hB
    _ = (N : ℝ) * δt * (B * ubLog) := by ring

/-- Global uniform throughput upper bound specialized to `IsBackscatterBoxFeasible`. -/
theorem totalThroughput_le_upperBound_of_isBackscatterBoxFeasible
    {N : ℕ} {B δt Θ Ps α H ηmax : ℝ} {ws wd : HorizPos} {τ η : Fin N → ℝ}
    {q : Fin N → HorizPos} (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hα : 0 ≤ α) (hH : 0 < H) (hτ : IsDTSBoxFeasible τ)
    (hη : IsBackscatterBoxFeasible ηmax η) :
    totalThroughput B δt Θ Ps α H ws wd τ η q ≤
      N * δt * (B * Real.logb 2 (1 + Θ * ηmax * Ps / ((H ^ 2) ^ (α / 2) * (H ^ 2) ^ (α / 2)))) :=
  totalThroughput_le_upperBound hB hδt hΘ hPs hα hH hτ hη.2

end ProblemFormulations

section SanityChecks

private lemma twoSlot_p1_p2_witness :
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 1 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 2 0
    let q : Fin 3 → HorizPos := ![vec2 0 0, vec2 1 0, vec2 2 0]
    let η : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let τ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    ws ≠ wd ∧ qI ≠ qF ∧
      IsP1Feasible 1 1 1 (thetaFactor 1 1) 24 (1 / 10) 1 2 1 (1 / 2) (1 / 4) 2 (1 / 2)
        ws wd qI qF q η τ ∧
      IsP2Feasible 1 1 1 (thetaFactor 1 1) 24 (1 / 10) 1 1 1 2 1 (1 / 2) (1 / 4) 2 (1 / 2)
        ws wd qI qF q η τ := by
  intro ws wd qI qF q η τ
  have hws_wd : ws ≠ wd := fun h ↦ by
    have h0 := congrArg (fun v : HorizPos ↦ v 0) h
    norm_num [ws, wd] at h0
  have hqI_qF : qI ≠ qF := fun h ↦ by
    have h0 := congrArg (fun v : HorizPos ↦ v 0) h
    norm_num [qI, qF] at h0
  have hnorm_s0 : ‖activeSlotPos q 0 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]
    change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    rw [norm_sq_vec2_sub]
    norm_num
  have hnorm_d0 : ‖activeSlotPos q 0 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]
    change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0
    rw [norm_sq_vec2_sub]
    norm_num
  have hnorm_s1 : ‖activeSlotPos q 1 - ws‖ ^ 2 = 4 := by
    rw [activeSlotPos_apply]
    change ‖vec2 2 0 - vec2 0 0‖ ^ 2 = 4
    rw [norm_sq_vec2_sub]
    norm_num
  have hnorm_d1 : ‖activeSlotPos q 1 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]
    change ‖vec2 2 0 - vec2 1 0‖ ^ 2 = 1
    rw [norm_sq_vec2_sub]
    norm_num
  have hnorm_le : ∀ n : Fin 2, ‖activeSlotPos q n - ws‖ ^ 2 ≤ 4 :=
    Fin.cases (by linarith [hnorm_s0]) fun k ↦ by rw [Fin.eq_zero k]; exact hnorm_s1.le
  have hΘ_bounds : 1 / 3 < thetaFactor 1 1 ∧ thetaFactor 1 1 < 1 := by
    rw [thetaFactor_def]
    have hE_lt : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have hexp_lt : Real.exp (-Real.eulerMascheroniConstant) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [Real.one_half_lt_eulerMascheroniConstant])
    have hexp_gt : 1 / 3 < Real.exp (-Real.eulerMascheroniConstant) := by
      linarith [Real.add_one_le_exp (-Real.eulerMascheroniConstant)]
    simp only [one_pow, mul_one, div_one]
    exact ⟨hexp_gt, hexp_lt⟩
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hcache :
      IsCacheFeasible 1 1 1 (thetaFactor 1 1) 24 2 1 (1 / 2) (1 / 4) ws wd τ η
        (activeSlotPos q) := by
    rw [isCacheFeasible_iff, totalThroughput_def, totalUplinkData_def]
    have h_sum_le :
        ∑ n : Fin 2, τ n * 1 * Real.logb 2
            (1 + thetaFactor 1 1 * η n * 24 /
              ((1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ ((2 : ℝ) / 2) *
                (1 ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) ^ ((2 : ℝ) / 2))) ≤
          ∑ n : Fin 2, τ n * 1 * Real.logb 2
            (1 + 1 * 24 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) ^ ((2 : ℝ) / 2)) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [hpow2, Real.rpow_one, Real.rpow_one]
      have hds_pos : 0 < 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 := by positivity
      have hdd_ge : 1 ≤ 1 ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2 := by
        linarith [sq_nonneg ‖activeSlotPos q n - wd‖]
      have hηn : η n = 1 / 4 := rfl
      have hnum_nn : 0 ≤ thetaFactor 1 1 * η n * 24 := by rw [hηn]; linarith [hΘ_bounds.1]
      have hnum_le : thetaFactor 1 1 * η n * 24 ≤ 1 * 24 := by rw [hηn]; linarith [hΘ_bounds.2]
      have hfrac_le :
          thetaFactor 1 1 * η n * 24 /
              ((1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2)) ≤
            1 * 24 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by
        calc
          thetaFactor 1 1 * η n * 24 /
              ((1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2))
              ≤ thetaFactor 1 1 * η n * 24 / ((1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) * 1) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity)
              (mul_le_mul_of_nonneg_left hdd_ge hds_pos.le)
          _ = thetaFactor 1 1 * η n * 24 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by rw [mul_one]
          _ ≤ 1 * 24 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) :=
            div_le_div_of_nonneg_right hnum_le hds_pos.le
      have hden_pos :
          0 < (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2) :=
        mul_pos hds_pos (by linarith)
      have hpos1 :
          0 < 1 + thetaFactor 1 1 * η n * 24 /
            ((1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q n - wd‖ ^ 2)) := by
        linarith [div_nonneg hnum_nn hden_pos.le]
      have hlog_le := Real.logb_le_logb_of_le one_lt_two hpos1 (add_le_add le_rfl hfrac_le)
      exact mul_le_mul_of_nonneg_left hlog_le (by norm_num [τ])
    linarith
  have hdemand :
      IsDemandFeasible 1 1 (thetaFactor 1 1) 24 2 1 (1 / 4) ws wd τ η (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_def, Fin.sum_univ_two, one_mul, hpow2]
    simp only [Real.rpow_one, τ, mul_one]
    have h0_arg :
        2 < 1 + thetaFactor 1 1 * η 0 * 24 /
          ((1 ^ 2 + ‖activeSlotPos q 0 - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q 0 - wd‖ ^ 2)) := by
      rw [hnorm_s0, hnorm_d0]; norm_num [η]; linarith [hΘ_bounds.1]
    have h0_log :
        1 < Real.logb 2 (1 + thetaFactor 1 1 * η 0 * 24 /
          ((1 ^ 2 + ‖activeSlotPos q 0 - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q 0 - wd‖ ^ 2))) :=
      (Real.logb_self_eq_one one_lt_two).symm.trans_lt
        (Real.logb_lt_logb one_lt_two zero_lt_two h0_arg)
    have h1_log :
        0 ≤ Real.logb 2 (1 + thetaFactor 1 1 * η 1 * 24 /
          ((1 ^ 2 + ‖activeSlotPos q 1 - ws‖ ^ 2) * (1 ^ 2 + ‖activeSlotPos q 1 - wd‖ ^ 2))) := by
      rw [hnorm_s1, hnorm_d1]; norm_num [η]
      exact Real.logb_nonneg one_lt_two (by linarith [hΘ_bounds.1])
    linarith
  have htraj : IsTrajectoryFeasible q qI qF 2 1 := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨fun n ↦ ?_, rfl, rfl⟩
    rw [maxStepDist_def]
    refine Fin.cases ?_ ?_ n
    · have hstep : ‖q 1 - q 0‖ ^ 2 = 1 := by
        change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
        rw [norm_sq_vec2_sub]
        norm_num
      have hnorm : ‖q 1 - q 0‖ = 1 := by nlinarith [norm_nonneg (q 1 - q 0)]
      simpa using hnorm.le.trans (by norm_num)
    · intro k
      rw [Fin.eq_zero k]
      have hstep : ‖q 2 - q 1‖ ^ 2 = 1 := by
        change ‖vec2 2 0 - vec2 1 0‖ ^ 2 = 1
        rw [norm_sq_vec2_sub]
        norm_num
      have hnorm : ‖q 2 - q 1‖ = 1 := by nlinarith [norm_nonneg (q 2 - q 1)]
      simpa using hnorm.le.trans (by norm_num)
  have hτ : IsDTSBoxFeasible τ := fun _ ↦ by norm_num [τ]
  have hη : IsBackscatterBoxFeasible (1 / 2) η :=
    ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η]⟩
  have hleh :
      IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) 1 (1 / 10) 1 24 1 2 1 ws := by
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible
      ((isSlotLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [backcomEnergyConsumption_def, lehHarvestedEnergy_def, hpow2, Real.rpow_one]
    have hden_le : 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ 5 := by linarith [hnorm_le n]
    have hden_pos : 0 < 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 := by positivity
    have hτn : τ n = 1 / 2 := rfl
    rw [hτn]
    have hdiv : (12 : ℝ) / 5 ≤
        1 * (1 - 1 / 2) * 1 * 1 * 24 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by
      calc (12 : ℝ) / 5 ≤ 12 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
        _ = 1 * (1 - 1 / 2) * 1 * 1 * 24 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by ring
    linarith
  have hnleh :
      IsCumulativeNLEHEnergyFeasible τ (activeSlotPos q) 1 (1 / 10) 1 1 1 24 1 2 1 ws := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1φ_pos : 0 < 1 - nlehOffset 1 1 := one_sub_nlehOffset_pos 1 1
    have hφ_le : nlehOffset 1 1 ≤ 1 / 3 := by
      rw [nlehOffset_def, one_mul]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine IsSlotNLEHEnergyFeasible.isCumulativeNLEHEnergyFeasible
      ((isSlotNLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [backcomEnergyConsumption_def, nlehHarvestedEnergy_eq_mul_nlehHarvestedPower,
      nlehHarvestedPower_def, hpow2, Real.rpow_one]
    have hden_le : 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 ≤ 5 := by linarith [hnorm_le n]
    have hden_pos : 0 < 1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2 := by positivity
    have hprx_ge : (4 : ℝ) ≤ 24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by
      calc (4 : ℝ) ≤ 24 / 5 := by norm_num
        _ ≤ 24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2) := by
          rw [mul_one]; exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    have hexp3_ge : (8 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [h3]; nlinarith
    have hexp_le :
        Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) + 1 * 1) ≤
          Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_term_le :
        Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) + 1 * 1) ≤ 1 / 8 := by
      refine hexp_le.trans ?_
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hexp3_ge
    have hsig_ge :
        (8 : ℝ) / 9 ≤
          1 / (1 + Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) + 1 * 1)) := by
      calc (8 : ℝ) / 9 = 1 / (9 / 8) := by norm_num
        _ ≤ 1 / (1 + Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) + 1 * 1)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
    have hcoeff_ge : (1 : ℝ) ≤ 1 / (1 - nlehOffset 1 1) := by
      rw [le_div_iff₀ h1φ_pos, one_mul]; linarith [nlehOffset_pos 1 1]
    have hpow_ge :
        (5 : ℝ) / 9 ≤
          1 / (1 - nlehOffset 1 1) *
            (1 / (1 + Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) + 1 * 1)) -
              nlehOffset 1 1) := by
      calc (5 : ℝ) / 9 = 1 * (5 / 9) := (one_mul _).symm
        _ ≤ 1 / (1 - nlehOffset 1 1) *
              (1 / (1 + Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) +
                1 * 1)) - nlehOffset 1 1) :=
          mul_le_mul hcoeff_ge (by linarith) (by norm_num) (by positivity)
    have hτn : τ n = 1 / 2 := rfl
    have hlhs : τ n * 1 * (1 / 10) = 1 / 20 := by rw [hτn]; norm_num
    have hrhs : (1 / 20 : ℝ) ≤ (1 - 1 / 2) * 1 * (5 / 9) := by norm_num
    have hrhs_le :
        (1 - 1 / 2) * 1 * (5 / 9) ≤
          (1 - 1 / 2) * 1 * (1 / (1 - nlehOffset 1 1) *
            (1 / (1 + Real.exp (-1 * (24 * 1 / (1 ^ 2 + ‖activeSlotPos q n - ws‖ ^ 2)) +
              1 * 1)) - nlehOffset 1 1)) :=
      mul_le_mul_of_nonneg_left hpow_ge (by norm_num)
    rw [hτn]
    exact hlhs.le.trans (hrhs.trans hrhs_le)
  exact ⟨hws_wd, hqI_qF, ⟨hcache, hdemand, hleh, htraj, hτ, hη⟩,
    ⟨hcache, hdemand, hnleh, htraj, hτ, hη⟩⟩

/-- Non-vacuity witness showing that `IsP1Feasible` is jointly inhabited on a non-degenerate
2-slot 2D trajectory with distinct endpoints, positive altitude, and `Θ = thetaFactor ω0 σdSq`. -/
theorem exists_isP1Feasible_nondegenerate :
    ∃ (B δt ω0 σdSq Ps Pc μ α H σ S Vmax ηmax : ℝ)
      (ws wd qI qF : HorizPos) (q : Fin 3 → HorizPos) (η τ : Fin 2 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < α ∧ 0 < H ∧
        0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧ ws ≠ wd ∧ qI ≠ qF ∧
        IsP1Feasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ηmax
          ws wd qI qF q η τ := by
  obtain ⟨hws_wd, hqI_qF, hP1, _⟩ := twoSlot_p1_p2_witness
  exact ⟨1, 1, 1, 1, 24, 1 / 10, 1, 2, 1, 1 / 2, 1 / 4, 2, 1 / 2, vec2 0 0, vec2 1 0, vec2 0 0,
    vec2 2 0, ![vec2 0 0, vec2 1 0, vec2 2 0], fun _ ↦ 1 / 4, fun _ ↦ 1 / 2, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hws_wd, hqI_qF, hP1⟩

/-- Non-vacuity witness showing that `IsP2Feasible` is jointly inhabited on a non-degenerate
2-slot 2D trajectory with distinct endpoints, positive altitude, and `Θ = thetaFactor ω0 σdSq`. -/
theorem exists_isP2Feasible_nondegenerate :
    ∃ (B δt ω0 σdSq Ps Pc Ξ β ν α H σ S Vmax ηmax : ℝ)
      (ws wd qI qF : HorizPos) (q : Fin 3 → HorizPos) (η τ : Fin 2 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < Ξ ∧ 0 < β ∧ 0 < ν ∧
        0 < α ∧ 0 < H ∧ 0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧
        ws ≠ wd ∧ qI ≠ qF ∧
        IsP2Feasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc Ξ β ν α H σ S Vmax ηmax
          ws wd qI qF q η τ := by
  obtain ⟨hws_wd, hqI_qF, _, hP2⟩ := twoSlot_p1_p2_witness
  exact ⟨1, 1, 1, 1, 24, 1 / 10, 1, 1, 1, 2, 1, 1 / 2, 1 / 4, 2, 1 / 2, vec2 0 0, vec2 1 0,
    vec2 0 0, vec2 2 0, ![vec2 0 0, vec2 1 0, vec2 2 0], fun _ ↦ 1 / 4, fun _ ↦ 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, hws_wd, hqI_qF, hP2⟩

end SanityChecks

end Papers.arxiv_2011_07955
