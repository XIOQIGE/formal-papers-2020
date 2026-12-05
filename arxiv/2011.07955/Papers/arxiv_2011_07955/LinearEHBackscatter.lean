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

public import Papers.arxiv_2011_07955.Formulation

/-!
# Backscatter Coefficient Optimization and Theorem 2 for Linear Energy Harvesting

Formalization of Section III-B (`\mathcal{P}_1^{\boldsymbol{\eta}}` and
`\mathcal{P}_{1.1}^{\boldsymbol{\eta}}`), Theorem 2 (Eq. (45)), and
Appendix C (Cases I–IV) of `arXiv:2011.07955v1`
(`Main_Arxiv.tex`), proven under standard Lean axioms.

## Main declarations

- **Surrogate coefficients & SCA bound**: `varphi1`, `varphi1_nonneg`, `varphi1_pos`, `varphi2`,
  `varphi2_nonneg`, `varphi3`, `varphi4`, `varphi5Slot`, `varphi5Sum`, `tildeRuSlot`, `tildeRu`,
  `logb_two_one_add_mul_le_taylor`, `eq36_upper_bound`, `tildeRu_self`,
  `totalThroughput_eq_varphi4`, `totalUplinkData_add_eq_varphi3`.
- **Feasibility & bridges**: `IsP1EtaFeasible`, `isP1EtaFeasible_iff`, `IsP11EtaFeasible`,
  `isP11EtaFeasible_iff`, `isP11EtaFeasible_self`, `isP1EtaFeasible_of_isP11EtaFeasible`,
  `isP1Feasible_iff_isP1EtaFeasible`.
- **Lagrangian, KKT sufficiency & Appendix C**: `lagrangianF1Eta`, `lagrangianG1Eta`,
  `lagrangianH1Eta`, `lagrangianP11Eta`, `stationarityP11Eta`,
  `IsP11EtaComplementarySlackness`, `isP11EtaComplementarySlackness_iff`,
  `p11Eta_kkt_sufficient`, `appendixC_case1_contradiction`, `appendixC_case2_lambda6_eq_neg_one`,
  `appendixC_case3_conflict`, `appendixC_case4_lambda5_formula`.
- **Closed-form candidates & Theorem 2**: `backscatterRaw`, `backscatterRaw_eq_add`,
  `backscatterCandidate`, `backscatterCandidate_bounds`, `backscatterRaw_linear_cache_eq`,
  `theorem2_backscatterCandidate_isOptimal_singleSlot`,
  `theorem2_constantSlot_multiSlot_optimal`, `theorem2_p11Eta_singleSlot_optimal`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Section III-B, `\mathcal{P}_1^{\boldsymbol{\eta}}` (Eq. (35)), Eq. (36),
  and `\mathcal{P}_{1.1}^{\boldsymbol{\eta}}` (Eq. (37)): `varphi1` through
  `isP1Feasible_iff_isP1EtaFeasible`.
- KKT system (Eqs. (38)–(44)) and Appendix C (Cases I–IV):
  `lagrangianF1Eta` through `appendixC_case4_lambda5_formula`.
- Theorem 2 (Eq. (45)): `backscatterRaw` through
  `theorem2_p11Eta_singleSlot_optimal`.

## Formalization notes

- Theorem 2 (Eq. (45)) states a uniform-shift closed form
  `[(\varphi_3 - \varphi_4 + \varphi_5 \eta_u^{n,j}) / \varphi_5]_0^{\eta_{\max}}`. This closed
  form holds for `N = 1` (`theorem2_p11Eta_singleSlot_optimal`) and constant-slot `(τ, q, η^j)`
  (`theorem2_constantSlot_multiSlot_optimal`), whereas heterogeneous `N ≥ 2` slots need KKT
  water-filling (`p11Eta_kkt_sufficient`) because slot-varying slopes `varphi5Slot` yield
  distinct per-slot optimal ratios.
- Equations (40) and (42) write scalar `\eta_u^n` and aggregated slope
  `\varphi_5` across the sum; `lagrangianG1Eta` uses `φ₃ - tildeRu` matching Eq. (36).
  Appendix C Case III (`G_1 = 0 ∧ H_1 = 0`) is contradictory at a fixed point `η = η^j` when
  `\varphi_3 ≠ S` (`appendixC_case3_conflict`), whereas away from `η^j` with `S < \varphi_3`
  both constraints can saturate simultaneously and Eq. (45) remains optimal.
-/

public section

namespace Papers.arxiv_2011_07955

section BackscatterSurrogate

/-- Effective destination SNR gain coefficient per unit backscatter ratio at a UAV slot. -/
noncomputable def varphi1 (Θ Ps α H : ℝ) (q ws wd : HorizPos) : ℝ :=
  Θ * Ps / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2))

/-- Unfolding lemma for `varphi1`. -/
theorem varphi1_def (Θ Ps α H : ℝ) (q ws wd : HorizPos) :
    varphi1 Θ Ps α H q ws wd =
      Θ * Ps / ((H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) * (H ^ 2 + ‖q - wd‖ ^ 2) ^ (α / 2)) := by rfl

/-- Non-negativity of `varphi1` when `0 ≤ Θ` and `0 ≤ Ps`. -/
theorem varphi1_nonneg {Θ Ps α H : ℝ} (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps) (q ws wd : HorizPos) :
    0 ≤ varphi1 Θ Ps α H q ws wd := by
  rw [varphi1_def]
  exact div_nonneg (mul_nonneg hΘ hPs)
    (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))

/-- Strict positivity of `varphi1` when `0 < Θ`, `0 < Ps`, and `0 < H`. -/
theorem varphi1_pos {Θ Ps α H : ℝ} (hΘ : 0 < Θ) (hPs : 0 < Ps) (hH : 0 < H)
    (q ws wd : HorizPos) : 0 < varphi1 Θ Ps α H q ws wd := by
  rw [varphi1_def]
  have hds : 0 < H ^ 2 + ‖q - ws‖ ^ 2 := by positivity
  have hdd : 0 < H ^ 2 + ‖q - wd‖ ^ 2 := by positivity
  exact div_pos (mul_pos hΘ hPs)
    (mul_pos (Real.rpow_pos_of_pos hds _) (Real.rpow_pos_of_pos hdd _))

/-- Effective uplink SNR at the UAV backscatter device at a given slot position. -/
noncomputable def varphi2 (ω0 Ps α H : ℝ) (q ws : HorizPos) : ℝ :=
  ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2)

/-- Unfolding lemma for `varphi2`. -/
theorem varphi2_def (ω0 Ps α H : ℝ) (q ws : HorizPos) :
    varphi2 ω0 Ps α H q ws = ω0 * Ps / (H ^ 2 + ‖q - ws‖ ^ 2) ^ (α / 2) := by rfl

/-- Non-negativity of `varphi2` when `0 ≤ ω0` and `0 ≤ Ps`. -/
theorem varphi2_nonneg {ω0 Ps α H : ℝ} (hω0 : 0 ≤ ω0) (hPs : 0 ≤ Ps) (q ws : HorizPos) :
    0 ≤ varphi2 ω0 Ps α H q ws := by
  rw [varphi2_def]
  exact div_nonneg (mul_nonneg hω0 hPs) (Real.rpow_nonneg (by positivity) _)

/-- Total available uplink and cached data budget in the backscatter subproblem. -/
noncomputable def varphi3 {N : ℕ} (B δt σ S : ℝ) (τ φ2 : Fin N → ℝ) : ℝ :=
  B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + φ2 n) + σ * S

/-- Unfolding lemma for `varphi3`. -/
theorem varphi3_def {N : ℕ} (B δt σ S : ℝ) (τ φ2 : Fin N → ℝ) :
    varphi3 B δt σ S τ φ2 =
      B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + φ2 n) + σ * S := by rfl

/-- Total destination throughput over `N` slots parameterized by gain and backscatter vectors. -/
noncomputable def varphi4 {N : ℕ} (B δt : ℝ) (τ φ1 ηj : Fin N → ℝ) : ℝ :=
  B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + φ1 n * ηj n)

/-- Unfolding lemma for `varphi4`. -/
theorem varphi4_def {N : ℕ} (B δt : ℝ) (τ φ1 ηj : Fin N → ℝ) :
    varphi4 B δt τ φ1 ηj = B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + φ1 n * ηj n) := by rfl

/-- First-order derivative slope of the destination throughput at a single slot. -/
noncomputable def varphi5Slot (B δt τ φ1 ηj : ℝ) : ℝ :=
  B * τ * δt * φ1 / (Real.log 2 * (1 + φ1 * ηj))

/-- Unfolding lemma for `varphi5Slot`. -/
theorem varphi5Slot_def (B δt τ φ1 ηj : ℝ) :
    varphi5Slot B δt τ φ1 ηj = B * τ * δt * φ1 / (Real.log 2 * (1 + φ1 * ηj)) := by rfl

/-- Sum of per-slot first-order throughput slopes across all `N` slots. -/
noncomputable def varphi5Sum {N : ℕ} (B δt : ℝ) (τ φ1 ηj : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, varphi5Slot B δt (τ n) (φ1 n) (ηj n)

/-- Unfolding lemma for `varphi5Sum`. -/
theorem varphi5Sum_def {N : ℕ} (B δt : ℝ) (τ φ1 ηj : Fin N → ℝ) :
    varphi5Sum B δt τ φ1 ηj = ∑ n : Fin N, varphi5Slot B δt (τ n) (φ1 n) (ηj n) := by rfl

/-- First-order concave tangent surrogate for a single slot at basepoint `ηj`. -/
noncomputable def tildeRuSlot (B δt τ φ1 ηj η : ℝ) : ℝ :=
  B * τ * δt * Real.logb 2 (1 + φ1 * ηj) + varphi5Slot B δt τ φ1 ηj * (η - ηj)

/-- Unfolding lemma for `tildeRuSlot`. -/
theorem tildeRuSlot_def (B δt τ φ1 ηj η : ℝ) :
    tildeRuSlot B δt τ φ1 ηj η =
      B * τ * δt * Real.logb 2 (1 + φ1 * ηj) + varphi5Slot B δt τ φ1 ηj * (η - ηj) := by rfl

/-- Total first-order concave Taylor upper bound across all `N` slots. -/
noncomputable def tildeRu {N : ℕ} (B δt : ℝ) (τ φ1 ηj η : Fin N → ℝ) : ℝ :=
  ∑ n : Fin N, tildeRuSlot B δt (τ n) (φ1 n) (ηj n) (η n)

/-- Unfolding lemma for `tildeRu`. -/
theorem tildeRu_def {N : ℕ} (B δt : ℝ) (τ φ1 ηj η : Fin N → ℝ) :
    tildeRu B δt τ φ1 ηj η =
      ∑ n : Fin N, tildeRuSlot B δt (τ n) (φ1 n) (ηj n) (η n) := by rfl

/-- First-order concave tangent inequality for `η ↦ log₂(1 + φ₁ * η)` on `[0, ∞)`. -/
theorem logb_two_one_add_mul_le_taylor {φ1 ηj η : ℝ} (hφ1 : 0 ≤ φ1) (hηj : 0 ≤ ηj)
    (hη : 0 ≤ η) :
    Real.logb 2 (1 + φ1 * η) ≤
      Real.logb 2 (1 + φ1 * ηj) + φ1 * (η - ηj) / (Real.log 2 * (1 + φ1 * ηj)) := by
  have ha : 0 < 1 + φ1 * η := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1 hη)
  have hb : 0 < 1 + φ1 * ηj := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1 hηj)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at hlog_le
  have hdiv : (Real.log (1 + φ1 * η) - Real.log (1 + φ1 * ηj)) / Real.log 2 ≤
      ((1 + φ1 * η) / (1 + φ1 * ηj) - 1) / Real.log 2 :=
    div_le_div_of_nonneg_right hlog_le hlog2.le
  have h_eq : ((1 + φ1 * η) / (1 + φ1 * ηj) - 1) / Real.log 2 =
      φ1 * (η - ηj) / (Real.log 2 * (1 + φ1 * ηj)) := by
    field_simp [hb.ne', hlog2.ne']; ring
  rw [← Real.log_div_log, ← Real.log_div_log]
  have hsub : Real.log (1 + φ1 * η) / Real.log 2 - Real.log (1 + φ1 * ηj) / Real.log 2 =
      (Real.log (1 + φ1 * η) - Real.log (1 + φ1 * ηj)) / Real.log 2 := (sub_div _ _ _).symm
  linarith [hsub, hdiv, h_eq]

/-- Global concave upper bound showing total destination throughput is bounded by `tildeRu`. -/
theorem eq36_upper_bound {N : ℕ} {B δt : ℝ} {τ φ1 ηj η : Fin N → ℝ}
    (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hτ : ∀ n, 0 ≤ τ n) (hφ1 : ∀ n, 0 ≤ φ1 n)
    (hηj : ∀ n, 0 ≤ ηj n) (hη : ∀ n, 0 ≤ η n) :
    B * ∑ n : Fin N, τ n * δt * Real.logb 2 (1 + φ1 n * η n) ≤
      tildeRu B δt τ φ1 ηj η := by
  rw [tildeRu_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [tildeRuSlot_def, varphi5Slot_def]
  have hcoeff : 0 ≤ B * τ n * δt := mul_nonneg (mul_nonneg hB (hτ n)) hδt
  have ht := mul_le_mul_of_nonneg_left
    (logb_two_one_add_mul_le_taylor (hφ1 n) (hηj n) (hη n)) hcoeff
  linarith [show B * (τ n * δt * Real.logb 2 (1 + φ1 n * η n)) =
      (B * τ n * δt) * Real.logb 2 (1 + φ1 n * η n) by ring,
    show (B * τ n * δt) * (Real.logb 2 (1 + φ1 n * ηj n) +
        φ1 n * (η n - ηj n) / (Real.log 2 * (1 + φ1 n * ηj n))) =
      B * τ n * δt * Real.logb 2 (1 + φ1 n * ηj n) +
        B * τ n * δt * φ1 n / (Real.log 2 * (1 + φ1 n * ηj n)) * (η n - ηj n) by ring]

/-- Tightness of `tildeRu` at its basepoint `η = ηj`. -/
@[simp]
theorem tildeRu_self {N : ℕ} (B δt : ℝ) (τ φ1 ηj : Fin N → ℝ) :
    tildeRu B δt τ φ1 ηj ηj = varphi4 B δt τ φ1 ηj := by
  rw [tildeRu_def, varphi4_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [tildeRuSlot_def, sub_self, mul_zero, add_zero]; ring

/-- Bridge expressing `totalThroughput` in terms of `varphi4` and `varphi1`. -/
theorem totalThroughput_eq_varphi4 {N : ℕ} (B δt Θ Ps α H : ℝ) (ws wd : HorizPos)
    (τ η : Fin N → ℝ) (q : Fin N → HorizPos) :
    totalThroughput B δt Θ Ps α H ws wd τ η q =
      varphi4 B δt τ (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) η := by
  rw [totalThroughput_def, varphi4_def]
  refine congrArg (B * ·) (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [varphi1_def]
  have harg : Θ * Ps / ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) *
      (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)) * η n =
      Θ * η n * Ps / ((H ^ 2 + ‖q n - ws‖ ^ 2) ^ (α / 2) *
        (H ^ 2 + ‖q n - wd‖ ^ 2) ^ (α / 2)) := by ring
  rw [harg]

/-- Bridge expressing `totalUplinkData + σ * S` in terms of `varphi3` and `varphi2`. -/
theorem totalUplinkData_add_eq_varphi3 {N : ℕ} (B δt ω0 Ps α H σ S : ℝ) (ws : HorizPos)
    (τ : Fin N → ℝ) (q : Fin N → HorizPos) :
    totalUplinkData B δt ω0 Ps α H ws τ q + σ * S =
      varphi3 B δt σ S τ (fun n ↦ varphi2 ω0 Ps α H (q n) ws) := by
  rw [totalUplinkData_def, varphi3_def]
  simp_rw [varphi2_def]

end BackscatterSurrogate

section BackscatterFeasibility

/-- Feasibility predicate for the backscatter coefficient subproblem for fixed `q` and `τ`. -/
def IsP1EtaFeasible {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ η : Fin N → ℝ) : Prop :=
  IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧ IsBackscatterBoxFeasible ηmax η

/-- Characterization of `IsP1EtaFeasible`. -/
@[simp, grind =]
theorem isP1EtaFeasible_iff {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ η : Fin N → ℝ) :
    IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η ↔
      IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η q ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
        IsBackscatterBoxFeasible ηmax η := Iff.rfl

/-- Feasibility predicate for the convex SCA surrogate backscatter subproblem around `ηj`. -/
def IsP11EtaFeasible {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ ηj η : Fin N → ℝ) : Prop :=
  tildeRu B δt τ (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) ηj η ≤
      totalUplinkData B δt ω0 Ps α H ws τ q + σ * S ∧
    IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧ IsBackscatterBoxFeasible ηmax η

/-- Characterization of `IsP11EtaFeasible`. -/
@[simp, grind =]
theorem isP11EtaFeasible_iff {N : ℕ} (B δt ω0 Θ Ps α H σ S ηmax : ℝ) (ws wd : HorizPos)
    (q : Fin N → HorizPos) (τ ηj η : Fin N → ℝ) :
    IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ ηj η ↔
      tildeRu B δt τ (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) ηj η ≤
          totalUplinkData B δt ω0 Ps α H ws τ q + σ * S ∧
        IsDemandFeasible B δt Θ Ps α H S ws wd τ η q ∧
        IsBackscatterBoxFeasible ηmax η := Iff.rfl

/-- Any feasible point of the backscatter subproblem is feasible for its SCA surrogate at
itself. -/
theorem isP11EtaFeasible_self {N : ℕ} {B δt ω0 Θ Ps α H σ S ηmax : ℝ} {ws wd : HorizPos}
    {q : Fin N → HorizPos} {τ η : Fin N → ℝ}
    (h : IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η) :
    IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η η := by
  rcases (isP1EtaFeasible_iff ..).mp h with ⟨hcache, hdem, hbox⟩
  refine (isP11EtaFeasible_iff ..).mpr ⟨?_, hdem, hbox⟩
  rw [tildeRu_self, ← totalThroughput_eq_varphi4]
  exact (isCacheFeasible_iff ..).mp hcache

/-- Every feasible point of the SCA surrogate satisfies all constraints of the exact subproblem. -/
theorem isP1EtaFeasible_of_isP11EtaFeasible {N : ℕ} {B δt ω0 Θ Ps α H σ S ηmax : ℝ}
    {ws wd : HorizPos} {q : Fin N → HorizPos} {τ ηj η : Fin N → ℝ}
    (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps)
    (hτ : ∀ n, 0 ≤ τ n) (hηj : ∀ n, 0 ≤ ηj n)
    (h : IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ ηj η) :
    IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ η := by
  rcases (isP11EtaFeasible_iff ..).mp h with ⟨htilde, hdem, hbox⟩
  refine (isP1EtaFeasible_iff ..).mpr ⟨?_, hdem, hbox⟩
  rw [isCacheFeasible_iff, totalThroughput_eq_varphi4, varphi4_def]
  have hbox' := (isBackscatterBoxFeasible_iff ..).mp hbox
  have hle := eq36_upper_bound (φ1 := fun n ↦ varphi1 Θ Ps α H (q n) ws wd) hB hδt hτ
    (fun n ↦ varphi1_nonneg hΘ hPs (q n) ws wd) hηj (fun n ↦ (hbox'.2 n).1)
  exact hle.trans htilde

/-- Equivalence decomposing full linear-EH feasibility into backscatter subproblem feasibility
and trajectory, DTS, and energy constraints. -/
theorem isP1Feasible_iff_isP1EtaFeasible {N : ℕ}
    (B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
    (q : Fin (N + 1) → HorizPos) (η τ : Fin N → ℝ) :
    IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q η τ ↔
      IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ η ∧
        IsCumulativeLEHEnergyFeasible τ (activeSlotPos q) δt Pc μ Ps ω0 α H ws ∧
        IsTrajectoryFeasible q qI qF Vmax δt ∧ IsDTSBoxFeasible τ := by
  simp only [isP1Feasible_iff, isP1EtaFeasible_iff]
  tauto

end BackscatterFeasibility

section BackscatterKKT

/-- Objective functional in the Lagrangian of the SCA backscatter subproblem. -/
noncomputable def lagrangianF1Eta {N : ℕ} (B δt : ℝ) (τ φ1 η : Fin N → ℝ) : ℝ :=
  varphi4 B δt τ φ1 η

/-- Unfolding lemma for `lagrangianF1Eta`. -/
theorem lagrangianF1Eta_def {N : ℕ} (B δt : ℝ) (τ φ1 η : Fin N → ℝ) :
    lagrangianF1Eta B δt τ φ1 η = varphi4 B δt τ φ1 η := by rfl

/-- Linearized cache-conservation constraint residual in the SCA backscatter Lagrangian. -/
noncomputable def lagrangianG1Eta {N : ℕ} (B δt φ3 : ℝ) (τ φ1 ηj η : Fin N → ℝ) : ℝ :=
  φ3 - tildeRu B δt τ φ1 ηj η

/-- Unfolding lemma for `lagrangianG1Eta`. -/
theorem lagrangianG1Eta_def {N : ℕ} (B δt φ3 : ℝ) (τ φ1 ηj η : Fin N → ℝ) :
    lagrangianG1Eta B δt φ3 τ φ1 ηj η = φ3 - tildeRu B δt τ φ1 ηj η := by rfl

/-- Destination data-demand constraint residual in the SCA backscatter Lagrangian. -/
noncomputable def lagrangianH1Eta {N : ℕ} (B δt S : ℝ) (τ φ1 η : Fin N → ℝ) : ℝ :=
  varphi4 B δt τ φ1 η - S

/-- Unfolding lemma for `lagrangianH1Eta`. -/
theorem lagrangianH1Eta_def {N : ℕ} (B δt S : ℝ) (τ φ1 η : Fin N → ℝ) :
    lagrangianH1Eta B δt S τ φ1 η = varphi4 B δt τ φ1 η - S := by rfl

/-- Lagrangian function for the SCA backscatter subproblem. -/
noncomputable def lagrangianP11Eta {N : ℕ} (B δt φ3 S : ℝ) (τ φ1 ηj η : Fin N → ℝ)
    (lam5 lam6 : ℝ) : ℝ :=
  lagrangianF1Eta B δt τ φ1 η + lam5 * lagrangianG1Eta B δt φ3 τ φ1 ηj η +
    lam6 * lagrangianH1Eta B δt S τ φ1 η

/-- Unfolding lemma for `lagrangianP11Eta`. -/
theorem lagrangianP11Eta_def {N : ℕ} (B δt φ3 S : ℝ) (τ φ1 ηj η : Fin N → ℝ)
    (lam5 lam6 : ℝ) :
    lagrangianP11Eta B δt φ3 S τ φ1 ηj η lam5 lam6 =
      lagrangianF1Eta B δt τ φ1 η + lam5 * lagrangianG1Eta B δt φ3 τ φ1 ηj η +
        lam6 * lagrangianH1Eta B δt S τ φ1 η := by rfl

/-- Aggregated KKT stationarity expression of the SCA backscatter Lagrangian. -/
noncomputable def stationarityP11Eta {N : ℕ} (B δt : ℝ) (τ φ1 ηj η : Fin N → ℝ)
    (lam5 lam6 : ℝ) : ℝ :=
  varphi5Sum B δt τ φ1 η - lam5 * varphi5Sum B δt τ φ1 ηj + lam6 * varphi5Sum B δt τ φ1 η

/-- Unfolding lemma for `stationarityP11Eta`. -/
theorem stationarityP11Eta_def {N : ℕ} (B δt : ℝ) (τ φ1 ηj η : Fin N → ℝ)
    (lam5 lam6 : ℝ) :
    stationarityP11Eta B δt τ φ1 ηj η lam5 lam6 =
      varphi5Sum B δt τ φ1 η - lam5 * varphi5Sum B δt τ φ1 ηj +
        lam6 * varphi5Sum B δt τ φ1 η := by rfl

/-- Complementary slackness conditions for the dual multipliers of the SCA subproblem. -/
def IsP11EtaComplementarySlackness {N : ℕ} (B δt φ3 S : ℝ) (τ φ1 ηj η : Fin N → ℝ)
    (lam5 lam6 : ℝ) : Prop :=
  lam5 * lagrangianG1Eta B δt φ3 τ φ1 ηj η = 0 ∧
    lam6 * lagrangianH1Eta B δt S τ φ1 η = 0

/-- Characterization of `IsP11EtaComplementarySlackness`. -/
@[simp, grind =]
theorem isP11EtaComplementarySlackness_iff {N : ℕ} (B δt φ3 S : ℝ) (τ φ1 ηj η : Fin N → ℝ)
    (lam5 lam6 : ℝ) :
    IsP11EtaComplementarySlackness B δt φ3 S τ φ1 ηj η lam5 lam6 ↔
      lam5 * lagrangianG1Eta B δt φ3 τ φ1 ηj η = 0 ∧
        lam6 * lagrangianH1Eta B δt S τ φ1 η = 0 := Iff.rfl

/-- General-`N` KKT sufficiency for the convex SCA backscatter subproblem: any primal feasible
point admitting non-negative dual multipliers satisfying complementary slackness and per-slot
stationarity maximizes `varphi4` over all feasible points of the SCA surrogate. -/
theorem p11Eta_kkt_sufficient {N : ℕ} {B δt ω0 Θ Ps α H σ S ηmax : ℝ}
    {ws wd : HorizPos} {q : Fin N → HorizPos} {τ ηj ηStar : Fin N → ℝ}
    {lam5 lam6 : ℝ} {μ0 μmax : Fin N → ℝ}
    (hB : 0 ≤ B) (hδt : 0 ≤ δt) (hΘ : 0 ≤ Θ) (hPs : 0 ≤ Ps) (hτ : ∀ n, 0 ≤ τ n)
    (hStar : IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ ηj ηStar)
    (hlam5 : 0 ≤ lam5) (hlam6 : 0 ≤ lam6) (hμ0 : ∀ n, 0 ≤ μ0 n) (hμmax : ∀ n, 0 ≤ μmax n)
    (hcs : IsP11EtaComplementarySlackness B δt
      (totalUplinkData B δt ω0 Ps α H ws τ q + σ * S) S τ
      (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) ηj ηStar lam5 lam6)
    (hcs0 : ∀ n, μ0 n * ηStar n = 0)
    (hcsMax : ∀ n, μmax n * (ηmax - ηStar n) = 0)
    (hstat : ∀ n,
      let φ1 := fun k ↦ varphi1 Θ Ps α H (q k) ws wd
      varphi5Slot B δt (τ n) (φ1 n) (ηStar n) -
        lam5 * varphi5Slot B δt (τ n) (φ1 n) (ηj n) +
        lam6 * varphi5Slot B δt (τ n) (φ1 n) (ηStar n) + μ0 n - μmax n = 0) :
    ∀ η : Fin N → ℝ, IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd q τ ηj η →
      varphi4 B δt τ (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) η ≤
        varphi4 B δt τ (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) ηStar := by
  intro η hη
  rcases (isP11EtaFeasible_iff ..).mp hStar with ⟨_, _, hStarBox⟩
  rcases (isP11EtaFeasible_iff ..).mp hη with ⟨hηTilde, hηDem, hηBox⟩
  have hStarBox' := (isBackscatterBoxFeasible_iff ..).mp hStarBox
  have hηBox' := (isBackscatterBoxFeasible_iff ..).mp hηBox
  let φ1 := fun n ↦ varphi1 Θ Ps α H (q n) ws wd
  let φ3 := totalUplinkData B δt ω0 Ps α H ws τ q + σ * S
  have hL_η : varphi4 B δt τ φ1 η ≤ lagrangianP11Eta B δt φ3 S τ φ1 ηj η lam5 lam6 := by
    rw [lagrangianP11Eta_def, lagrangianF1Eta_def, lagrangianG1Eta_def, lagrangianH1Eta_def]
    have hdem := (isDemandFeasible_iff ..).mp hηDem
    rw [totalThroughput_eq_varphi4] at hdem
    linarith [mul_nonneg hlam5 (sub_nonneg.mpr hηTilde), mul_nonneg hlam6 (sub_nonneg.mpr hdem)]
  have hL_Star :
      lagrangianP11Eta B δt φ3 S τ φ1 ηj ηStar lam5 lam6 = varphi4 B δt τ φ1 ηStar := by
    rw [lagrangianP11Eta_def, lagrangianF1Eta_def]
    rw [isP11EtaComplementarySlackness_iff] at hcs
    linarith [hcs.1, hcs.2]
  have h_taylor :
      (1 + lam6) * (varphi4 B δt τ φ1 η - varphi4 B δt τ φ1 ηStar) ≤
        ∑ n : Fin N, (1 + lam6) * varphi5Slot B δt (τ n) (φ1 n) (ηStar n) * (η n - ηStar n) := by
    rw [varphi4_def, varphi4_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [varphi5Slot_def]
    have hcoeff : 0 ≤ (1 + lam6) * (B * τ n * δt) :=
      mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hB (hτ n)) hδt)
    have ht := mul_le_mul_of_nonneg_left (logb_two_one_add_mul_le_taylor
      (varphi1_nonneg (α := α) (H := H) hΘ hPs (q n) ws wd)
      (hStarBox'.2 n).1 (hηBox'.2 n).1) hcoeff
    linarith [show (1 + lam6) * (B * (τ n * δt * Real.logb 2 (1 + φ1 n * η n)) -
        B * (τ n * δt * Real.logb 2 (1 + φ1 n * ηStar n))) =
      ((1 + lam6) * (B * τ n * δt)) *
        (Real.logb 2 (1 + φ1 n * η n) - Real.logb 2 (1 + φ1 n * ηStar n)) by ring,
      show ((1 + lam6) * (B * τ n * δt)) *
          (φ1 n * (η n - ηStar n) / (Real.log 2 * (1 + φ1 n * ηStar n))) =
        (1 + lam6) * (B * τ n * δt * φ1 n / (Real.log 2 * (1 + φ1 n * ηStar n))) *
          (η n - ηStar n) by ring]
  have h_tilde_diff :
      lam5 * (tildeRu B δt τ φ1 ηj ηStar - tildeRu B δt τ φ1 ηj η) =
        ∑ n : Fin N, (-lam5 * varphi5Slot B δt (τ n) (φ1 n) (ηj n)) * (η n - ηStar n) := by
    rw [tildeRu_def, tildeRu_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [tildeRuSlot_def, tildeRuSlot_def]; ring
  have h_box_le : ∑ n : Fin N, (μmax n - μ0 n) * (η n - ηStar n) ≤ 0 := by
    refine Finset.sum_nonpos fun n _ ↦ ?_
    have h1 : 0 ≤ μ0 n * η n := mul_nonneg (hμ0 n) (hηBox'.2 n).1
    have h2 : 0 ≤ μmax n * (ηmax - η n) :=
      mul_nonneg (hμmax n) (sub_nonneg.mpr (hηBox'.2 n).2)
    linarith [hcs0 n, hcsMax n, show (μmax n - μ0 n) * (η n - ηStar n) =
      -(μ0 n * η n) + μ0 n * ηStar n - μmax n * (ηmax - η n) +
        μmax n * (ηmax - ηStar n) by ring]
  have hL_diff :
      lagrangianP11Eta B δt φ3 S τ φ1 ηj η lam5 lam6 -
        lagrangianP11Eta B δt φ3 S τ φ1 ηj ηStar lam5 lam6 ≤ 0 := by
    rw [lagrangianP11Eta_def, lagrangianP11Eta_def, lagrangianF1Eta_def, lagrangianF1Eta_def,
      lagrangianG1Eta_def, lagrangianG1Eta_def, lagrangianH1Eta_def, lagrangianH1Eta_def]
    have h_rew :
        (varphi4 B δt τ φ1 η + lam5 * (φ3 - tildeRu B δt τ φ1 ηj η) +
            lam6 * (varphi4 B δt τ φ1 η - S)) -
          (varphi4 B δt τ φ1 ηStar + lam5 * (φ3 - tildeRu B δt τ φ1 ηj ηStar) +
            lam6 * (varphi4 B δt τ φ1 ηStar - S)) =
          (1 + lam6) * (varphi4 B δt τ φ1 η - varphi4 B δt τ φ1 ηStar) +
            lam5 * (tildeRu B δt τ φ1 ηj ηStar - tildeRu B δt τ φ1 ηj η) := by ring
    have h_stat_sum :
        (∑ n : Fin N, (1 + lam6) * varphi5Slot B δt (τ n) (φ1 n) (ηStar n) * (η n - ηStar n)) +
          ∑ n : Fin N, (-lam5 * varphi5Slot B δt (τ n) (φ1 n) (ηj n)) * (η n - ηStar n) =
        ∑ n : Fin N, (μmax n - μ0 n) * (η n - ηStar n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hs := hstat n
      dsimp only [φ1] at hs ⊢
      have hcoeff_eq :
          (1 + lam6) * varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (ηStar n) +
              -lam5 * varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (ηj n) =
            μmax n - μ0 n := by linarith
      calc
        (1 + lam6) * varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (ηStar n) *
            (η n - ηStar n) +
          -lam5 * varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (ηj n) *
            (η n - ηStar n)
            = ((1 + lam6) * varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (ηStar n) +
                -lam5 * varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (ηj n)) *
              (η n - ηStar n) := by ring
        _ = (μmax n - μ0 n) * (η n - ηStar n) := by rw [hcoeff_eq]
    linarith [h_rew, h_taylor, h_tilde_diff, h_stat_sum, h_box_le]
  linarith [hL_η, hL_Star, hL_diff]

/-- Dual-zero KKT stationarity contradiction when physical parameters and at least one slot are
strictly positive. -/
theorem appendixC_case1_contradiction {N : ℕ} {B δt Θ Ps α H lam5 lam6 : ℝ}
    {ws wd : HorizPos} {q : Fin N → HorizPos} {τ ηj η : Fin N → ℝ}
    (hB : 0 < B) (hδt : 0 < δt) (hΘ : 0 < Θ) (hPs : 0 < Ps) (hH : 0 < H)
    (hτ_nn : ∀ n, 0 ≤ τ n) (hτ_pos : ∃ n, 0 < τ n) (hη_nn : ∀ n, 0 ≤ η n)
    (h5 : lam5 = 0) (h6 : lam6 = 0)
    (hstat : stationarityP11Eta B δt τ (fun n ↦ varphi1 Θ Ps α H (q n) ws wd) ηj η
      lam5 lam6 = 0) : False := by
  rw [stationarityP11Eta_def, h5, h6, zero_mul, zero_mul, sub_zero, add_zero, varphi5Sum_def]
    at hstat
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm_nn : ∀ n : Fin N,
      0 ≤ varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (η n) := fun n ↦ by
    rw [varphi5Slot_def]
    have hφ1 := varphi1_pos (α := α) hΘ hPs hH (q n) ws wd
    have hden : 0 ≤ Real.log 2 * (1 + varphi1 Θ Ps α H (q n) ws wd * η n) :=
      mul_nonneg hlog2.le (add_nonneg zero_le_one (mul_nonneg hφ1.le (hη_nn n)))
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB.le (hτ_nn n)) hδt.le) hφ1.le) hden
  obtain ⟨n0, hn0⟩ := hτ_pos
  have hslot_pos :
      0 < varphi5Slot B δt (τ n0) (varphi1 Θ Ps α H (q n0) ws wd) (η n0) := by
    rw [varphi5Slot_def]
    have hφ1 := varphi1_pos (α := α) hΘ hPs hH (q n0) ws wd
    have hden : 0 < Real.log 2 * (1 + varphi1 Θ Ps α H (q n0) ws wd * η n0) :=
      mul_pos hlog2 (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1.le (hη_nn n0)))
    exact div_pos (mul_pos (mul_pos (mul_pos hB hn0) hδt) hφ1) hden
  have hsum_pos :
      0 < ∑ n : Fin N, varphi5Slot B δt (τ n) (varphi1 Θ Ps α H (q n) ws wd) (η n) :=
    Finset.sum_pos' (fun n _ ↦ hterm_nn n) ⟨n0, Finset.mem_univ n0, hslot_pos⟩
  linarith

/-- When `lam5 = 0` and the slope sum is nonzero, KKT stationarity forces `lam6 = -1`. -/
theorem appendixC_case2_lambda6_eq_neg_one {N : ℕ} {B δt : ℝ} {τ φ1 ηj η : Fin N → ℝ}
    {lam5 lam6 : ℝ} (h5 : lam5 = 0)
    (hstat : stationarityP11Eta B δt τ φ1 ηj η lam5 lam6 = 0)
    (hne : varphi5Sum B δt τ φ1 η ≠ 0) : lam6 = -1 := by
  rw [stationarityP11Eta_def, h5, zero_mul, sub_zero] at hstat
  have hmul : (1 + lam6) * varphi5Sum B δt τ φ1 η = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · linarith
  · exact absurd h hne

/-- At a fixed point `η = ηj`, simultaneous saturation `G₁ = 0` and `H₁ = 0` is impossible
whenever `φ₃ ≠ S`. -/
theorem appendixC_case3_conflict {N : ℕ} {B δt φ3 S : ℝ} {τ φ1 ηj η : Fin N → ℝ}
    (hη : η = ηj) (hne : φ3 ≠ S)
    (hG : lagrangianG1Eta B δt φ3 τ φ1 ηj η = 0)
    (hH : lagrangianH1Eta B δt S τ φ1 η = 0) : False := by
  rw [lagrangianG1Eta_def, hη, tildeRu_self] at hG
  rw [lagrangianH1Eta_def, hη] at hH
  exact hne (by linarith)

/-- When `lam6 = 0` and `varphi5Sum` at `ηj` is nonzero, KKT stationarity yields `lam5`. -/
theorem appendixC_case4_lambda5_formula {N : ℕ} {B δt : ℝ} {τ φ1 ηj η : Fin N → ℝ}
    {lam5 lam6 : ℝ} (h6 : lam6 = 0)
    (hstat : stationarityP11Eta B δt τ φ1 ηj η lam5 lam6 = 0)
    (hne : varphi5Sum B δt τ φ1 ηj ≠ 0) :
    lam5 = varphi5Sum B δt τ φ1 η / varphi5Sum B δt τ φ1 ηj := by
  rw [stationarityP11Eta_def, h6, zero_mul, add_zero] at hstat
  rw [eq_div_iff hne]
  linarith

end BackscatterKKT

section Theorem2ClosedForm

/-- Unclipped closed-form SCA backscatter ratio `(φ₃ - φ₄ + φ₅ * ηj) / φ₅`. -/
noncomputable def backscatterRaw (φ3 φ4 φ5 ηj : ℝ) : ℝ := (φ3 - φ4 + φ5 * ηj) / φ5

/-- Unfolding lemma for `backscatterRaw`. -/
theorem backscatterRaw_def (φ3 φ4 φ5 ηj : ℝ) :
    backscatterRaw φ3 φ4 φ5 ηj = (φ3 - φ4 + φ5 * ηj) / φ5 := by rfl

/-- Offset representation `ηj + (φ₃ - φ₄) / φ₅` of `backscatterRaw` when `φ₅ ≠ 0`. -/
theorem backscatterRaw_eq_add {φ3 φ4 φ5 ηj : ℝ} (hφ5 : φ5 ≠ 0) :
    backscatterRaw φ3 φ4 φ5 ηj = ηj + (φ3 - φ4) / φ5 := by
  rw [backscatterRaw_def]; field_simp [hφ5]; ring

/-- Clipped closed-form SCA backscatter candidate `[(φ₃ - φ₄ + φ₅ * ηj) / φ₅]_0^{ηmax}`. -/
noncomputable def backscatterCandidate (ηmax φ3 φ4 φ5 ηj : ℝ) : ℝ :=
  clipInterval 0 ηmax (backscatterRaw φ3 φ4 φ5 ηj)

/-- Unfolding lemma for `backscatterCandidate`. -/
theorem backscatterCandidate_def (ηmax φ3 φ4 φ5 ηj : ℝ) :
    backscatterCandidate ηmax φ3 φ4 φ5 ηj =
      clipInterval 0 ηmax (backscatterRaw φ3 φ4 φ5 ηj) := by rfl

/-- The clipped backscatter candidate lies in `[0, ηmax]` whenever `0 ≤ ηmax`. -/
theorem backscatterCandidate_bounds {ηmax : ℝ} (hηmax : 0 ≤ ηmax) (φ3 φ4 φ5 ηj : ℝ) :
    0 ≤ backscatterCandidate ηmax φ3 φ4 φ5 ηj ∧
      backscatterCandidate ηmax φ3 φ4 φ5 ηj ≤ ηmax :=
  ⟨le_clipInterval_left 0 ηmax _, clipInterval_le_right hηmax _⟩

/-- Evaluating `tildeRu` at the unclipped shift saturates the cache budget `φ₃`. -/
theorem backscatterRaw_linear_cache_eq {N : ℕ} {B δt φ3 : ℝ} {τ φ1 ηj : Fin N → ℝ}
    (hφ5 : varphi5Sum B δt τ φ1 ηj ≠ 0) :
    let φ4 := varphi4 B δt τ φ1 ηj
    let φ5 := varphi5Sum B δt τ φ1 ηj
    tildeRu B δt τ φ1 ηj (fun n ↦ backscatterRaw φ3 φ4 φ5 (ηj n)) = φ3 := by
  intro φ4 φ5
  rw [tildeRu_def]
  have hterm : ∀ n : Fin N,
      tildeRuSlot B δt (τ n) (φ1 n) (ηj n) (backscatterRaw φ3 φ4 φ5 (ηj n)) =
        B * τ n * δt * Real.logb 2 (1 + φ1 n * ηj n) +
          varphi5Slot B δt (τ n) (φ1 n) (ηj n) * ((φ3 - φ4) / φ5) := fun n ↦ by
    rw [tildeRuSlot_def, backscatterRaw_eq_add hφ5]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hsum1 : ∑ n : Fin N, B * τ n * δt * Real.logb 2 (1 + φ1 n * ηj n) = φ4 := by
    dsimp [φ4]; rw [varphi4_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hsum2 : ∑ n : Fin N, varphi5Slot B δt (τ n) (φ1 n) (ηj n) = φ5 := rfl
  rw [hsum1, hsum2, mul_div_cancel₀ _ hφ5]; ring

/-- Single-slot scalar optimality of `backscatterCandidate` for the SCA subproblem. -/
theorem theorem2_backscatterCandidate_isOptimal_singleSlot {B δt ηmax φ3 : ℝ}
    {τ φ1 ηj : Fin 1 → ℝ} (hB : 0 < B) (hτ : 0 < τ 0) (hδt : 0 < δt) (hφ1 : 0 < φ1 0)
    (hηj : 0 ≤ ηj 0 ∧ ηj 0 ≤ ηmax) (hφ34 : varphi4 B δt τ φ1 ηj ≤ φ3) :
    let φ4 := varphi4 B δt τ φ1 ηj
    let φ5 := varphi5Sum B δt τ φ1 ηj
    let ηStar := backscatterCandidate ηmax φ3 φ4 φ5 (ηj 0)
    (0 ≤ ηStar ∧ ηStar ≤ ηmax) ∧
      tildeRu B δt τ φ1 ηj (fun _ ↦ ηStar) ≤ φ3 ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ ηmax → tildeRu B δt τ φ1 ηj (fun _ ↦ η) ≤ φ3 →
        B * τ 0 * δt * Real.logb 2 (1 + φ1 0 * η) ≤
          B * τ 0 * δt * Real.logb 2 (1 + φ1 0 * ηStar) := by
  intro φ4 φ5 ηStar
  have hηmax : 0 ≤ ηmax := hηj.1.trans hηj.2
  have hden : 0 < Real.log 2 * (1 + φ1 0 * ηj 0) :=
    mul_pos (Real.log_pos one_lt_two)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1.le hηj.1))
  have hφ5_pos : 0 < φ5 := by
    dsimp [φ5]; rw [varphi5Sum_def, Fin.sum_univ_one, varphi5Slot_def]
    exact div_pos (mul_pos (mul_pos (mul_pos hB hτ) hδt) hφ1) hden
  have htilde_eq : ∀ η' : ℝ, tildeRu B δt τ φ1 ηj (fun _ ↦ η') = φ4 + φ5 * (η' - ηj 0) := by
    intro η'; rw [tildeRu_def, Fin.sum_univ_one, tildeRuSlot_def]
    dsimp [φ4, φ5]; rw [varphi4_def, Fin.sum_univ_one, varphi5Sum_def, Fin.sum_univ_one]; ring
  have hraw_ge : 0 ≤ backscatterRaw φ3 φ4 φ5 (ηj 0) := by
    rw [backscatterRaw_eq_add hφ5_pos.ne']
    exact add_nonneg hηj.1 (div_nonneg (sub_nonneg.mpr hφ34) hφ5_pos.le)
  have hStar_tilde : tildeRu B δt τ φ1 ηj (fun _ ↦ ηStar) ≤ φ3 := by
    rw [htilde_eq]
    have hStar_le_raw : ηStar ≤ backscatterRaw φ3 φ4 φ5 (ηj 0) := by
      dsimp [ηStar]; rw [backscatterCandidate_def]; exact clipInterval_le_self ηmax hraw_ge
    have hdiff : ηStar - ηj 0 ≤ (φ3 - φ4) / φ5 := by
      linarith [hStar_le_raw, backscatterRaw_eq_add (φ3 := φ3) (φ4 := φ4) (ηj := ηj 0)
        hφ5_pos.ne']
    calc φ4 + φ5 * (ηStar - ηj 0) ≤ φ4 + φ5 * ((φ3 - φ4) / φ5) := by gcongr
      _ = φ3 := by rw [mul_div_cancel₀ _ hφ5_pos.ne']; ring
  refine ⟨backscatterCandidate_bounds hηmax φ3 φ4 φ5 (ηj 0), hStar_tilde, fun η hη0 hηmax' hηt ↦ ?_⟩
  rw [htilde_eq] at hηt
  have hη_le_raw : η ≤ backscatterRaw φ3 φ4 φ5 (ηj 0) := by
    rw [backscatterRaw_eq_add hφ5_pos.ne', ← sub_le_iff_le_add', le_div_iff₀' hφ5_pos]; linarith
  have hη_le_Star : η ≤ ηStar := by
    dsimp [ηStar]; rw [backscatterCandidate_def]; exact le_clipInterval 0 hηmax' hη_le_raw
  have hlog_le : Real.logb 2 (1 + φ1 0 * η) ≤ Real.logb 2 (1 + φ1 0 * ηStar) :=
    Real.logb_le_logb_of_le one_lt_two
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1.le hη0)) (by gcongr)
  exact mul_le_mul_of_nonneg_left hlog_le (mul_pos (mul_pos hB hτ) hδt).le

/-- Multi-slot (`0 < N`) optimality of the closed-form uniform backscatter candidate on
`IsP11EtaFeasible` and `totalThroughput` when `(τ, activeSlotPos q, ηj)` are constant across
slots. -/
theorem theorem2_constantSlot_multiSlot_optimal
    {N : ℕ} (hN : 0 < N) {B δt ω0 Θ Ps α H σ S ηmax τ0 ηj0 : ℝ}
    {ws wd q0 : HorizPos} {q : Fin (N + 1) → HorizPos} {τ ηj : Fin N → ℝ}
    (hB : 0 < B) (hδt : 0 < δt) (hΘ : 0 < Θ) (hPs : 0 < Ps) (hH : 0 < H)
    (hτ0 : 0 < τ0) (hτ : ∀ n, τ n = τ0)
    (hq : ∀ n, activeSlotPos q n = q0)
    (hηj0 : 0 ≤ ηj0) (hηj : ∀ n, ηj n = ηj0)
    (hFeasExists : ∃ η0 : Fin N → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η0) :
    let φ1 := fun n ↦ varphi1 Θ Ps α H (activeSlotPos q n) ws wd
    let φ3 := totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos q) + σ * S
    let φ4 := varphi4 B δt τ φ1 ηj
    let φ5 := varphi5Sum B δt τ φ1 ηj
    let ηStar : Fin N → ℝ := fun _ ↦ backscatterCandidate ηmax φ3 φ4 φ5 ηj0
    IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηStar ∧
      ∀ η : Fin N → ℝ,
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η →
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
          totalThroughput B δt Θ Ps α H ws wd τ ηStar (activeSlotPos q) := by
  intro φ1 φ3 φ4 φ5 ηStar
  let φ1_0 := varphi1 Θ Ps α H q0 ws wd
  let φ5_0 := varphi5Slot B δt τ0 φ1_0 ηj0
  have hφ1_eq : ∀ n, φ1 n = φ1_0 := fun n ↦ by simp only [φ1, φ1_0, hq n]
  have hφ1_0 : 0 < φ1_0 := varphi1_pos hΘ hPs hH q0 ws wd
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hφ5_0_pos : 0 < φ5_0 := by
    dsimp [φ5_0]; rw [varphi5Slot_def]
    have hden : 0 < Real.log 2 * (1 + φ1_0 * ηj0) :=
      mul_pos (Real.log_pos one_lt_two)
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1_0.le hηj0))
    exact div_pos (mul_pos (mul_pos (mul_pos hB hτ0) hδt) hφ1_0) hden
  have hφ5_eq : φ5 = (N : ℝ) * φ5_0 := by
    dsimp [φ5]; rw [varphi5Sum_def]
    have hconst : ∀ n : Fin N, varphi5Slot B δt (τ n) (φ1 n) (ηj n) = φ5_0 := fun n ↦ by
      rw [hτ n, hφ1_eq n, hηj n]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hφ5_pos : 0 < φ5 := by rw [hφ5_eq]; exact mul_pos hN_pos hφ5_0_pos
  have htilde_const : ∀ f : Fin N → ℝ,
      tildeRu B δt τ φ1 ηj f = φ4 + φ5 * ((∑ n : Fin N, f n) / N - ηj0) := by
    intro f; rw [tildeRu_def]
    have hslot : ∀ n : Fin N, tildeRuSlot B δt (τ n) (φ1 n) (ηj n) (f n) =
        B * τ0 * δt * Real.logb 2 (1 + φ1_0 * ηj0) + φ5_0 * (f n - ηj0) := fun n ↦ by
      rw [tildeRuSlot_def, hτ n, hφ1_eq n, hηj n]
    simp_rw [hslot, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hφ4_eq : (N : ℝ) * (B * τ0 * δt * Real.logb 2 (1 + φ1_0 * ηj0)) = φ4 := by
      dsimp [φ4]; rw [varphi4_def]
      have hterm : ∀ n : Fin N, τ n * δt * Real.logb 2 (1 + φ1 n * ηj n) =
          τ0 * δt * Real.logb 2 (1 + φ1_0 * ηj0) := fun n ↦ by rw [hτ n, hφ1_eq n, hηj n]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [← hφ4_eq, hφ5_eq]; field_simp [hN_pos.ne']
  have hobj_eq : ∀ f : Fin N → ℝ,
      totalThroughput B δt Θ Ps α H ws wd τ f (activeSlotPos q) =
        B * τ0 * δt * ∑ n : Fin N, Real.logb 2 (1 + φ1_0 * f n) := by
    intro f; rw [totalThroughput_eq_varphi4, varphi4_def]
    have hterm : ∀ n : Fin N, τ n * δt * Real.logb 2 (1 + φ1 n * f n) =
        (τ0 * δt) * Real.logb 2 (1 + φ1_0 * f n) := fun n ↦ by
      rw [hτ n, hφ1_eq n, mul_assoc]
    rw [Finset.sum_congr rfl (fun n _ ↦ hterm n), ← Finset.mul_sum]; ring
  let ηStarVal := backscatterCandidate ηmax φ3 φ4 φ5 ηj0
  have hopt : ∀ η : Fin N → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η →
      (0 ≤ (∑ n : Fin N, η n) / N ∧
          (∑ n : Fin N, η n) / N ≤ backscatterRaw φ3 φ4 φ5 ηj0) ∧
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
          totalThroughput B δt Θ Ps α H ws wd τ ηStar (activeSlotPos q) := by
    intro η hη
    rcases (isP11EtaFeasible_iff ..).mp hη with ⟨hηTilde, _, hηBox⟩
    have hηBox' := (isBackscatterBoxFeasible_iff ..).mp hηBox
    let ηBar := (∑ n : Fin N, η n) / N
    have hηBar_nn : 0 ≤ ηBar :=
      div_nonneg (Finset.sum_nonneg fun n _ ↦ (hηBox'.2 n).1) hN_pos.le
    have hηBar_le_max : ηBar ≤ ηmax := by
      rw [div_le_iff₀ hN_pos]
      have hsum : ∑ n : Fin N, η n ≤ ∑ _ : Fin N, ηmax :=
        Finset.sum_le_sum fun n _ ↦ (hηBox'.2 n).2
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
        using hsum
    have hηBar_le_raw : ηBar ≤ backscatterRaw φ3 φ4 φ5 ηj0 := by
      rw [htilde_const] at hηTilde
      rw [backscatterRaw_eq_add hφ5_pos.ne', ← sub_le_iff_le_add', le_div_iff₀' hφ5_pos]; linarith
    have hηBar_le_Star : ηBar ≤ ηStarVal := by
      dsimp [ηStarVal]; rw [backscatterCandidate_def]
      exact le_clipInterval 0 hηBar_le_max hηBar_le_raw
    have h_sum_taylor :
        ∑ n : Fin N, Real.logb 2 (1 + φ1_0 * η n) ≤
          (N : ℝ) * Real.logb 2 (1 + φ1_0 * ηBar) := by
      have hterm : ∀ n : Fin N, Real.logb 2 (1 + φ1_0 * η n) ≤
          Real.logb 2 (1 + φ1_0 * ηBar) +
            φ1_0 / (Real.log 2 * (1 + φ1_0 * ηBar)) * (η n - ηBar) := fun n ↦ by
        have ht := logb_two_one_add_mul_le_taylor hφ1_0.le hηBar_nn (hηBox'.2 n).1
        linarith [show φ1_0 * (η n - ηBar) / (Real.log 2 * (1 + φ1_0 * ηBar)) =
          φ1_0 / (Real.log 2 * (1 + φ1_0 * ηBar)) * (η n - ηBar) by ring]
      have hzero : ∑ n : Fin N, (η n - ηBar) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        dsimp [ηBar]; rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
      calc ∑ n : Fin N, Real.logb 2 (1 + φ1_0 * η n)
          ≤ ∑ n : Fin N, (Real.logb 2 (1 + φ1_0 * ηBar) +
              φ1_0 / (Real.log 2 * (1 + φ1_0 * ηBar)) * (η n - ηBar)) :=
            Finset.sum_le_sum fun n _ ↦ hterm n
        _ = (N : ℝ) * Real.logb 2 (1 + φ1_0 * ηBar) +
              φ1_0 / (Real.log 2 * (1 + φ1_0 * ηBar)) * ∑ n : Fin N, (η n - ηBar) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
        _ = (N : ℝ) * Real.logb 2 (1 + φ1_0 * ηBar) := by rw [hzero, mul_zero, add_zero]
    have hlog_le : Real.logb 2 (1 + φ1_0 * ηBar) ≤ Real.logb 2 (1 + φ1_0 * ηStarVal) :=
      Real.logb_le_logb_of_le one_lt_two
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hφ1_0.le hηBar_nn)) (by gcongr)
    refine ⟨⟨hηBar_nn, hηBar_le_raw⟩, ?_⟩
    rw [hobj_eq, hobj_eq]
    have hStar_sum : ∑ _ : Fin N, Real.logb 2 (1 + φ1_0 * ηStarVal) =
        (N : ℝ) * Real.logb 2 (1 + φ1_0 * ηStarVal) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_le : ∑ n : Fin N, Real.logb 2 (1 + φ1_0 * η n) ≤
        ∑ _ : Fin N, Real.logb 2 (1 + φ1_0 * ηStarVal) := by
      rw [hStar_sum]; exact h_sum_taylor.trans (mul_le_mul_of_nonneg_left hlog_le hN_pos.le)
    exact mul_le_mul_of_nonneg_left hsum_le (mul_pos (mul_pos hB hτ0) hδt).le
  obtain ⟨η0, hη0⟩ := hFeasExists
  obtain ⟨⟨h0_nn, h0_raw⟩, h0_opt⟩ := hopt η0 hη0
  rcases (isP11EtaFeasible_iff ..).mp hη0 with ⟨_, hη0Dem, hη0Box⟩
  have hη0Box' := (isBackscatterBoxFeasible_iff ..).mp hη0Box
  have hraw_nn : 0 ≤ backscatterRaw φ3 φ4 φ5 ηj0 := h0_nn.trans h0_raw
  have hbox_Star : IsBackscatterBoxFeasible ηmax ηStar :=
    (isBackscatterBoxFeasible_iff ..).mpr
      ⟨hη0Box'.1, fun _ ↦ backscatterCandidate_bounds hη0Box'.1.1.le φ3 φ4 φ5 ηj0⟩
  have hdem_Star : IsDemandFeasible B δt Θ Ps α H S ws wd τ ηStar (activeSlotPos q) := by
    rw [isDemandFeasible_iff]; exact ((isDemandFeasible_iff ..).mp hη0Dem).trans h0_opt
  have htilde_Star : tildeRu B δt τ φ1 ηj ηStar ≤ φ3 := by
    rw [htilde_const]
    have hsum_Star : (∑ _ : Fin N, ηStarVal) / N = ηStarVal := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hN_pos.ne']
    have hStar_le_raw : ηStarVal ≤ backscatterRaw φ3 φ4 φ5 ηj0 := by
      dsimp [ηStarVal]; rw [backscatterCandidate_def]; exact clipInterval_le_self ηmax hraw_nn
    have hdiff : ηStarVal - ηj0 ≤ (φ3 - φ4) / φ5 := by
      linarith [hStar_le_raw, backscatterRaw_eq_add (φ3 := φ3) (φ4 := φ4) (ηj := ηj0)
        hφ5_pos.ne']
    change φ4 + φ5 * ((∑ _ : Fin N, ηStarVal) / N - ηj0) ≤ φ3
    rw [hsum_Star]
    calc φ4 + φ5 * (ηStarVal - ηj0) ≤ φ4 + φ5 * ((φ3 - φ4) / φ5) := by gcongr
      _ = φ3 := by rw [mul_div_cancel₀ _ hφ5_pos.ne']; ring
  exact ⟨(isP11EtaFeasible_iff ..).mpr ⟨htilde_Star, hdem_Star, hbox_Star⟩,
    fun η hη ↦ (hopt η hη).2⟩

/-- Single-slot (`N = 1`) optimality of the closed-form backscatter candidate directly on
`IsP11EtaFeasible` and `totalThroughput`. -/
theorem theorem2_p11Eta_singleSlot_optimal
    {B δt ω0 Θ Ps α H σ S ηmax : ℝ} {ws wd : HorizPos}
    {q : Fin 2 → HorizPos} {τ ηj : Fin 1 → ℝ}
    (hB : 0 < B) (hδt : 0 < δt) (hΘ : 0 < Θ) (hPs : 0 < Ps) (hH : 0 < H)
    (hτ : 0 < τ 0) (hηj : 0 ≤ ηj 0)
    (hFeasExists : ∃ η0 : Fin 1 → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η0) :
    let φ1 := fun n ↦ varphi1 Θ Ps α H (activeSlotPos q n) ws wd
    let φ3 := totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos q) + σ * S
    let φ4 := varphi4 B δt τ φ1 ηj
    let φ5 := varphi5Sum B δt τ φ1 ηj
    let ηStar : Fin 1 → ℝ := fun _ ↦ backscatterCandidate ηmax φ3 φ4 φ5 (ηj 0)
    IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηStar ∧
      ∀ η : Fin 1 → ℝ,
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj η →
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos q) ≤
          totalThroughput B δt Θ Ps α H ws wd τ ηStar (activeSlotPos q) :=
  theorem2_constantSlot_multiSlot_optimal (N := 1) one_pos hB hδt hΘ hPs hH hτ
    (fun n ↦ by rw [Fin.eq_zero n]) (fun n ↦ by rw [Fin.eq_zero n]) hηj
    (fun n ↦ by rw [Fin.eq_zero n]) hFeasExists

end Theorem2ClosedForm

end Papers.arxiv_2011_07955
