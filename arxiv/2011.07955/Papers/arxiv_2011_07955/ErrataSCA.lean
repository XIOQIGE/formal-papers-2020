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

public import Papers.arxiv_2011_07955.LinearEHTrajectory

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Errata Counterexamples for Theorem 2, Appendix C Case III, Trajectory SCA, and Proposition 1

Formal counterexamples documenting Formalization Notes Items 3–4 of `arXiv:2011.07955v1`
(`Main_Arxiv.tex`), proved under standard Lean axioms.

## Main declarations

- **Theorem 2 heterogeneous two-slot counterexample**:
  `erratum2_theorem2_uniform_shift_suboptimal_two_slots`.
- **Appendix C Case III consistency witness**:
  `erratum2_appendixC_case3_consistent`.
- **`\mathcal{P}_{1.2}^{\mathbf{q}}` cache-infeasibility counterexample**:
  `erratum3_p12q_violates_cache_feasibility`.
- **Proposition 1 counterexamples under `∀ j, IsCacheFeasible`**:
  `erratum_prop1_fixed_point_not_locally_optimal`, `erratum_prop1_iterates_fail_to_converge`.

## Source correspondence

Anchored to `Main_Arxiv.tex` (`arXiv:2011.07955v1`):
- Theorem 2 (Eq. (45), lines 477–487):
  `erratum2_theorem2_uniform_shift_suboptimal_two_slots`.
- Appendix C Case III (lines 1020–1022):
  `erratum2_appendixC_case3_consistent`.
- Section III-C (`\mathcal{P}_{1.2}^{\mathbf{q}}`, Eq. (53), Eq. (53c),
  lines 551–559) & Proposition 1 (lines 589–611):
  `erratum3_p12q_violates_cache_feasibility`, `erratum_prop1_fixed_point_not_locally_optimal`,
  `erratum_prop1_iterates_fail_to_converge`.

## Formalization notes

1. Theorem 2 (Eq. (45)) states a uniform-shift closed form
   `[(\varphi_3 - \varphi_4 + \varphi_5 \eta_u^{n,j}) / \varphi_5]_0^{\eta_{\max}}` for general
   `N`; when `N = 2` and slot channel gains `varphi1` differ, the strictly interior uniform-shift
   candidate is strictly suboptimal for both `\mathcal{P}_{1.1}^{\boldsymbol{\eta}}` and
   `\mathcal{P}_1^{\boldsymbol{\eta}}`.
2. Appendix C Case III claims `G_1(\boldsymbol{\eta}) = 0` and
   `H_1(\boldsymbol{\eta}) = 0` are contradictory; away from the linearization point
   `η = η^j` with `S < \varphi_3`, both constraints can saturate simultaneously at a strictly
   positive KKT multiplier pair `(lam5, lam6)`.
3. In `\mathcal{P}_{1.2}^{\mathbf{q}}` (Eq. (53)), replacing both sides of the slack
   cache constraint Eq. (47d) with first-order Taylor lower bounds `\Theta_1` and
   `\Theta_2` (Eq. (53c)) fails to enforce exact `IsCacheFeasible`: an
   `IsP12QFeasible` step from an `IsP1Feasible` basepoint can strictly improve both
   `scaThroughputQ` and `totalThroughput` while violating `IsCacheFeasible` (and `IsP1Feasible`).
4. Proposition 1 (line 591) claims Algorithm 1 provides a solution that
   converges to at least a locally optimal solution; its proof yields objective monotonicity and
   convergence (under `∀ j, IsCacheFeasible`), whereas even when `∀ j, IsCacheFeasible` holds, a
   stationary fixed point of `IsAlg1IterateSeq` need not be locally optimal for `\mathcal{P}_1`,
   and non-unique block maximizers allow oscillating non-convergent iterates with constant
   objective.
-/

public section

namespace Papers.arxiv_2011_07955

open Filter
open scoped Topology

section ErrataSCABackscatterAndTrajectory

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (n : Fin 2) : P n :=
  Fin.cases h0 (fun k ↦ by rw [Fin.eq_zero k]; exact h1) n

private lemma vec2_ne_of_zero {x₁ y₁ x₂ y₂ : ℝ} (hx : x₁ ≠ x₂) : vec2 x₁ y₁ ≠ vec2 x₂ y₂ :=
  fun h ↦ hx (by simpa [vec2_apply_zero] using congrArg (fun v : HorizPos ↦ v 0) h)

private lemma vec2_ne_of_one {x₁ y₁ x₂ y₂ : ℝ} (hy : y₁ ≠ y₂) : vec2 x₁ y₁ ≠ vec2 x₂ y₂ :=
  fun h ↦ hy (by simpa [vec2_apply_one] using congrArg (fun v : HorizPos ↦ v 1) h)

private lemma norm_sq_vec2_sub_eq (x₁ y₁ x₂ y₂ r : ℝ) (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r) :
    ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ ^ 2 = r :=
  (norm_sq_vec2_sub x₁ y₁ x₂ y₂).trans h

private lemma norm_vec2_sub_le (x₁ y₁ x₂ y₂ d : ℝ) (hd : 0 ≤ d)
    (h : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 ≤ d ^ 2) : ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ ≤ d := by
  have hsq : ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ ^ 2 ≤ d ^ 2 :=
    (norm_sq_vec2_sub x₁ y₁ x₂ y₂).symm ▸ h
  nlinarith only [hsq, hd, norm_nonneg (vec2 x₁ y₁ - vec2 x₂ y₂)]

private lemma log_two_bounds : 2 / 3 < Real.log 2 ∧ Real.log 2 < 1 := by
  have h1 : (14 : ℝ) / 15 < Real.exp (-1 / 15) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 15 : ℝ) ≠ 0)]
  have hpow : ((14 : ℝ) / 15) ^ 10 < Real.exp (-(2 / 3)) := by
    have hexp : Real.exp (-1 / 15) ^ 10 = Real.exp (-(2 / 3)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← hexp]
    exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hhalf : (1 : ℝ) / 2 < Real.exp (-(2 / 3)) := lt_trans (by norm_num) hpow
  have hexp23 : Real.exp (2 / 3) < 2 := by
    rw [Real.exp_neg] at hhalf
    have hpos : 0 < Real.exp (2 / 3) := Real.exp_pos _
    have hmul := mul_lt_mul_of_pos_right hhalf hpos
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have hlo : 2 / 3 < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp23
  have hhi : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  exact ⟨hlo, hhi⟩

private lemma exp_neg_euler_bounds :
    1 / 2 < Real.exp (-Real.eulerMascheroniConstant) ∧
      Real.exp (-Real.eulerMascheroniConstant) < 2 / 3 := by
  have hE_lo : 1 / 2 < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hE_hi : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hexp_lo : 1 / 2 < Real.exp (-Real.eulerMascheroniConstant) := by
    have h23 : Real.exp (2 / 3) < 2 :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mp log_two_bounds.1
    have hinv : 1 / 2 < Real.exp (-(2 / 3)) := by
      rw [Real.exp_neg]
      exact lt_inv_of_lt_inv₀ (Real.exp_pos _) (by linarith)
    exact hinv.trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_half : Real.exp (-(1 / 2)) < 2 / 3 := by
    have h1 : (3 : ℝ) / 2 < Real.exp (1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
  exact ⟨hexp_lo, (Real.exp_lt_exp.mpr (by linarith)).trans hexp_half⟩

private lemma thetaFactor_one_inv_bounds {c : ℝ} (hc : 0 < c) :
    c / 2 < thetaFactor 1 (1 / c) ∧ thetaFactor 1 (1 / c) < 2 * c / 3 := by
  rw [thetaFactor_def, one_pow, mul_one, div_div_eq_mul_div, div_one]
  have hE := exp_neg_euler_bounds
  constructor <;> nlinarith only [hc, hE.1, hE.2]

private lemma logb_two_lt_of_pow_lt {x q : ℝ} (hx : 0 < x) {m k : ℕ} (hm : 0 < m)
    (hpow : x ^ m < (2 : ℝ) ^ k) (hq : (k : ℝ) / m = q) : Real.logb 2 x < q := by
  have hlog := Real.logb_lt_logb one_lt_two (pow_pos hx m) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  rw [← hq, lt_div_iff₀ (Nat.cast_pos.mpr hm)]
  linarith

private lemma lt_logb_two_of_pow_lt {x q : ℝ} {m k : ℕ} (hm : 0 < m)
    (hpow : (2 : ℝ) ^ k < x ^ m) (hq : (k : ℝ) / m = q) : q < Real.logb 2 x := by
  have hlog := Real.logb_lt_logb one_lt_two (pow_pos zero_lt_two k) hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at hlog
  rw [← hq, div_lt_iff₀ (Nat.cast_pos.mpr hm)]
  linarith

private lemma div_one_add_div_four_bounds {x a b : ℝ} (ha : 0 < a) (hax : a < x) (hxb : x < b) :
    4 - 4 / (1 + a / 4) < x / (1 + x / 4) ∧ x / (1 + x / 4) < 4 - 4 / (1 + b / 4) := by
  have hdx : 0 < 1 + x / 4 := by linarith only [ha, hax]
  have hda : 0 < 1 + a / 4 := by linarith only [ha]
  have heq : x / (1 + x / 4) = 4 - 4 / (1 + x / 4) := by
    rw [div_eq_iff hdx.ne', sub_mul, div_mul_cancel₀ _ hdx.ne']; ring
  have hlo : 4 / (1 + x / 4) < 4 / (1 + a / 4) := by
    rw [div_lt_div_iff₀ hdx hda]; linarith only [hax]
  have hhi : 4 / (1 + b / 4) < 4 / (1 + x / 4) := by
    rw [div_lt_div_iff₀ (by linarith only [ha, hax, hxb]) hdx]; linarith only [hxb]
  rw [heq]
  constructor <;> linarith only [hlo, hhi]

/-- Explicit two-slot (`N = 2`) counterexample on genuine `Defs.lean`, `RateModel.lean`,
`Formulation.lean`, and `LinearEHBackscatter.lean` carriers showing that the uniform-shift
candidate of Theorem 2 (Eq. (45)) is strictly interior yet strictly
suboptimal for both `\mathcal{P}_{1.1}^{\boldsymbol{\eta}}` and
`\mathcal{P}_1^{\boldsymbol{\eta}}` when channel gains `varphi1` differ across slots. -/
theorem erratum2_theorem2_uniform_shift_suboptimal_two_slots :
    let B : ℝ := 1
    let δt : ℝ := 1
    let ω0 : ℝ := 1
    let σdSq : ℝ := 1 / 16
    let Θ : ℝ := thetaFactor ω0 σdSq
    let Ps : ℝ := 1
    let α : ℝ := 2
    let H : ℝ := 1
    let σ : ℝ := 1
    let S : ℝ := 1 / 2
    let Vmax : ℝ := 2
    let ηmax : ℝ := 3 / 4
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 1 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 2 0
    let q : Fin 3 → HorizPos := ![vec2 0 0, vec2 0 0, vec2 2 0]
    let τ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let ηj : Fin 2 → ℝ := fun _ ↦ 1 / 4
    let φ1 : Fin 2 → ℝ := fun n ↦ varphi1 Θ Ps α H (activeSlotPos q n) ws wd
    let φ3 : ℝ := totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos q) + σ * S
    let φ4 : ℝ := varphi4 B δt τ φ1 ηj
    let φ5 : ℝ := varphi5Sum B δt τ φ1 ηj
    let ηEq : Fin 2 → ℝ := fun n ↦ backscatterCandidate ηmax φ3 φ4 φ5 (ηj n)
    0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < α ∧ 0 < H ∧
      0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧
      ws ≠ wd ∧ qI ≠ qF ∧
      IsTrajectoryFeasible q qI qF Vmax δt ∧
      φ1 0 ≠ φ1 1 ∧
      (∀ n : Fin 2, 0 < ηEq n ∧ ηEq n < ηmax) ∧
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηEq ∧
      IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηEq ∧
      ∃ ηOpt : Fin 2 → ℝ,
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηOpt ∧
        IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηOpt ∧
        totalThroughput B δt Θ Ps α H ws wd τ ηEq (activeSlotPos q) <
          totalThroughput B δt Θ Ps α H ws wd τ ηOpt (activeSlotPos q) ∧
        varphi4 B δt τ φ1 ηEq < varphi4 B δt τ φ1 ηOpt := by
  intro B δt ω0 σdSq Θ Ps α H σ S Vmax ηmax ws wd qI qF q τ ηj φ1 φ3 φ4 φ5 ηEq
  have hΘ : 8 < Θ ∧ Θ < 32 / 3 := by
    have h := thetaFactor_one_inv_bounds (c := 16) (by norm_num)
    norm_num at h
    exact h
  have hlog2 : 2 / 3 < Real.log 2 ∧ Real.log 2 < 1 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hws_wd : ws ≠ wd := vec2_ne_of_zero (by norm_num)
  have hqI_qF : qI ≠ qF := vec2_ne_of_zero (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hτ_eq : ∀ n : Fin 2, τ n = 1 / 2 := fun _ ↦ rfl
  have hηj_eq : ∀ n : Fin 2, ηj n = 1 / 4 := fun _ ↦ rfl
  have hns0 : ‖activeSlotPos q 0 - ws‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 0 - vec2 0 0‖ ^ 2 = 0
    exact norm_sq_vec2_sub_eq 0 0 0 0 0 (by norm_num)
  have hnd0 : ‖activeSlotPos q 0 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 0 - vec2 1 0‖ ^ 2 = 1
    exact norm_sq_vec2_sub_eq 0 0 1 0 1 (by norm_num)
  have hns1 : ‖activeSlotPos q 1 - ws‖ ^ 2 = 4 := by
    rw [activeSlotPos_apply]; change ‖vec2 2 0 - vec2 0 0‖ ^ 2 = 4
    exact norm_sq_vec2_sub_eq 2 0 0 0 4 (by norm_num)
  have hnd1 : ‖activeSlotPos q 1 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 2 0 - vec2 1 0‖ ^ 2 = 1
    exact norm_sq_vec2_sub_eq 2 0 1 0 1 (by norm_num)
  have htraj : IsTrajectoryFeasible q qI qF Vmax δt := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨forall_fin_two ?_ ?_, rfl, rfl⟩
    · rw [maxStepDist_def]; change ‖vec2 0 0 - vec2 0 0‖ ≤ 2 * 1
      exact norm_vec2_sub_le 0 0 0 0 2 (by norm_num) (by norm_num) |>.trans (by norm_num)
    · rw [maxStepDist_def]; change ‖vec2 2 0 - vec2 0 0‖ ≤ 2 * 1
      exact norm_vec2_sub_le 2 0 0 0 2 (by norm_num) (by norm_num) |>.trans (by norm_num)
  have hφ1_0_eq : φ1 0 = Θ / 2 := by
    dsimp [φ1, Ps, α, H]; rw [varphi1_def, hns0, hnd0, hpow2, Real.rpow_one, Real.rpow_one]; ring
  have hφ1_1_eq : φ1 1 = Θ / 10 := by
    dsimp [φ1, Ps, α, H]; rw [varphi1_def, hns1, hnd1, hpow2, Real.rpow_one, Real.rpow_one]; ring
  have hφ1_0_b : 4 < φ1 0 ∧ φ1 0 < 16 / 3 := by
    rw [hφ1_0_eq]; constructor <;> linarith only [hΘ.1, hΘ.2]
  have hφ1_1_b : 4 / 5 < φ1 1 ∧ φ1 1 < 16 / 15 := by
    rw [hφ1_1_eq]; constructor <;> linarith only [hΘ.1, hΘ.2]
  have hφ1_ne : φ1 0 ≠ φ1 1 := by linarith only [hφ1_0_b.1, hφ1_1_b.2]
  have hφ1_lt : φ1 1 < φ1 0 := by linarith only [hφ1_0_b.1, hφ1_1_b.2]
  have hφ3_eq : φ3 = 1 + (1 / 2) * Real.logb 2 (6 / 5) := by
    dsimp [φ3, B, δt, ω0, Ps, α, H, σ, S]
    rw [totalUplinkData_def, Fin.sum_univ_two, hns0, hns1, hpow2, Real.rpow_one, Real.rpow_one]
    simp_rw [hτ_eq]
    have h2 : Real.logb 2 (1 + 1 * 1 / (1 ^ 2 + 0)) = 1 := by
      norm_num [Real.logb_self_eq_one one_lt_two]
    have h65 : 1 + 1 * 1 / (1 ^ 2 + 4 : ℝ) = 6 / 5 := by norm_num
    rw [h2, h65]; ring
  have hlog65_lo : 1 / 4 < Real.logb 2 (6 / 5) :=
    lt_logb_two_of_pow_lt (m := 4) (k := 1) (by norm_num)
      (by norm_num : (2 : ℝ) ^ 1 < (6 / 5) ^ 4) (by norm_num)
  have hlog65_hi : Real.logb 2 (6 / 5) < 1 / 3 :=
    logb_two_lt_of_pow_lt (m := 3) (k := 1) (by norm_num) (by norm_num)
      (by norm_num : (6 / 5 : ℝ) ^ 3 < 2 ^ 1) (by norm_num)
  have hφ3_b : 9 / 8 < φ3 ∧ φ3 < 7 / 6 := by
    rw [hφ3_eq]; constructor <;> linarith only [hlog65_lo, hlog65_hi]
  have hφ4_eq :
      φ4 = (1 / 2) * Real.logb 2 (1 + φ1 0 / 4) + (1 / 2) * Real.logb 2 (1 + φ1 1 / 4) := by
    dsimp [φ4, B, δt]; rw [varphi4_def, Fin.sum_univ_two]; simp_rw [hτ_eq, hηj_eq]; ring_nf
  have hlog_0_lo : 1 < Real.logb 2 (1 + φ1 0 / 4) :=
    (Real.logb_self_eq_one one_lt_two).symm.trans_lt
      (Real.logb_lt_logb one_lt_two zero_lt_two (by linarith only [hφ1_0_b.1]))
  have hlog_0_hi : Real.logb 2 (1 + φ1 0 / 4) < 4 / 3 :=
    (Real.logb_lt_logb one_lt_two (by linarith only [hφ1_0_b.1])
      (by linarith only [hφ1_0_b.2] : 1 + φ1 0 / 4 < 7 / 3)).trans
      (logb_two_lt_of_pow_lt (m := 3) (k := 4) (by norm_num) (by norm_num)
        (by norm_num : (7 / 3 : ℝ) ^ 3 < 2 ^ 4) (by norm_num))
  have hlog_1_lo : 1 / 4 < Real.logb 2 (1 + φ1 1 / 4) :=
    hlog65_lo.trans (Real.logb_lt_logb one_lt_two (by norm_num) (by linarith only [hφ1_1_b.1]))
  have hlog_1_hi : Real.logb 2 (1 + φ1 1 / 4) < 1 / 2 :=
    (Real.logb_lt_logb one_lt_two (by linarith only [hφ1_1_b.1])
      (by linarith only [hφ1_1_b.2] : 1 + φ1 1 / 4 < 19 / 15)).trans
      (logb_two_lt_of_pow_lt (m := 2) (k := 1) (by norm_num) (by norm_num)
        (by norm_num : (19 / 15 : ℝ) ^ 2 < 2 ^ 1) (by norm_num))
  have hφ4_b : 5 / 8 < φ4 ∧ φ4 < 11 / 12 := by
    rw [hφ4_eq]; constructor <;> linarith only [hlog_0_lo, hlog_0_hi, hlog_1_lo, hlog_1_hi]
  have hdiff34 : 5 / 24 < φ3 - φ4 ∧ φ3 - φ4 < 13 / 24 := by
    constructor <;> linarith only [hφ3_b.1, hφ3_b.2, hφ4_b.1, hφ4_b.2]
  let φ5_0 : ℝ := varphi5Slot B δt (τ 0) (φ1 0) (ηj 0)
  let φ5_1 : ℝ := varphi5Slot B δt (τ 1) (φ1 1) (ηj 1)
  have hφ5_eq : φ5 = φ5_0 + φ5_1 := by
    dsimp [φ5, φ5_0, φ5_1]; rw [varphi5Sum_def, Fin.sum_univ_two]
  have hinv_log2 : 1 < 1 / Real.log 2 ∧ 1 / Real.log 2 < 3 / 2 :=
    ⟨(lt_div_iff₀ hlog2_pos).mpr (by linarith only [hlog2.2]),
      (div_lt_iff₀ hlog2_pos).mpr (by linarith only [hlog2.1])⟩
  have hden0_pos : 0 < 1 + φ1 0 / 4 := by linarith only [hφ1_0_b.1]
  have hden1_pos : 0 < 1 + φ1 1 / 4 := by linarith only [hφ1_1_b.1]
  have hfrac0_b : 2 < φ1 0 / (1 + φ1 0 / 4) ∧ φ1 0 / (1 + φ1 0 / 4) < 16 / 7 := by
    have h := div_one_add_div_four_bounds (by norm_num) hφ1_0_b.1 hφ1_0_b.2
    norm_num at h; exact h
  have hfrac1_b : 2 / 3 < φ1 1 / (1 + φ1 1 / 4) ∧ φ1 1 / (1 + φ1 1 / 4) < 16 / 19 := by
    have h := div_one_add_div_four_bounds (by norm_num) hφ1_1_b.1 hφ1_1_b.2
    norm_num at h; exact h
  have hφ5_0_eq : φ5_0 = (1 / 2) * (1 / Real.log 2) * (φ1 0 / (1 + φ1 0 / 4)) := by
    dsimp [φ5_0, B, δt]; rw [varphi5Slot_def, hτ_eq 0, hηj_eq 0]
    have hden_ne : Real.log 2 * (1 + φ1 0 * (1 / 4)) ≠ 0 := by nlinarith only [hlog2_pos, hφ1_0_b.1]
    field_simp [hden_ne, hlog2_pos.ne', hden0_pos.ne']
  have hφ5_1_eq : φ5_1 = (1 / 2) * (1 / Real.log 2) * (φ1 1 / (1 + φ1 1 / 4)) := by
    dsimp [φ5_1, B, δt]; rw [varphi5Slot_def, hτ_eq 1, hηj_eq 1]
    have hden_ne : Real.log 2 * (1 + φ1 1 * (1 / 4)) ≠ 0 := by nlinarith only [hlog2_pos, hφ1_1_b.1]
    field_simp [hden_ne, hlog2_pos.ne', hden1_pos.ne']
  have hφ5_0_b : 1 < φ5_0 ∧ φ5_0 < 12 / 7 := by
    rw [hφ5_0_eq]; constructor <;> nlinarith only [hinv_log2.1, hinv_log2.2, hfrac0_b.1, hfrac0_b.2]
  have hφ5_1_b : 1 / 3 < φ5_1 ∧ φ5_1 < 12 / 19 := by
    rw [hφ5_1_eq]; constructor <;> nlinarith only [hinv_log2.1, hinv_log2.2, hfrac1_b.1, hfrac1_b.2]
  have hφ5_b : 4 / 3 < φ5 ∧ φ5 < 5 / 2 := by
    rw [hφ5_eq]; constructor <;> linarith only [hφ5_0_b.1, hφ5_0_b.2, hφ5_1_b.1, hφ5_1_b.2]
  let c : ℝ := backscatterRaw φ3 φ4 φ5 (1 / 4)
  have hc_b : 1 / 3 < c ∧ c < 21 / 32 := by
    have hc_eq : c = 1 / 4 + (φ3 - φ4) / φ5 := backscatterRaw_eq_add (by linarith only [hφ5_b.1])
    have hq_lo : 1 / 12 < (φ3 - φ4) / φ5 := by
      rw [lt_div_iff₀ (by linarith only [hφ5_b.1])]; nlinarith only [hdiff34.1, hφ5_b.2]
    have hq_hi : (φ3 - φ4) / φ5 < 13 / 32 := by
      rw [div_lt_iff₀ (by linarith only [hφ5_b.1])]; nlinarith only [hdiff34.2, hφ5_b.1]
    rw [hc_eq]; constructor <;> linarith only [hq_lo, hq_hi]
  have hηEq_eq : ∀ n : Fin 2, ηEq n = c := fun n ↦ by
    dsimp [ηEq]; rw [hηj_eq n, backscatterCandidate_def]
    exact clipInterval_eq_self (by linarith only [hc_b.1]) (by linarith only [hc_b.2])
  have hηEq_int : ∀ n : Fin 2, 0 < ηEq n ∧ ηEq n < ηmax := fun n ↦ by
    rw [hηEq_eq n]; dsimp [ηmax]; constructor <;> linarith only [hc_b.1, hc_b.2]
  have hηEq_box : IsBackscatterBoxFeasible ηmax ηEq :=
    (isBackscatterBoxFeasible_iff ..).mpr
      ⟨⟨by norm_num, by norm_num⟩, fun n ↦ ⟨(hηEq_int n).1.le, (hηEq_int n).2.le⟩⟩
  have hηEq_tilde : tildeRu B δt τ φ1 ηj ηEq = φ3 := by
    have hηEq_raw : ηEq = fun n ↦ backscatterRaw φ3 φ4 φ5 (ηj n) := by
      ext n; rw [hηEq_eq n, hηj_eq n]
    rw [hηEq_raw]; exact backscatterRaw_linear_cache_eq (by linarith only [hφ5_b.1])
  have hηEq_dem : IsDemandFeasible B δt Θ Ps α H S ws wd τ ηEq (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_eq_varphi4, varphi4_def]
    have hφ4_lt : φ4 < B * ∑ n : Fin 2, τ n * δt * Real.logb 2 (1 + φ1 n * ηEq n) := by
      dsimp [φ4]; rw [varphi4_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp_rw [hτ_eq, hηj_eq, hηEq_eq]
      have h0 : Real.logb 2 (1 + φ1 0 * (1 / 4)) < Real.logb 2 (1 + φ1 0 * c) :=
        Real.logb_lt_logb one_lt_two (by linarith only [hφ1_0_b.1])
          (by nlinarith only [hφ1_0_b.1, hc_b.1])
      have h1 : Real.logb 2 (1 + φ1 1 * (1 / 4)) < Real.logb 2 (1 + φ1 1 * c) :=
        Real.logb_lt_logb one_lt_two (by linarith only [hφ1_1_b.1])
          (by nlinarith only [hφ1_1_b.1, hc_b.1])
      dsimp [B, δt]; linarith only [h0, h1]
    exact (by dsimp [S]; linarith only [hφ4_b.1] : S ≤ φ4).trans hφ4_lt.le
  have hηEq_p11 :
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηEq :=
    (isP11EtaFeasible_iff ..).mpr ⟨hηEq_tilde.le, hηEq_dem, hηEq_box⟩
  have hηEq_p1 :
      IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηEq :=
    isP1EtaFeasible_of_isP11EtaFeasible zero_le_one zero_le_one
      (thetaFactor_pos one_ne_zero (by norm_num)).le zero_le_one
      (fun _ ↦ by norm_num [τ]) (fun _ ↦ by norm_num [ηj]) hηEq_p11
  let r : ℝ := φ5_0 / φ5_1
  let ε : ℝ := 1 / 1000
  let ηOpt : Fin 2 → ℝ := ![c - ε, c + r * ε]
  have hr_b : 3 / 2 < r ∧ r < 6 :=
    ⟨by dsimp [r]; rw [lt_div_iff₀ (by linarith only [hφ5_1_b.1])]
        linarith only [hφ5_0_b.1, hφ5_1_b.2],
      by dsimp [r]; rw [div_lt_iff₀ (by linarith only [hφ5_1_b.1])]
         linarith only [hφ5_0_b.2, hφ5_1_b.1]⟩
  have hηOpt_b : (0 < ηOpt 0 ∧ ηOpt 0 < ηmax) ∧ (0 < ηOpt 1 ∧ ηOpt 1 < ηmax) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp [ηOpt, ε, ηmax] <;>
      linarith only [hc_b.1, hc_b.2, hr_b.1, hr_b.2]
  have hηOpt_box : IsBackscatterBoxFeasible ηmax ηOpt :=
    (isBackscatterBoxFeasible_iff ..).mpr
      ⟨⟨by norm_num, by norm_num⟩,
        forall_fin_two ⟨hηOpt_b.1.1.le, hηOpt_b.1.2.le⟩ ⟨hηOpt_b.2.1.le, hηOpt_b.2.2.le⟩⟩
  have hηOpt_tilde : tildeRu B δt τ φ1 ηj ηOpt = φ3 := by
    have hdiff : tildeRu B δt τ φ1 ηj ηOpt - tildeRu B δt τ φ1 ηj ηEq = 0 := by
      rw [tildeRu_def, tildeRu_def, Fin.sum_univ_two, Fin.sum_univ_two,
        tildeRuSlot_def, tildeRuSlot_def, tildeRuSlot_def, tildeRuSlot_def]
      change (B * τ 0 * δt * Real.logb 2 (1 + φ1 0 * ηj 0) + φ5_0 * (c - ε - ηj 0)) +
          (B * τ 1 * δt * Real.logb 2 (1 + φ1 1 * ηj 1) + φ5_1 * (c + r * ε - ηj 1)) -
          ((B * τ 0 * δt * Real.logb 2 (1 + φ1 0 * ηj 0) + φ5_0 * (ηEq 0 - ηj 0)) +
            (B * τ 1 * δt * Real.logb 2 (1 + φ1 1 * ηj 1) + φ5_1 * (ηEq 1 - ηj 1))) = 0
      simp_rw [hηEq_eq]
      have hr_mul : φ5_1 * r = φ5_0 := mul_div_cancel₀ φ5_0 (by linarith only [hφ5_1_b.1])
      calc
        (B * τ 0 * δt * Real.logb 2 (1 + φ1 0 * ηj 0) + φ5_0 * (c - ε - ηj 0)) +
            (B * τ 1 * δt * Real.logb 2 (1 + φ1 1 * ηj 1) + φ5_1 * (c + r * ε - ηj 1)) -
            ((B * τ 0 * δt * Real.logb 2 (1 + φ1 0 * ηj 0) + φ5_0 * (c - ηj 0)) +
              (B * τ 1 * δt * Real.logb 2 (1 + φ1 1 * ηj 1) + φ5_1 * (c - ηj 1)))
            = (φ5_1 * r - φ5_0) * ε := by ring
        _ = 0 := by rw [hr_mul, sub_self, zero_mul]
    linarith only [hdiff, hηEq_tilde]
  let a : ℝ := φ1 0 / (1 + φ1 0 * c)
  let b : ℝ := φ1 1 * r / (1 + φ1 1 * c)
  have hr_simp : r = (φ1 0 / (1 + φ1 0 / 4)) / (φ1 1 / (1 + φ1 1 / 4)) := by
    dsimp [r]; rw [hφ5_0_eq, hφ5_1_eq]
    have hcoeff_ne : (1 / 2 : ℝ) * (1 / Real.log 2) ≠ 0 := by positivity
    field_simp [hcoeff_ne, hden0_pos.ne', hden1_pos.ne']
  have hφ1_0_pos : 0 < φ1 0 := by linarith only [hφ1_0_b.1]
  have hφ1_1_pos : 0 < φ1 1 := by linarith only [hφ1_1_b.1]
  have h1c0_pos : 0 < 1 + φ1 0 * c := by nlinarith only [hφ1_0_b.1, hc_b.1]
  have h1c1_pos : 0 < 1 + φ1 1 * c := by nlinarith only [hφ1_1_b.1, hc_b.1]
  have hr_mul : φ1 1 * (1 + φ1 0 / 4) * r = φ1 0 * (1 + φ1 1 / 4) := by
    rw [hr_simp, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
    have hden_eq : φ1 1 * (1 + φ1 0 / 4) = (1 + φ1 0 / 4) * φ1 1 := mul_comm _ _
    rw [← hden_eq, mul_div_cancel₀ _ (mul_pos hφ1_1_pos hden0_pos).ne']
  have hb_eq : b = φ1 0 * (1 + φ1 1 / 4) / ((1 + φ1 0 / 4) * (1 + φ1 1 * c)) := by
    dsimp [b]
    rw [← hr_mul, div_eq_div_iff h1c1_pos.ne' (mul_pos hden0_pos h1c1_pos).ne']
    ring
  have hba_eq :
      b - a =
        φ1 0 * (c - 1 / 4) * (φ1 0 - φ1 1) /
          ((1 + φ1 0 * c) * (1 + φ1 0 / 4) * (1 + φ1 1 * c)) := by
    rw [hb_eq]
    dsimp [a]
    rw [div_sub_div _ _ (mul_pos hden0_pos h1c1_pos).ne' h1c0_pos.ne']
    congr 1 <;> ring
  have hba_gt : 1 / 20 < b - a := by
    have hnum_gt : 44 / 45 < φ1 0 * (c - 1 / 4) * (φ1 0 - φ1 1) := by
      have h1 : 1 / 3 < φ1 0 * (c - 1 / 4) := by nlinarith only [hφ1_0_b.1, hc_b.1]
      nlinarith only [h1, hφ1_0_b.1, hφ1_1_b.2]
    have hden_lt : (1 + φ1 0 * c) * (1 + φ1 0 / 4) * (1 + φ1 1 * c) < 18 := by
      have h1c0_lt : 1 + φ1 0 * c < 9 / 2 := by
        nlinarith only [hφ1_0_b.1, hφ1_0_b.2, hc_b.1, hc_b.2]
      have h12 : (1 + φ1 0 * c) * (1 + φ1 0 / 4) < 21 / 2 := by
        nlinarith only [h1c0_pos, hden0_pos, h1c0_lt, hφ1_0_b.2]
      have h3 : 1 + φ1 1 * c < 17 / 10 := by
        nlinarith only [hφ1_1_b.1, hφ1_1_b.2, hc_b.1, hc_b.2]
      nlinarith only [h1c0_pos, hden0_pos, h1c1_pos, h12, h3]
    have hden_pos : 0 < (1 + φ1 0 * c) * (1 + φ1 0 / 4) * (1 + φ1 1 * c) :=
      mul_pos (mul_pos h1c0_pos hden0_pos) h1c1_pos
    rw [hba_eq, lt_div_iff₀ hden_pos]
    nlinarith only [hnum_gt, hden_lt]
  have ha_b : 0 < a ∧ a < 16 / 3 := by
    dsimp [a]
    refine ⟨div_pos (by linarith only [hφ1_0_b.1]) h1c0_pos,
      (div_lt_iff₀ h1c0_pos).mpr (by nlinarith only [hφ1_0_b.1, hφ1_0_b.2, hc_b.1])⟩
  have hb_b : 0 < b ∧ b < 16 / 3 := by
    rw [hb_eq]
    have hden_pos : 0 < (1 + φ1 0 / 4) * (1 + φ1 1 * c) := mul_pos hden0_pos h1c1_pos
    refine ⟨div_pos (mul_pos (by linarith only [hφ1_0_b.1]) hden1_pos) hden_pos,
      (div_lt_iff₀ hden_pos).mpr
        (by nlinarith only [hφ1_0_b.1, hφ1_0_b.2, hφ1_1_b.1, hφ1_lt, hc_b.1, hden0_pos, h1c1_pos])⟩
  have hab_eps_lt : a * b * ε < 1 / 20 := by
    dsimp [ε]; nlinarith only [ha_b.1, ha_b.2, hb_b.1, hb_b.2]
  have hprod_gt :
      (1 + φ1 0 * c) * (1 + φ1 1 * c) < (1 + φ1 0 * (c - ε)) * (1 + φ1 1 * (c + r * ε)) := by
    have h1 : 1 + φ1 0 * (c - ε) = (1 + φ1 0 * c) * (1 - a * ε) := by
      dsimp [a]; field_simp [h1c0_pos.ne']; ring
    have h2 : 1 + φ1 1 * (c + r * ε) = (1 + φ1 1 * c) * (1 + b * ε) := by
      dsimp [b]; field_simp [h1c1_pos.ne']; ring
    have hfactor : 1 < (1 - a * ε) * (1 + b * ε) := by
      have h_id : (1 - a * ε) * (1 + b * ε) = 1 + ε * (b - a - a * b * ε) := by ring
      rw [h_id]
      have hpos : 0 < ε * (b - a - a * b * ε) :=
        mul_pos (by norm_num [ε]) (sub_pos.mpr (hab_eps_lt.trans hba_gt))
      linarith only [hpos]
    rw [h1, h2]
    have h_eq :
        (1 + φ1 0 * c) * (1 - a * ε) * ((1 + φ1 1 * c) * (1 + b * ε)) =
          ((1 + φ1 0 * c) * (1 + φ1 1 * c)) * ((1 - a * ε) * (1 + b * ε)) := by ring
    rw [h_eq]
    exact lt_mul_of_one_lt_right (mul_pos h1c0_pos h1c1_pos) hfactor
  have hφ4_lt : varphi4 B δt τ φ1 ηEq < varphi4 B δt τ φ1 ηOpt := by
    rw [varphi4_def, varphi4_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have h1opt0 : 0 < 1 + φ1 0 * (c - ε) :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith only [hφ1_0_b.1])
        (by exact hηOpt_b.1.1.le))
    have h1opt1 : 0 < 1 + φ1 1 * (c + r * ε) :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith only [hφ1_1_b.1])
        (by exact hηOpt_b.2.1.le))
    have hlog_lt := Real.logb_lt_logb one_lt_two (mul_pos h1c0_pos h1c1_pos) hprod_gt
    rw [Real.logb_mul h1c0_pos.ne' h1c1_pos.ne',
      Real.logb_mul h1opt0.ne' h1opt1.ne'] at hlog_lt
    change B * (τ 0 * δt * Real.logb 2 (1 + φ1 0 * ηEq 0) +
        τ 1 * δt * Real.logb 2 (1 + φ1 1 * ηEq 1)) <
      B * (τ 0 * δt * Real.logb 2 (1 + φ1 0 * (c - ε)) +
        τ 1 * δt * Real.logb 2 (1 + φ1 1 * (c + r * ε)))
    simp_rw [hηEq_eq, hτ_eq]; dsimp [B, δt]; linarith only [hlog_lt]
  have htp_lt :
      totalThroughput B δt Θ Ps α H ws wd τ ηEq (activeSlotPos q) <
        totalThroughput B δt Θ Ps α H ws wd τ ηOpt (activeSlotPos q) := by
    rw [totalThroughput_eq_varphi4, totalThroughput_eq_varphi4]; exact hφ4_lt
  have hηOpt_dem : IsDemandFeasible B δt Θ Ps α H S ws wd τ ηOpt (activeSlotPos q) := by
    rw [isDemandFeasible_iff] at hηEq_dem ⊢; linarith only [hηEq_dem, htp_lt]
  have hηOpt_p11 :
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηOpt :=
    (isP11EtaFeasible_iff ..).mpr ⟨hηOpt_tilde.le, hηOpt_dem, hηOpt_box⟩
  have hηOpt_p1 :
      IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηOpt :=
    isP1EtaFeasible_of_isP11EtaFeasible zero_le_one zero_le_one
      (thetaFactor_pos one_ne_zero (by norm_num)).le zero_le_one
      (fun _ ↦ by norm_num [τ]) (fun _ ↦ by norm_num [ηj]) hηOpt_p11
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hws_wd, hqI_qF, htraj, hφ1_ne, hηEq_int, hηEq_p11, hηEq_p1,
    ⟨ηOpt, hηOpt_p11, hηOpt_p1, htp_lt, hφ4_lt⟩⟩

/-- Concrete `N = 1` physical witness showing that Appendix C Case III (`G₁ = 0 ∧ H₁ = 0` with
nonzero dual multipliers `lam5, lam6`) is consistent away from the linearization basepoint
`η = ηj` whenever `S < φ₃`, satisfying primal `IsP11EtaFeasible`, `IsP1EtaFeasible`,
complementary slackness, and KKT stationarity simultaneously. -/
theorem erratum2_appendixC_case3_consistent :
    let B : ℝ := 1
    let δt : ℝ := 1
    let ω0 : ℝ := 1
    let α : ℝ := 2
    let H : ℝ := 1
    let σ : ℝ := 1 / 2
    let S : ℝ := 1 / 2
    let ηmax : ℝ := 3 / 4
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 1 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 1 0
    let q : Fin 2 → HorizPos := ![vec2 0 0, vec2 1 0]
    let Ps : ℝ := 2 * (2 ^ (1 / Real.log 2 - 1 / 2) - 1)
    let σdSq : ℝ := Real.exp (-Real.eulerMascheroniConstant) * Ps / 4
    let Θ : ℝ := thetaFactor ω0 σdSq
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let ηj : Fin 1 → ℝ := fun _ ↦ 0
    let ηStar : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let φ1 : Fin 1 → ℝ := fun n ↦ varphi1 Θ Ps α H (activeSlotPos q n) ws wd
    let φ3 : ℝ := totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos q) + σ * S
    let lam5 : ℝ := 1
    let lam6 : ℝ := 1
    0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < α ∧ 0 < H ∧
      0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < ηmax ∧ ηmax < 1 ∧ ws ≠ wd ∧ qI ≠ qF ∧
      0 < φ1 0 ∧ 0 < φ3 ∧ S < φ3 ∧
      0 ≤ ηj 0 ∧ ηj 0 < ηStar 0 ∧ ηStar 0 ≤ ηmax ∧
      lagrangianG1Eta B δt φ3 τ φ1 ηj ηStar = 0 ∧
      lagrangianH1Eta B δt S τ φ1 ηStar = 0 ∧
      0 < lam5 ∧ 0 < lam6 ∧
      IsP11EtaComplementarySlackness B δt φ3 S τ φ1 ηj ηStar lam5 lam6 ∧
      stationarityP11Eta B δt τ φ1 ηj ηStar lam5 lam6 = 0 ∧
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηStar ∧
      IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηStar ∧
      ηStar 0 = backscatterCandidate ηmax φ3 (varphi4 B δt τ φ1 ηj)
        (varphi5Sum B δt τ φ1 ηj) (ηj 0) := by
  intro B δt ω0 α H σ S ηmax ws wd qI qF q Ps σdSq Θ τ ηj ηStar φ1 φ3 lam5 lam6
  have hlog2 : 2 / 3 < Real.log 2 ∧ Real.log 2 < 1 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_gt : 1 / 2 < 1 / Real.log 2 - 1 / 2 := by
    have h1 : 1 < 1 / Real.log 2 := (one_lt_div hlog2_pos).mpr hlog2.2
    linarith only [h1]
  have hrpow_gt : (1 : ℝ) < 2 ^ (1 / Real.log 2 - 1 / 2) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (by linarith only [hexp_gt] : (0 : ℝ) < 1 / Real.log 2 - 1 / 2)
    simpa only [Real.rpow_zero] using h
  have hPs_pos : 0 < Ps := by dsimp [Ps]; linarith only [hrpow_gt]
  have hσdSq_pos : 0 < σdSq := by
    dsimp [σdSq]; exact div_pos (mul_pos (Real.exp_pos _) hPs_pos) (by norm_num)
  have hΘ_pos : 0 < Θ := thetaFactor_pos one_ne_zero hσdSq_pos
  have hΘ_eq : Θ = 4 / Ps := by
    dsimp [Θ, σdSq, ω0]; rw [thetaFactor_def]
    field_simp [(Real.exp_pos (-Real.eulerMascheroniConstant)).ne', hPs_pos.ne']
  have hws_wd : ws ≠ wd := vec2_ne_of_zero (by norm_num)
  have hqI_qF : qI ≠ qF := vec2_ne_of_zero (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns : ‖activeSlotPos q 0 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    exact norm_sq_vec2_sub_eq 1 0 0 0 1 (by norm_num)
  have hnd : ‖activeSlotPos q 0 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0
    exact norm_sq_vec2_sub_eq 1 0 1 0 0 (by norm_num)
  have hφ1_eq : φ1 0 = 2 := by
    dsimp [φ1, α, H]; rw [varphi1_def, hns, hnd, hpow2, Real.rpow_one, Real.rpow_one, hΘ_eq]
    field_simp [hPs_pos.ne']; norm_num
  have hφ3_eq : φ3 = 1 / (2 * Real.log 2) := by
    dsimp [φ3, B, δt, ω0, α, H, σ, S]
    rw [totalUplinkData_def, Fin.sum_univ_one, hns, hpow2, Real.rpow_one]
    have hτ0 : τ 0 = 1 / 2 := rfl
    have harg : 1 + 1 * Ps / (1 ^ 2 + 1) = (2 : ℝ) ^ (1 / Real.log 2 - 1 / 2) := by
      dsimp [Ps]; ring
    rw [hτ0, harg, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]; ring
  have hφ3_pos : 0 < φ3 := by rw [hφ3_eq]; positivity
  have hS_lt : S < φ3 := by
    rw [hφ3_eq]; dsimp [S]; rw [lt_div_iff₀ (by positivity)]; linarith only [hlog2.2]
  have hφ4_j : varphi4 B δt τ φ1 ηj = 0 := by
    rw [varphi4_def, Fin.sum_univ_one]
    change B * (τ 0 * δt * Real.logb 2 (1 + φ1 0 * 0)) = 0
    simp only [mul_zero, add_zero, Real.logb_one]
  have hφ5_j : varphi5Sum B δt τ φ1 ηj = 1 / Real.log 2 := by
    rw [varphi5Sum_def, Fin.sum_univ_one, varphi5Slot_def]
    change B * (1 / 2) * δt * φ1 0 / (Real.log 2 * (1 + φ1 0 * 0)) = 1 / Real.log 2
    dsimp [B, δt]; rw [hφ1_eq]; ring
  have hφ5_star : varphi5Sum B δt τ φ1 ηStar = 1 / (2 * Real.log 2) := by
    rw [varphi5Sum_def, Fin.sum_univ_one, varphi5Slot_def]
    change B * (1 / 2) * δt * φ1 0 / (Real.log 2 * (1 + φ1 0 * (1 / 2))) = 1 / (2 * Real.log 2)
    dsimp [B, δt]; rw [hφ1_eq]; ring
  have htilde_star : tildeRu B δt τ φ1 ηj ηStar = φ3 := by
    rw [tildeRu_def, Fin.sum_univ_one, tildeRuSlot_def, varphi5Slot_def]
    change B * (1 / 2) * δt * Real.logb 2 (1 + φ1 0 * 0) +
        B * (1 / 2) * δt * φ1 0 / (Real.log 2 * (1 + φ1 0 * 0)) * (1 / 2 - 0) = φ3
    dsimp [B, δt]; rw [hφ1_eq, hφ3_eq]
    simp only [mul_zero, add_zero, Real.logb_one, sub_zero]; ring
  have hφ4_star : varphi4 B δt τ φ1 ηStar = S := by
    rw [varphi4_def, Fin.sum_univ_one]
    change B * ((1 / 2) * δt * Real.logb 2 (1 + φ1 0 * (1 / 2))) = S
    dsimp [B, δt, S]; rw [hφ1_eq]; norm_num [Real.logb_self_eq_one one_lt_two]
  have hG : lagrangianG1Eta B δt φ3 τ φ1 ηj ηStar = 0 := by
    rw [lagrangianG1Eta_def, htilde_star, sub_self]
  have hH : lagrangianH1Eta B δt S τ φ1 ηStar = 0 := by
    rw [lagrangianH1Eta_def, hφ4_star, sub_self]
  have hcs : IsP11EtaComplementarySlackness B δt φ3 S τ φ1 ηj ηStar lam5 lam6 :=
    (isP11EtaComplementarySlackness_iff ..).mpr ⟨by rw [hG, mul_zero], by rw [hH, mul_zero]⟩
  have hstat : stationarityP11Eta B δt τ φ1 ηj ηStar lam5 lam6 = 0 := by
    rw [stationarityP11Eta_def, hφ5_star, hφ5_j]; dsimp [lam5, lam6]; ring
  have hbox : IsBackscatterBoxFeasible ηmax ηStar :=
    (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [ηStar]⟩
  have hdem : IsDemandFeasible B δt Θ Ps α H S ws wd τ ηStar (activeSlotPos q) := by
    rw [isDemandFeasible_iff, totalThroughput_eq_varphi4]; exact hφ4_star.ge
  have hp11 : IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηj ηStar :=
    (isP11EtaFeasible_iff ..).mpr ⟨htilde_star.le, hdem, hbox⟩
  have hp1 : IsP1EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q) τ ηStar :=
    isP1EtaFeasible_of_isP11EtaFeasible zero_le_one zero_le_one hΘ_pos.le hPs_pos.le
      (fun _ ↦ by norm_num [τ]) (fun _ ↦ by norm_num [ηj]) hp11
  have hcand :
      ηStar 0 =
        backscatterCandidate ηmax φ3 (varphi4 B δt τ φ1 ηj) (varphi5Sum B δt τ φ1 ηj) (ηj 0) := by
    rw [backscatterCandidate_def, backscatterRaw_def, hφ3_eq, hφ4_j, hφ5_j]
    change (1 / 2 : ℝ) =
      clipInterval 0 ηmax ((1 / (2 * Real.log 2) - 0 + 1 / Real.log 2 * 0) / (1 / Real.log 2))
    have hdiv : (1 / (2 * Real.log 2) - 0 + 1 / Real.log 2 * 0) / (1 / Real.log 2) = 1 / 2 := by
      field_simp [hlog2_pos.ne']; ring
    rw [hdiv]
    exact (clipInterval_eq_self (by norm_num) (by norm_num [ηmax])).symm
  refine ⟨by norm_num, by norm_num, by norm_num, hσdSq_pos, hPs_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hws_wd, hqI_qF,
    by rw [hφ1_eq]; norm_num, hφ3_pos, hS_lt, by norm_num [ηj], by norm_num [ηj, ηStar],
    by norm_num [ηStar, ηmax], hG, hH, by norm_num, by norm_num, hcs, hstat, hp11, hp1, hcand⟩

/-- Explicit two-slot (`N = 2`) counterexample on genuine `Defs.lean`, `RateModel.lean`,
`Formulation.lean`, and `LinearEHTrajectory.lean` carriers showing that
`\mathcal{P}_{1.2}^{\mathbf{q}}` (`IsP12QFeasible`) does not preserve exact `IsCacheFeasible`:
starting from an `IsP1Feasible` basepoint `qCur`, an `IsP12QFeasible` step `qNext` strictly
increases both `scaThroughputQ` and `totalThroughput` while violating `IsCacheFeasible` (and
therefore `IsP1Feasible`). -/
theorem erratum3_p12q_violates_cache_feasibility :
    let B : ℝ := 1
    let δt : ℝ := 1
    let ω0 : ℝ := 1
    let σdSq : ℝ := 1 / 128
    let Θ : ℝ := thetaFactor ω0 σdSq
    let Ps : ℝ := 17
    let Pc : ℝ := 1 / 2
    let μ : ℝ := 1
    let α : ℝ := 2
    let H : ℝ := 1
    let σ : ℝ := 1
    let S : ℝ := 11 / 10
    let Vmax : ℝ := 6
    let ηmax : ℝ := 3 / 4
    let ws : HorizPos := vec2 0 0
    let wd : HorizPos := vec2 3 0
    let qI : HorizPos := vec2 0 0
    let qF : HorizPos := vec2 0 4
    let qCur : Fin 3 → HorizPos := ![vec2 0 0, vec2 0 4, vec2 0 4]
    let qNext : Fin 3 → HorizPos := ![vec2 0 0, vec2 4 0, vec2 0 4]
    let τ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let η : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let z1Cur : Fin 2 → ℝ := canonicalSlackZ1 α H ws qCur
    let z2Cur : Fin 2 → ℝ := canonicalSlackZ2 α H wd qCur
    let z₁Next : Fin 2 → ℝ := canonicalSlackZ1 α H ws qNext
    let z₂Next : Fin 2 → ℝ := canonicalSlackZ2 α H wd qNext
    0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < α ∧ 0 < H ∧
      0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧
      ws ≠ wd ∧ qI ≠ qF ∧
      IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur η τ ∧
      IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ z1Cur z2Cur qNext
        z₁Next z₂Next ∧
      scaThroughputQ B δt Θ Ps τ η z1Cur z2Cur z1Cur z2Cur <
        scaThroughputQ B δt Θ Ps τ η z1Cur z2Cur z₁Next z₂Next ∧
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos qCur) <
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos qNext) ∧
      ¬ IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos qNext) ∧
      ¬ IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qNext η τ := by
  intro B δt ω0 σdSq Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur qNext τ η
    z1Cur z2Cur z₁Next z₂Next
  have hΘ : 64 < Θ ∧ Θ < 256 / 3 := by
    have h := thetaFactor_one_inv_bounds (c := 128) (by norm_num)
    norm_num at h; exact h
  have hΘ_pos : 0 < Θ := by linarith only [hΘ.1]
  have hlog2 : 2 / 3 < Real.log 2 ∧ Real.log 2 < 1 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hws_wd : ws ≠ wd := vec2_ne_of_zero (by norm_num)
  have hqI_qF : qI ≠ qF := vec2_ne_of_one (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hτ_eq : ∀ n : Fin 2, τ n = 1 / 2 := fun _ ↦ rfl
  have hη_eq : ∀ n : Fin 2, η n = 1 / 2 := fun _ ↦ rfl
  have hns_cur : ∀ n : Fin 2, ‖activeSlotPos qCur n - ws‖ ^ 2 = 16 :=
    forall_fin_two
      (by rw [activeSlotPos_apply]; change ‖vec2 0 4 - vec2 0 0‖ ^ 2 = 16
          exact norm_sq_vec2_sub_eq 0 4 0 0 16 (by norm_num))
      (by rw [activeSlotPos_apply]; change ‖vec2 0 4 - vec2 0 0‖ ^ 2 = 16
          exact norm_sq_vec2_sub_eq 0 4 0 0 16 (by norm_num))
  have hnd_cur : ∀ n : Fin 2, ‖activeSlotPos qCur n - wd‖ ^ 2 = 25 :=
    forall_fin_two
      (by rw [activeSlotPos_apply]; change ‖vec2 0 4 - vec2 3 0‖ ^ 2 = 25
          exact norm_sq_vec2_sub_eq 0 4 3 0 25 (by norm_num))
      (by rw [activeSlotPos_apply]; change ‖vec2 0 4 - vec2 3 0‖ ^ 2 = 25
          exact norm_sq_vec2_sub_eq 0 4 3 0 25 (by norm_num))
  have hns_next : ∀ n : Fin 2, ‖activeSlotPos qNext n - ws‖ ^ 2 = 16 :=
    forall_fin_two
      (by rw [activeSlotPos_apply]; change ‖vec2 4 0 - vec2 0 0‖ ^ 2 = 16
          exact norm_sq_vec2_sub_eq 4 0 0 0 16 (by norm_num))
      (by rw [activeSlotPos_apply]; change ‖vec2 0 4 - vec2 0 0‖ ^ 2 = 16
          exact norm_sq_vec2_sub_eq 0 4 0 0 16 (by norm_num))
  have hnd_next0 : ‖activeSlotPos qNext 0 - wd‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 4 0 - vec2 3 0‖ ^ 2 = 1
    exact norm_sq_vec2_sub_eq 4 0 3 0 1 (by norm_num)
  have hnd_next1 : ‖activeSlotPos qNext 1 - wd‖ ^ 2 = 25 := by
    rw [activeSlotPos_apply]; change ‖vec2 0 4 - vec2 3 0‖ ^ 2 = 25
    exact norm_sq_vec2_sub_eq 0 4 3 0 25 (by norm_num)
  have hz1Cur_val : ∀ n : Fin 2, z1Cur n = 17 := fun n ↦ by
    dsimp [z1Cur, α, H]; rw [canonicalSlackZ1_def, hns_cur n, hpow2, Real.rpow_one]; norm_num
  have hz2Cur_val : ∀ n : Fin 2, z2Cur n = 26 := fun n ↦ by
    dsimp [z2Cur, α, H]; rw [canonicalSlackZ2_def, hnd_cur n, hpow2, Real.rpow_one]; norm_num
  have hz1Next_eq : z₁Next = z1Cur := by
    ext n; dsimp [z₁Next, z1Cur, α, H]
    rw [canonicalSlackZ1_def, canonicalSlackZ1_def, hns_next n, hns_cur n]
  have hz2Next_0 : z₂Next 0 = 2 := by
    dsimp [z₂Next, α, H]; rw [canonicalSlackZ2_def, hnd_next0, hpow2, Real.rpow_one]; norm_num
  have hz2Next_1 : z₂Next 1 = 26 := by
    dsimp [z₂Next, α, H]; rw [canonicalSlackZ2_def, hnd_next1, hpow2, Real.rpow_one]; norm_num
  have hup_cur : totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos qCur) = 1 := by
    dsimp [B, δt, ω0, Ps, α, H]
    rw [totalUplinkData_def, Fin.sum_univ_two, hns_cur 0, hns_cur 1, hpow2, Real.rpow_one]
    simp_rw [hτ_eq]; norm_num [Real.logb_self_eq_one one_lt_two]
  have hup_next : totalUplinkData B δt ω0 Ps α H ws τ (activeSlotPos qNext) = 1 := by
    dsimp [B, δt, ω0, Ps, α, H]
    rw [totalUplinkData_def, Fin.sum_univ_two, hns_next 0, hns_next 1, hpow2, Real.rpow_one]
    simp_rw [hτ_eq]; norm_num [Real.logb_self_eq_one one_lt_two]
  have htp_cur_eq :
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos qCur) = Real.logb 2 (1 + Θ / 52) := by
    rw [totalThroughput_def, Fin.sum_univ_two, hns_cur 0, hns_cur 1, hnd_cur 0, hnd_cur 1,
      hpow2, Real.rpow_one]
    simp_rw [hτ_eq, hη_eq]; dsimp [B, δt, Ps, H]; ring_nf
  have htp_cur_lo : 11 / 10 < Real.logb 2 (1 + Θ / 52) :=
    (lt_logb_two_of_pow_lt (m := 10) (k := 11) (by norm_num)
      (by norm_num : (2 : ℝ) ^ 11 < (29 / 13) ^ 10) (by norm_num)).trans
      (Real.logb_lt_logb one_lt_two (by norm_num) (by linarith only [hΘ.1]))
  have htp_cur_hi : Real.logb 2 (1 + Θ / 52) < 3 / 2 :=
    (Real.logb_lt_logb one_lt_two (by linarith only [hΘ.1])
      (by linarith only [hΘ.2] : 1 + Θ / 52 < 103 / 39)).trans
      (logb_two_lt_of_pow_lt (m := 2) (k := 3) (by norm_num) (by norm_num)
        (by norm_num : (103 / 39 : ℝ) ^ 2 < 2 ^ 3) (by norm_num))
  have hcache_cur : IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos qCur) := by
    rw [isCacheFeasible_iff, htp_cur_eq, hup_cur]; dsimp [σ, S]; linarith only [htp_cur_hi]
  have hdem_cur : IsDemandFeasible B δt Θ Ps α H S ws wd τ η (activeSlotPos qCur) := by
    rw [isDemandFeasible_iff, htp_cur_eq]; dsimp [S]; linarith only [htp_cur_lo]
  have heng_cur :
      IsCumulativeLEHEnergyFeasible τ (activeSlotPos qCur) δt Pc μ Ps ω0 α H ws := by
    refine IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible
      ((isSlotLEHEnergyFeasible_iff ..).mpr fun n ↦ ?_)
    rw [backcomEnergyConsumption_def, lehHarvestedEnergy_def, hns_cur n, hpow2, Real.rpow_one,
      hτ_eq n]
    norm_num [δt, Pc, μ, Ps, ω0, H]
  have htraj_cur : IsTrajectoryFeasible qCur qI qF Vmax δt := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨forall_fin_two ?_ ?_, rfl, rfl⟩
    · rw [maxStepDist_def]; change ‖vec2 0 4 - vec2 0 0‖ ≤ 6 * 1
      exact norm_vec2_sub_le 0 4 0 0 6 (by norm_num) (by norm_num) |>.trans (by norm_num)
    · rw [maxStepDist_def]; change ‖vec2 0 4 - vec2 0 4‖ ≤ 6 * 1
      exact norm_vec2_sub_le 0 4 0 4 6 (by norm_num) (by norm_num) |>.trans (by norm_num)
  have hP1_cur : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qCur η τ :=
    (isP1Feasible_iff ..).mpr ⟨hcache_cur, hdem_cur, heng_cur, htraj_cur,
      (isDTSBoxFeasible_iff ..).mpr fun _ ↦ by norm_num [τ],
      (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η]⟩⟩
  have htraj_next : IsTrajectoryFeasible qNext qI qF Vmax δt := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨forall_fin_two ?_ ?_, rfl, rfl⟩
    · rw [maxStepDist_def]; change ‖vec2 4 0 - vec2 0 0‖ ≤ 6 * 1
      exact norm_vec2_sub_le 4 0 0 0 6 (by norm_num) (by norm_num) |>.trans (by norm_num)
    · rw [maxStepDist_def]; change ‖vec2 0 4 - vec2 4 0‖ ≤ 6 * 1
      exact norm_vec2_sub_le 0 4 4 0 6 (by norm_num) (by norm_num) |>.trans (by norm_num)
  let Δ : ℝ := 6 * Θ / (13 * (52 + Θ) * Real.log 2)
  have hΔ_pos : 0 < Δ := by
    dsimp [Δ]
    exact div_pos (mul_pos (by norm_num) hΘ_pos)
      (mul_pos (mul_pos (by norm_num) (by linarith only [hΘ.1])) hlog2_pos)
  have hΔ_lt : Δ < 1 / 2 := by
    dsimp [Δ]
    rw [div_lt_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith only [hΘ.1])) hlog2_pos)]
    nlinarith only [hΘ.1, hΘ.2, hlog2.1]
  have hsca_self :
      scaThroughputQ B δt Θ Ps τ η z1Cur z2Cur z1Cur z2Cur = Real.logb 2 (1 + Θ / 52) := by
    rw [scaThroughputQ_self, slackThroughput_canonical_eq, htp_cur_eq]
  have hsca_next_eq :
      scaThroughputQ B δt Θ Ps τ η z1Cur z2Cur z₁Next z₂Next = Real.logb 2 (1 + Θ / 52) + Δ := by
    rw [scaThroughputQ_def, Fin.sum_univ_two, hz1Next_eq]
    have hterm1 :
        theta2 Θ (η 1) Ps (z1Cur 1) (z2Cur 1) (z1Cur 1) (z₂Next 1) = Real.logb 2 (1 + Θ / 52) := by
      rw [hz2Next_1, ← hz2Cur_val 1, theta2_self, hz1Cur_val 1, hz2Cur_val 1, hη_eq 1]
      dsimp [Ps]; ring_nf
    have hterm0 :
        theta2 Θ (η 0) Ps (z1Cur 0) (z2Cur 0) (z1Cur 0) (z₂Next 0) =
          Real.logb 2 (1 + Θ / 52) + 2 * Δ := by
      rw [theta2_def, sub_self, mul_zero, zero_div, sub_zero, hz1Cur_val 0, hz2Cur_val 0,
        hz2Next_0, hη_eq 0]
      dsimp [Ps, Δ]
      have h52 : (52 : ℝ) + Θ ≠ 0 := by linarith only [hΘ.1]
      have hden : (17 : ℝ) * 26 + Θ * (1 / 2) * 17 ≠ 0 := by linarith only [hΘ.1]
      field_simp [hden, h52, hlog2_pos.ne']; ring
    rw [hterm0, hterm1]; simp_rw [hτ_eq]; dsimp [B, δt]; ring
  have hsca_up_eq : scaUplinkDataQ B δt ω0 Ps τ z1Cur z₁Next = 1 := by
    rw [hz1Next_eq, scaUplinkDataQ_self, slackUplinkData_canonical_eq, hup_cur]
  have hP12Q_next :
      IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η τ z1Cur z2Cur qNext
        z₁Next z₂Next := by
    refine (isP12QFeasible_iff ..).mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, htraj_next⟩
    · exact fun n ↦
        ⟨canonicalSlackZ1_pos α one_pos ws qNext n, canonicalSlackZ2_pos α one_pos wd qNext n⟩
    · intro n; rw [hz1Next_eq, hz1Cur_val n, hns_next n]; norm_num [α, H]
    · refine forall_fin_two ?_ ?_
      · rw [hz2Next_0, hnd_next0]; norm_num [α, H]
      · rw [hz2Next_1, hnd_next1]; norm_num [α, H]
    · rw [hsca_next_eq, hsca_up_eq]; dsimp [σ, S]; linarith only [htp_cur_hi, hΔ_lt]
    · rw [hsca_next_eq]; dsimp [S]; linarith only [htp_cur_lo, hΔ_pos]
    · intro n
      refine (((isCumulativeLEHEnergyFeasible_iff ..).mp heng_cur) n).trans
        (Finset.sum_le_sum fun i _ ↦ ?_)
      dsimp only [z1Cur]
      rw [hz1Next_eq, z1Tilde_self, lehHarvestedEnergy_def, canonicalSlackZ1_def]
      exact le_of_eq (by ring)
  have hsca_lt :
      scaThroughputQ B δt Θ Ps τ η z1Cur z2Cur z1Cur z2Cur <
        scaThroughputQ B δt Θ Ps τ η z1Cur z2Cur z₁Next z₂Next := by
    rw [hsca_self, hsca_next_eq]; linarith only [hΔ_pos]
  have htp_next_gt : 5 / 2 < totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos qNext) := by
    rw [totalThroughput_def, Fin.sum_univ_two, hns_next 0, hns_next 1, hnd_next0, hnd_next1,
      hpow2]
    simp_rw [Real.rpow_one, hτ_eq, hη_eq]; dsimp [B, δt, Ps, H]
    have harg0_eq : 1 + Θ * (1 / 2) * 17 / ((1 ^ 2 + 16) * (1 ^ 2 + 1)) = 1 + Θ / 4 := by ring
    have harg1_eq : 1 + Θ * (1 / 2) * 17 / ((1 ^ 2 + 16) * (1 ^ 2 + 25)) = 1 + Θ / 52 := by ring
    have hlog0 : 4 < Real.logb 2 (1 + Θ / 4) := by
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ 4) := by
            rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
        _ < Real.logb 2 (1 + Θ / 4) :=
            Real.logb_lt_logb one_lt_two (by norm_num) (by linarith only [hΘ.1])
    have hlog1 : 1 < Real.logb 2 (1 + Θ / 52) :=
      (Real.logb_self_eq_one one_lt_two).symm.trans_lt
        (Real.logb_lt_logb one_lt_two zero_lt_two (by linarith only [hΘ.1]))
    rw [harg0_eq, harg1_eq]; linarith only [hlog0, hlog1]
  have htp_lt :
      totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos qCur) <
        totalThroughput B δt Θ Ps α H ws wd τ η (activeSlotPos qNext) := by
    rw [htp_cur_eq]; linarith only [htp_cur_hi, htp_next_gt]
  have hnot_cache :
      ¬ IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ η (activeSlotPos qNext) := by
    rw [isCacheFeasible_iff, hup_next]; dsimp [σ, S]; linarith only [htp_next_gt]
  have hnot_p1 :
      ¬ IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF qNext η τ := fun h ↦
    hnot_cache ((isP1Feasible_iff ..).mp h).1
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hws_wd, hqI_qF, hP1_cur, hP12Q_next, hsca_lt, htp_lt, hnot_cache,
    hnot_p1⟩

/-- Concrete `N = 1` physical witness showing that a stationary fixed point `(q0, η0, τ0)` of
`IsAlg1IterateSeq` satisfying `∀ j, IsCacheFeasible ...` (every block subproblem uniquely
returns itself) need not be locally optimal for `\mathcal{P}_1`, refuting Proposition 1
(line 591). -/
theorem erratum_prop1_fixed_point_not_locally_optimal :
    ∃ (B δt ω0 σdSq Ps Pc μ α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
      (q0 : Fin 2 → HorizPos) (η0 τ0 z10 z20 : Fin 1 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < α ∧ 0 < H ∧
        0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧ ws ≠ wd ∧ qI ≠ qF ∧
        IsP1Feasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
          q0 η0 τ0 ∧
        IsAlg1IterateSeq B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
          (fun _ ↦ τ0) (fun _ ↦ η0) (fun _ ↦ q0) (fun _ ↦ z10) (fun _ ↦ z20) ∧
        (∀ j : ℕ, IsCacheFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps α H σ S ws wd
          ((fun _ ↦ τ0) j) ((fun _ ↦ η0) j) (activeSlotPos ((fun _ ↦ q0) j))) ∧
        (∀ (τ : Fin 1 → ℝ),
          IsP1TauFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S ws wd (activeSlotPos q0)
            η0 τ →
          totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd τ η0 (activeSlotPos q0) =
            totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd τ0 η0 (activeSlotPos q0) →
          τ = τ0) ∧
        (∀ (η : Fin 1 → ℝ),
          IsP11EtaFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps α H σ S ηmax ws wd (activeSlotPos q0)
            τ0 η0 η →
          varphi4 B δt τ0
            (fun n ↦ varphi1 (thetaFactor ω0 σdSq) Ps α H (activeSlotPos q0 n) ws wd) η =
            varphi4 B δt τ0
              (fun n ↦ varphi1 (thetaFactor ω0 σdSq) Ps α H (activeSlotPos q0 n) ws wd) η0 →
          η = η0) ∧
        (∀ (q : Fin 2 → HorizPos) (z₁ z₂ : Fin 1 → ℝ),
          IsP12QFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ws wd qI qF η0 τ0
            (canonicalSlackZ1 α H ws q0) (canonicalSlackZ2 α H wd q0) q z₁ z₂ →
          scaThroughputQ B δt (thetaFactor ω0 σdSq) Ps τ0 η0
            (canonicalSlackZ1 α H ws q0) (canonicalSlackZ2 α H wd q0) z₁ z₂ =
            scaThroughputQ B δt (thetaFactor ω0 σdSq) Ps τ0 η0
              (canonicalSlackZ1 α H ws q0) (canonicalSlackZ2 α H wd q0) z10 z20 →
          q = q0 ∧ z₁ = z10 ∧ z₂ = z20) ∧
        ∀ ε : ℝ, 0 < ε → ∃ (q' : Fin 2 → HorizPos) (η' τ' : Fin 1 → ℝ),
          (∀ i : Fin 2, ‖q' i - q0 i‖ < ε) ∧ (∀ n : Fin 1, |η' n - η0 n| < ε) ∧
            (∀ n : Fin 1, |τ' n - τ0 n| < ε) ∧
            IsP1Feasible B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
              q' η' τ' ∧
            totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd τ0 η0 (activeSlotPos q0) <
              totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd τ' η'
                (activeSlotPos q') := by
  let B : ℝ := 1; let δt : ℝ := 1; let ω0 : ℝ := 1
  let σdSq : ℝ := Real.exp (-Real.eulerMascheroniConstant) / 12
  let Θ : ℝ := thetaFactor ω0 σdSq
  let Ps : ℝ := 2; let Pc : ℝ := 1; let μ : ℝ := 1; let α : ℝ := 2; let H : ℝ := 1
  let σ : ℝ := 3 / 4; let S : ℝ := 1 / 3; let Vmax : ℝ := 2; let ηmax : ℝ := 1 / 2
  let ws : HorizPos := vec2 0 0; let wd : HorizPos := vec2 1 0
  let qI : HorizPos := vec2 0 0; let qF : HorizPos := vec2 1 0
  let q0 : Fin 2 → HorizPos := ![ws, wd]
  let η0 : Fin 1 → ℝ := fun _ ↦ 1 / 4; let τ0 : Fin 1 → ℝ := fun _ ↦ 1 / 4
  let z10 : Fin 1 → ℝ := canonicalSlackZ1 α H ws q0
  let z20 : Fin 1 → ℝ := canonicalSlackZ2 α H wd q0
  have hσdSq_pos : 0 < σdSq := div_pos (Real.exp_pos _) (by norm_num)
  have hΘ_eq : Θ = 12 := by
    dsimp [Θ, ω0, σdSq]; rw [thetaFactor_def]
    field_simp [(Real.exp_pos (-Real.eulerMascheroniConstant)).ne']
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have hws_wd : ws ≠ wd := vec2_ne_of_zero (by norm_num)
  have hqI_qF : qI ≠ qF := vec2_ne_of_zero (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns : ‖activeSlotPos q0 0 - ws‖ ^ 2 = 1 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 0 0‖ ^ 2 = 1
    exact norm_sq_vec2_sub_eq 1 0 0 0 1 (by norm_num)
  have hnd : ‖activeSlotPos q0 0 - wd‖ ^ 2 = 0 := by
    rw [activeSlotPos_apply]; change ‖vec2 1 0 - vec2 1 0‖ ^ 2 = 0
    exact norm_sq_vec2_sub_eq 1 0 1 0 0 (by norm_num)
  have hz10_val : z10 0 = 2 := by
    dsimp [z10, α, H]; rw [canonicalSlackZ1_def, hns, hpow2, Real.rpow_one]; norm_num
  have hz20_val : z20 0 = 1 := by
    dsimp [z20, α, H]; rw [canonicalSlackZ2_def, hnd, hpow2, Real.rpow_one]; norm_num
  have hcache0 : IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ0 η0 (activeSlotPos q0) := by
    rw [isCacheFeasible_iff, totalThroughput_def, totalUplinkData_def, Fin.sum_univ_one,
      Fin.sum_univ_one, hns, hnd, hpow2, Real.rpow_one, Real.rpow_one, hΘ_eq]
    dsimp [B, δt, ω0, Ps, H, σ, S, τ0, η0]
    norm_num [Real.logb_self_eq_one one_lt_two]; rw [hlog4]; norm_num
  have hdem0 : IsDemandFeasible B δt Θ Ps α H S ws wd τ0 η0 (activeSlotPos q0) := by
    rw [isDemandFeasible_iff, totalThroughput_def, Fin.sum_univ_one, hns, hnd, hpow2, Real.rpow_one,
      Real.rpow_one, hΘ_eq]
    dsimp [B, δt, Ps, H, S, τ0, η0]
    norm_num; rw [hlog4]; norm_num
  have heng0 : IsCumulativeLEHEnergyFeasible τ0 (activeSlotPos q0) δt Pc μ Ps ω0 α H ws :=
    IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible ((isSlotLEHEnergyFeasible_iff ..).mpr
      fun n ↦ by
        rw [Fin.eq_zero n, backcomEnergyConsumption_def, lehHarvestedEnergy_def, hns, hpow2,
          Real.rpow_one]
        norm_num [δt, Pc, μ, Ps, ω0, H, τ0])
  have htraj0 : IsTrajectoryFeasible q0 qI qF Vmax δt := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨fun n ↦ ?_, rfl, rfl⟩
    rw [Fin.eq_zero n, maxStepDist_def]
    change ‖vec2 1 0 - vec2 0 0‖ ≤ 2 * 1
    exact norm_vec2_sub_le 1 0 0 0 2 (by norm_num) (by norm_num) |>.trans (by norm_num)
  have hτ0_box : IsDTSBoxFeasible τ0 := (isDTSBoxFeasible_iff ..).mpr fun _ ↦ by norm_num [τ0]
  have hη0_box : IsBackscatterBoxFeasible ηmax η0 :=
    (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η0]⟩
  have hP1_0 : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q0 η0 τ0 :=
    (isP1Feasible_iff ..).mpr ⟨hcache0, hdem0, heng0, htraj0, hτ0_box, hη0_box⟩
  have hτ_le_quarter : ∀ τ : Fin 1 → ℝ,
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q0) η0 τ →
      τ 0 ≤ 1 / 4 := fun τ hτ ↦ by
    have hc := ((isCacheFeasible_iff ..).mp ((isP1TauFeasible_iff ..).mp hτ).1)
    rw [totalThroughput_def, totalUplinkData_def, Fin.sum_univ_one, Fin.sum_univ_one, hns, hnd,
      hpow2, Real.rpow_one, Real.rpow_one, hΘ_eq] at hc
    dsimp [B, δt, ω0, Ps, H, σ, S, η0] at hc
    norm_num [Real.logb_self_eq_one one_lt_two] at hc
    rw [hlog4] at hc
    linarith
  have hτ_opt : ∀ τ : Fin 1 → ℝ,
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q0) η0 τ →
      totalThroughput B δt Θ Ps α H ws wd τ η0 (activeSlotPos q0) ≤
        totalThroughput B δt Θ Ps α H ws wd τ0 η0 (activeSlotPos q0) := fun τ hτ ↦ by
    have hle := hτ_le_quarter τ hτ
    rw [totalThroughput_def, totalThroughput_def, Fin.sum_univ_one, Fin.sum_univ_one, hns, hnd,
      hpow2, Real.rpow_one, Real.rpow_one, hΘ_eq]
    dsimp [B, δt, Ps, H, τ0, η0]
    norm_num; rw [hlog4]; linarith
  have hτ_uniq : ∀ τ : Fin 1 → ℝ,
      IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q0) η0 τ →
      totalThroughput B δt Θ Ps α H ws wd τ η0 (activeSlotPos q0) =
        totalThroughput B δt Θ Ps α H ws wd τ0 η0 (activeSlotPos q0) →
      τ = τ0 := fun τ hτ heq ↦ by
    rw [totalThroughput_def, totalThroughput_def, Fin.sum_univ_one, Fin.sum_univ_one, hns, hnd,
      hpow2, Real.rpow_one, Real.rpow_one, hΘ_eq] at heq
    dsimp [B, δt, Ps, H, τ0, η0] at heq
    norm_num at heq
    ext n; rw [Fin.eq_zero n]; dsimp [τ0]; linarith
  have hφ1_eq : varphi1 Θ Ps α H (activeSlotPos q0 0) ws wd = 12 := by
    rw [varphi1_def, hns, hnd, hpow2, Real.rpow_one, Real.rpow_one, hΘ_eq]; norm_num [Ps, H]
  have hη_le_quarter : ∀ η : Fin 1 → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q0) τ0 η0 η →
      η 0 ≤ 1 / 4 := fun η hη ↦ by
    have htilde := ((isP11EtaFeasible_iff ..).mp hη).1
    rw [tildeRu_def, Fin.sum_univ_one, tildeRuSlot_def, varphi5Slot_def, hφ1_eq,
      totalUplinkData_def, Fin.sum_univ_one, hns, hpow2, Real.rpow_one] at htilde
    dsimp [B, δt, ω0, Ps, H, σ, S, τ0, η0] at htilde
    norm_num [Real.logb_self_eq_one one_lt_two] at htilde
    rw [hlog4] at htilde
    have hcoeff : 0 < (1 / 4 : ℝ) * 12 / (Real.log 2 * 4) :=
      div_pos (by norm_num) (mul_pos (Real.log_pos one_lt_two) (by norm_num))
    nlinarith
  have hη_opt : ∀ η : Fin 1 → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q0) τ0 η0 η →
      varphi4 B δt τ0 (fun n ↦ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd) η ≤
        varphi4 B δt τ0 (fun n ↦ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd) η0 := fun η hη ↦ by
    have hle := hη_le_quarter η hη
    have hη_nn := ((isBackscatterBoxFeasible_iff ..).mp
      ((isP11EtaFeasible_iff ..).mp hη).2.2).2 0 |>.1
    rw [varphi4_def, varphi4_def, Fin.sum_univ_one, Fin.sum_univ_one, hφ1_eq]
    dsimp [B, δt, τ0, η0]
    have hlog : Real.logb 2 (1 + 12 * η 0) ≤ Real.logb 2 (1 + 12 * (1 / 4)) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
    linarith
  have hη_uniq : ∀ η : Fin 1 → ℝ,
      IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q0) τ0 η0 η →
      varphi4 B δt τ0 (fun n ↦ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd) η =
        varphi4 B δt τ0 (fun n ↦ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd) η0 →
      η = η0 := fun η hη heq ↦ by
    have hle := hη_le_quarter η hη
    have hη_nn := ((isBackscatterBoxFeasible_iff ..).mp
      ((isP11EtaFeasible_iff ..).mp hη).2.2).2 0 |>.1
    rw [varphi4_def, varphi4_def, Fin.sum_univ_one, Fin.sum_univ_one, hφ1_eq] at heq
    dsimp [B, δt, τ0, η0] at heq
    have hlog_eq : Real.logb 2 (1 + 12 * η 0) = Real.logb 2 (1 + 12 * (1 / 4 : ℝ)) := by linarith
    have h_eq := Real.logb_injOn_pos one_lt_two (by linarith : (0 : ℝ) < 1 + 12 * η 0)
      (by norm_num : (0 : ℝ) < 1 + 12 * (1 / 4 : ℝ)) hlog_eq
    ext n; rw [Fin.eq_zero n]; dsimp [η0]; linarith
  have hq_force : ∀ (q : Fin 2 → HorizPos), IsTrajectoryFeasible q qI qF Vmax δt → q = q0 := by
    intro q hqT
    rcases (isTrajectoryFeasible_iff ..).mp hqT with ⟨_, h0, h1⟩
    funext i; fin_cases i
    · exact h0
    · exact h1
  have hq_opt_and_uniq : ∀ (q : Fin 2 → HorizPos) (z₁ z₂ : Fin 1 → ℝ),
      IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η0 τ0
        (canonicalSlackZ1 α H ws q0) (canonicalSlackZ2 α H wd q0) q z₁ z₂ →
      scaThroughputQ B δt Θ Ps τ0 η0 z10 z20 z₁ z₂ ≤
          scaThroughputQ B δt Θ Ps τ0 η0 z10 z20 z10 z20 ∧
        (scaThroughputQ B δt Θ Ps τ0 η0 z10 z20 z₁ z₂ =
            scaThroughputQ B δt Θ Ps τ0 η0 z10 z20 z10 z20 →
          q = q0 ∧ z₁ = z10 ∧ z₂ = z20) := fun q z₁ z₂ hQ ↦ by
    rcases (isP12QFeasible_iff ..).mp hQ with ⟨_, hq1, hq2, _, _, _, hqT⟩
    have hq_eq : q = q0 := hq_force q hqT
    have hz1_ge : 2 ≤ z₁ 0 := by
      have h1 := hq1 0
      rw [hq_eq, hns, hpow2, Real.rpow_one] at h1
      dsimp [H] at h1; linarith
    have hz2_ge : 1 ≤ z₂ 0 := by
      have h2 := hq2 0
      rw [hq_eq, hnd, hpow2, Real.rpow_one] at h2
      dsimp [H] at h2; linarith
    rw [scaThroughputQ_def, scaThroughputQ_def, Fin.sum_univ_one, Fin.sum_univ_one,
      theta2_self, theta2_def, hz10_val, hz20_val, hΘ_eq]
    dsimp [B, δt, Ps, τ0, η0]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have ht1 : 0 ≤ 12 * (1 / 4) * 2 * (z₁ 0 - 2) / (2 * (2 * 1 + 12 * (1 / 4) * 2) * Real.log 2) :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz1_ge)) (by positivity)
    have ht2 : 0 ≤ 12 * (1 / 4) * 2 * (z₂ 0 - 1) / (1 * (2 * 1 + 12 * (1 / 4) * 2) * Real.log 2) :=
      div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hz2_ge)) (by positivity)
    refine ⟨by linarith, fun heq ↦ ?_⟩
    have ht10 : 12 * (1 / 4) * 2 * (z₁ 0 - 2) / (2 * (2 * 1 + 12 * (1 / 4) * 2) * Real.log 2) = 0 :=
      by linarith
    have ht20 : 12 * (1 / 4) * 2 * (z₂ 0 - 1) / (1 * (2 * 1 + 12 * (1 / 4) * 2) * Real.log 2) = 0 :=
      by linarith
    have hz1_eq : z₁ 0 = 2 := by
      have hm := (div_eq_zero_iff.mp ht10).resolve_right (by positivity)
      linarith
    have hz2_eq : z₂ 0 = 1 := by
      have hm := (div_eq_zero_iff.mp ht20).resolve_right (by positivity)
      linarith
    refine ⟨hq_eq, ?_, ?_⟩
    · ext n; rw [Fin.eq_zero n, hz10_val, hz1_eq]
    · ext n; rw [Fin.eq_zero n, hz20_val, hz2_eq]
  have hStep0 : IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
      η0 q0 τ0 η0 q0 z10 z20 :=
    (isAlg1Step_iff ..).mpr ⟨((isP1Feasible_iff_isP1TauFeasible ..).mp hP1_0).1, hτ_opt,
      isP11EtaFeasible_self ((isP1EtaFeasible_iff ..).mpr ⟨hcache0, hdem0, hη0_box⟩), hη_opt,
      isP12QFeasible_self zero_lt_two one_pos ((isP1Feasible_iff_isP1QFeasible ..).mp hP1_0).1,
      fun q z₁ z₂ hQ ↦ (hq_opt_and_uniq q z₁ z₂ hQ).1⟩
  have hpert : ∀ ε : ℝ, 0 < ε → ∃ (q' : Fin 2 → HorizPos) (η' τ' : Fin 1 → ℝ),
      (∀ i : Fin 2, ‖q' i - q0 i‖ < ε) ∧ (∀ n : Fin 1, |η' n - η0 n| < ε) ∧
        (∀ n : Fin 1, |τ' n - τ0 n| < ε) ∧
        IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q' η' τ' ∧
        totalThroughput B δt Θ Ps α H ws wd τ0 η0 (activeSlotPos q0) <
          totalThroughput B δt Θ Ps α H ws wd τ' η' (activeSlotPos q') := by
    intro ε hε
    let f : ℝ → ℝ := fun d ↦ ((2 : ℝ) ^ (1 + 1 / (4 * (1 / 4 + d))) - 1) / 12
    have hf_cont : ContinuousAt f 0 := by
      have hden : (4 : ℝ) * (1 / 4 + 0) ≠ 0 := by norm_num
      have harg : ContinuousAt (fun d : ℝ ↦ 1 + 1 / (4 * (1 / 4 + d))) 0 :=
        continuousAt_const.add (continuousAt_const.div
          (continuousAt_const.mul (continuousAt_const.add continuousAt_id)) hden)
      exact ((continuousAt_const.rpow harg (by left; norm_num)).sub continuousAt_const).div_const
        12
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hf_cont ε hε
    let δ : ℝ := min (1 / 4) (min (ε / 2) (δ₁ / 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (half_pos hε) (half_pos hδ₁_pos))
    have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_lt_ε : δ < ε := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have hδ_lt_δ₁ : δ < δ₁ :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    let τ' : Fin 1 → ℝ := fun _ ↦ 1 / 4 + δ
    let η' : Fin 1 → ℝ := fun _ ↦ f δ
    have hf0 : f 0 = 1 / 4 := by
      dsimp [f]; norm_num [show (1 : ℝ) + 1 / (4 * (1 / 4)) = (2 : ℝ) by norm_num]
    have hη'_close : |η' 0 - η0 0| < ε := by
      have hdist : dist (f δ) (f 0) < ε := hδ₁ (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using
        hδ_lt_δ₁)
      simpa [Real.dist_eq, η', η0, hf0] using hdist
    have hexp_lt2 : 1 + 1 / (4 * (1 / 4 + δ)) < 2 := by
      have h4 : 1 < 4 * (1 / 4 + δ) := by linarith
      have hdiv : 1 / (4 * (1 / 4 + δ)) < 1 := (div_lt_one (by linarith)).mpr h4
      linarith
    have hexp_gt1 : 1 < 1 + 1 / (4 * (1 / 4 + δ)) := by
      have h4 : 0 < 4 * (1 / 4 + δ) := by linarith
      linarith [div_pos zero_lt_one h4]
    have h2_lo : (2 : ℝ) < (2 : ℝ) ^ (1 + 1 / (4 * (1 / 4 + δ))) := by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_gt1
    have h2_hi : (2 : ℝ) ^ (1 + 1 / (4 * (1 / 4 + δ))) < 4 := by
      have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_lt2
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at hlt
      exact hlt
    have hη'_box_val : 0 ≤ η' 0 ∧ η' 0 ≤ ηmax := by
      dsimp [η', f, ηmax]; constructor <;> linarith
    have hrate_d' : Real.logb 2 (1 + 12 * η' 0) = 1 + 1 / (4 * (1 / 4 + δ)) := by
      have h12 : 1 + 12 * η' 0 = (2 : ℝ) ^ (1 + 1 / (4 * (1 / 4 + δ))) := by
        dsimp [η', f]; ring
      rw [h12, Real.logb_rpow zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)]
    have htp'_val : totalThroughput B δt Θ Ps α H ws wd τ' η' (activeSlotPos q0) = 1 / 2 + δ := by
      rw [totalThroughput_def, Fin.sum_univ_one, hns, hnd, hpow2, Real.rpow_one, Real.rpow_one,
        hΘ_eq]
      dsimp [B, δt, Ps, H, τ']
      have harg : 1 + 12 * η' 0 * 2 / ((1 ^ 2 + 1) * (1 ^ 2 + 0)) = 1 + 12 * η' 0 := by ring
      rw [harg, hrate_d']
      field_simp [(by linarith : (1 / 4 : ℝ) + δ ≠ 0)]; ring
    have htp0_val : totalThroughput B δt Θ Ps α H ws wd τ0 η0 (activeSlotPos q0) = 1 / 2 := by
      rw [totalThroughput_def, Fin.sum_univ_one, hns, hnd, hpow2, Real.rpow_one, Real.rpow_one,
        hΘ_eq]
      dsimp [B, δt, Ps, H, τ0, η0]
      norm_num; rw [hlog4]; norm_num
    have hcache' : IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd τ' η' (activeSlotPos q0) := by
      rw [isCacheFeasible_iff, htp'_val, totalUplinkData_def, Fin.sum_univ_one, hns, hpow2,
        Real.rpow_one]
      dsimp [B, δt, ω0, Ps, H, σ, S, τ']
      norm_num [Real.logb_self_eq_one one_lt_two]; linarith
    have hdem' : IsDemandFeasible B δt Θ Ps α H S ws wd τ' η' (activeSlotPos q0) := by
      rw [isDemandFeasible_iff, htp'_val]; dsimp [S]; linarith
    have heng' : IsCumulativeLEHEnergyFeasible τ' (activeSlotPos q0) δt Pc μ Ps ω0 α H ws :=
      IsSlotLEHEnergyFeasible.isCumulativeLEHEnergyFeasible ((isSlotLEHEnergyFeasible_iff ..).mpr
        fun n ↦ by
          rw [Fin.eq_zero n, backcomEnergyConsumption_def, lehHarvestedEnergy_def, hns, hpow2,
            Real.rpow_one]
          dsimp [δt, Pc, μ, Ps, ω0, H, τ']; linarith)
    have hτ'_box : IsDTSBoxFeasible τ' := (isDTSBoxFeasible_iff ..).mpr fun n ↦ by
      rw [Fin.eq_zero n]; dsimp [τ']; constructor <;> linarith
    have hη'_box : IsBackscatterBoxFeasible ηmax η' :=
      (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩,
        fun n ↦ by rw [Fin.eq_zero n]; exact hη'_box_val⟩
    exact ⟨q0, η', τ', fun i ↦ by simpa using hε, fun n ↦ by rw [Fin.eq_zero n]; exact hη'_close,
      fun n ↦ by rw [Fin.eq_zero n]; dsimp [τ', τ0]; simpa [abs_of_pos hδ_pos] using hδ_lt_ε,
      (isP1Feasible_iff ..).mpr ⟨hcache', hdem', heng', htraj0, hτ'_box, hη'_box⟩,
      by linarith [htp'_val, htp0_val]⟩
  exact ⟨B, δt, ω0, σdSq, Ps, Pc, μ, α, H, σ, S, Vmax, ηmax, ws, wd, qI, qF, q0, η0, τ0,
    z10, z20, by norm_num, by norm_num, by norm_num, hσdSq_pos, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hws_wd, hqI_qF, hP1_0,
    (isAlg1IterateSeq_iff ..).mpr ⟨hP1_0, fun _ ↦ hStep0⟩, fun _ ↦ hcache0, hτ_uniq, hη_uniq,
    fun q z₁ z₂ hQ ↦ (hq_opt_and_uniq q z₁ z₂ hQ).2, hpert⟩

/-- Concrete `N = 2` physical witness showing that even when `IsAlg1IterateSeq` satisfies
`∀ j, IsCacheFeasible ...` and the objective sequence converges, the iterate sequence `(τ j)` can
oscillate and fail to converge, refuting Proposition 1 (line 591). -/
theorem erratum_prop1_iterates_fail_to_converge :
    ∃ (B δt ω0 σdSq Ps Pc μ α H σ S Vmax ηmax : ℝ) (ws wd qI qF : HorizPos)
      (τ η : ℕ → Fin 2 → ℝ) (q : ℕ → Fin 3 → HorizPos) (z₁ z₂ : ℕ → Fin 2 → ℝ),
      0 < B ∧ 0 < δt ∧ 0 < ω0 ∧ 0 < σdSq ∧ 0 < Ps ∧ 0 < Pc ∧ 0 < μ ∧ 0 < α ∧ 0 < H ∧
        0 < σ ∧ σ ≤ 1 ∧ 0 < S ∧ 0 < Vmax ∧ 0 < ηmax ∧ ηmax < 1 ∧ ws ≠ wd ∧ qI ≠ qF ∧
        IsAlg1IterateSeq B δt ω0 (thetaFactor ω0 σdSq) Ps Pc μ α H σ S Vmax ηmax
          ws wd qI qF τ η q z₁ z₂ ∧
        (∀ j : ℕ, IsCacheFeasible B δt ω0 (thetaFactor ω0 σdSq) Ps α H σ S
          ws wd (τ j) (η j) (activeSlotPos (q j))) ∧
        (∃ L : ℝ, Tendsto
          (fun j : ℕ ↦
            totalThroughput B δt (thetaFactor ω0 σdSq) Ps α H ws wd (τ j) (η j)
              (activeSlotPos (q j)))
          atTop (𝓝 L)) ∧
        ¬ ∃ τLim : Fin 2 → ℝ, Tendsto τ atTop (𝓝 τLim) := by
  let B : ℝ := 1; let δt : ℝ := 1; let ω0 : ℝ := 1; let σdSq : ℝ := 1
  let Θ : ℝ := thetaFactor ω0 σdSq
  let Ps : ℝ := 12; let Pc : ℝ := 4; let μ : ℝ := 1; let α : ℝ := 2; let H : ℝ := 1
  let σ : ℝ := 1 / 2; let S : ℝ := 1 / 4; let Vmax : ℝ := 2; let ηmax : ℝ := 1 / 2
  let ws : HorizPos := vec2 3 1; let wd : HorizPos := vec2 3 (-1)
  let qI : HorizPos := vec2 0 0; let qF : HorizPos := vec2 4 0
  let q0 : Fin 3 → HorizPos := ![vec2 0 0, vec2 2 0, vec2 4 0]
  let η0 : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let τEven : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let τOdd : Fin 2 → ℝ := ![0, 1]
  let τ : ℕ → Fin 2 → ℝ := fun j ↦ if Even j then τEven else τOdd
  let z10 : Fin 2 → ℝ := canonicalSlackZ1 α H ws q0
  let z20 : Fin 2 → ℝ := canonicalSlackZ2 α H wd q0
  have hΘ : 1 / 2 < Θ ∧ Θ < 2 / 3 := by
    dsimp [Θ, ω0, σdSq]; rw [thetaFactor_def]
    simp only [one_pow, mul_one, div_one]; exact exp_neg_euler_bounds
  have hΘ_pos : 0 < Θ := by linarith [hΘ.1]
  have hws_wd : ws ≠ wd := vec2_ne_of_one (by norm_num)
  have hqI_qF : qI ≠ qF := vec2_ne_of_zero (by norm_num)
  have hpow2 : (2 : ℝ) / 2 = 1 := by norm_num
  have hns : ∀ n : Fin 2, ‖activeSlotPos q0 n - ws‖ ^ 2 = 2 := forall_fin_two
    (by rw [activeSlotPos_apply]; change ‖vec2 2 0 - vec2 3 1‖ ^ 2 = 2
        exact norm_sq_vec2_sub_eq 2 0 3 1 2 (by norm_num))
    (by rw [activeSlotPos_apply]; change ‖vec2 4 0 - vec2 3 1‖ ^ 2 = 2
        exact norm_sq_vec2_sub_eq 4 0 3 1 2 (by norm_num))
  have hnd : ∀ n : Fin 2, ‖activeSlotPos q0 n - wd‖ ^ 2 = 2 := forall_fin_two
    (by rw [activeSlotPos_apply]; change ‖vec2 2 0 - vec2 3 (-1)‖ ^ 2 = 2
        exact norm_sq_vec2_sub_eq 2 0 3 (-1) 2 (by norm_num))
    (by rw [activeSlotPos_apply]; change ‖vec2 4 0 - vec2 3 (-1)‖ ^ 2 = 2
        exact norm_sq_vec2_sub_eq 4 0 3 (-1) 2 (by norm_num))
  have hz10_val : ∀ n : Fin 2, z10 n = 3 := fun n ↦ by
    dsimp [z10, α, H]; rw [canonicalSlackZ1_def, hns n, hpow2, Real.rpow_one]; norm_num
  have hz20_val : ∀ n : Fin 2, z20 n = 3 := fun n ↦ by
    dsimp [z20, α, H]; rw [canonicalSlackZ2_def, hnd n, hpow2, Real.rpow_one]; norm_num
  have htraj0 : IsTrajectoryFeasible q0 qI qF Vmax δt := by
    rw [isTrajectoryFeasible_iff]
    refine ⟨forall_fin_two ?_ ?_, rfl, rfl⟩
    · rw [maxStepDist_def]; change ‖vec2 2 0 - vec2 0 0‖ ≤ 2 * 1
      exact norm_vec2_sub_le 2 0 0 0 2 (by norm_num) (by norm_num) |>.trans (by norm_num)
    · rw [maxStepDist_def]; change ‖vec2 4 0 - vec2 2 0‖ ≤ 2 * 1
      exact norm_vec2_sub_le 4 0 2 0 2 (by norm_num) (by norm_num) |>.trans (by norm_num)
  have hq_force : ∀ q : Fin 3 → HorizPos, IsTrajectoryFeasible q qI qF Vmax δt → q = q0 := by
    intro q hqT
    rcases (isTrajectoryFeasible_iff ..).mp hqT with ⟨hstep, h0, h2⟩
    have hs0 := hstep 0; have hs1 := hstep 1
    rw [maxStepDist_def] at hs0 hs1
    have hsq0 : ‖q 1 - q 0‖ ^ 2 ≤ 4 := by
      have : ‖q 1 - q 0‖ ≤ 2 := by simpa [Vmax, δt] using hs0
      nlinarith [norm_nonneg (q 1 - q 0)]
    have hsq1 : ‖q 2 - q 1‖ ^ 2 ≤ 4 := by
      have : ‖q 2 - q 1‖ ≤ 2 := by simpa [Vmax, δt] using hs1
      nlinarith [norm_nonneg (q 2 - q 1)]
    rw [EuclideanSpace.norm_sq_eq] at hsq0 hsq1
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hsq0 hsq1
    have h2' : q 2 = qF := h2
    rw [h0] at hsq0; rw [h2'] at hsq1
    have hqI0 : qI 0 = 0 := by simp [qI]
    have hqI1 : qI 1 = 0 := by simp [qI]
    have hqF0 : qF 0 = 4 := by simp [qF]
    have hqF1 : qF 1 = 0 := by simp [qF]
    rw [hqI0, hqI1] at hsq0; rw [hqF0, hqF1] at hsq1
    have hq1_zero : (q 1 0 - 2) ^ 2 + (q 1 1) ^ 2 ≤ 0 := by linarith
    have hq1_x : q 1 0 = 2 := by nlinarith [sq_nonneg (q 1 1)]
    have hq1_y : q 1 1 = 0 := by nlinarith [sq_nonneg (q 1 0 - 2)]
    funext i; fin_cases i
    · exact h0
    · ext j; fin_cases j <;> simp [q0, hq1_x, hq1_y]
    · exact h2'
  have hη0_box : IsBackscatterBoxFeasible ηmax η0 :=
    (isBackscatterBoxFeasible_iff ..).mpr ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num [η0]⟩
  have hRd_const : ∀ t : Fin 2 → ℝ,
      totalThroughput B δt Θ Ps α H ws wd t η0 (activeSlotPos q0) =
        (t 0 + t 1) * Real.logb 2 (1 + 2 * Θ / 3) := fun t ↦ by
    rw [totalThroughput_def, Fin.sum_univ_two, hns 0, hns 1, hnd 0, hnd 1, hpow2, Real.rpow_one]
    dsimp [B, δt, Ps, H, η0]
    have harg : 1 + Θ * (1 / 2) * 12 / ((1 ^ 2 + 2) * (1 ^ 2 + 2)) = 1 + 2 * Θ / 3 := by ring
    rw [harg]; ring
  have hRu_const : ∀ t : Fin 2 → ℝ,
      totalUplinkData B δt ω0 Ps α H ws t (activeSlotPos q0) = (t 0 + t 1) * Real.logb 2 5 :=
    fun t ↦ by
      rw [totalUplinkData_def, Fin.sum_univ_two, hns 0, hns 1, hpow2, Real.rpow_one]
      dsimp [B, δt, ω0, Ps, H]
      have h5 : (1 + 1 * 12 / (1 ^ 2 + 2) : ℝ) = 5 := by norm_num
      rw [h5]; ring
  have hRd_lo : 1 / 4 < Real.logb 2 (1 + 2 * Θ / 3) := by
    have hpow : Real.logb 2 2 < Real.logb 2 ((4 / 3 : ℝ) ^ 4) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    rw [Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hpow; push_cast at hpow
    have hlt : Real.logb 2 (4 / 3) < Real.logb 2 (1 + 2 * Θ / 3) :=
      Real.logb_lt_logb one_lt_two (by norm_num) (by linarith [hΘ.1])
    linarith
  have hRd_lt_Ru : Real.logb 2 (1 + 2 * Θ / 3) < Real.logb 2 5 :=
    Real.logb_lt_logb one_lt_two (by linarith [hΘ.1]) (by linarith [hΘ.2])
  have hχ1 : ∀ n : Fin 2, chi1 μ δt ω0 Ps α H (activeSlotPos q0 n) ws = 4 := fun n ↦ by
    rw [chi1_def, hns n, hpow2, Real.rpow_one]; norm_num [μ, δt, ω0, Ps, H]
  have hGood : ∀ t : Fin 2 → ℝ, 0 ≤ t 0 → t 0 ≤ 1 / 2 → 0 ≤ t 1 → t 1 ≤ 1 → t 0 + t 1 = 1 →
      IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q0 η0 t ∧
        (∀ τ' : Fin 2 → ℝ,
          IsP1TauFeasible B δt ω0 Θ Ps Pc μ α H σ S ws wd (activeSlotPos q0) η0 τ' →
          totalThroughput B δt Θ Ps α H ws wd τ' η0 (activeSlotPos q0) ≤
            totalThroughput B δt Θ Ps α H ws wd t η0 (activeSlotPos q0)) := by
    intro t ht0_nn ht0_le ht1_nn ht1_le hsum
    have hcache : IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd t η0 (activeSlotPos q0) := by
      rw [isCacheFeasible_iff, hRd_const, hRu_const, hsum]; dsimp [σ, S]; linarith
    have hdem : IsDemandFeasible B δt Θ Ps α H S ws wd t η0 (activeSlotPos q0) := by
      rw [isDemandFeasible_iff, hRd_const, hsum]; dsimp [S]; linarith
    have heng : IsCumulativeLEHEnergyFeasible t (activeSlotPos q0) δt Pc μ Ps ω0 α H ws := by
      rw [isCumulativeLEHEnergyFeasible_iff]
      refine forall_fin_two ?_ ?_
      · have hIic0 : Finset.Iic (0 : Fin 2) = {0} := by decide
        rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, backcomEnergyConsumption_def,
          lehHarvestedEnergy_eq_chi1_mul, hχ1 0]
        dsimp [δt, Pc]; linarith
      · have hIic1 : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
        rw [hIic1, Fin.sum_univ_two, Fin.sum_univ_two, backcomEnergyConsumption_def,
          backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul,
          lehHarvestedEnergy_eq_chi1_mul, hχ1 0, hχ1 1]
        dsimp [δt, Pc]; linarith
    have hbox : IsDTSBoxFeasible t := (isDTSBoxFeasible_iff ..).mpr
      (forall_fin_two ⟨ht0_nn, by linarith⟩ ⟨ht1_nn, ht1_le⟩)
    refine ⟨(isP1Feasible_iff ..).mpr ⟨hcache, hdem, heng, htraj0, hbox, hη0_box⟩, fun τ' hτ' ↦ ?_⟩
    have h1 := ((isCumulativeLEHEnergyFeasible_iff ..).mp
      ((isP1TauFeasible_iff ..).mp hτ').2.2.1) 1
    have hIic1 : Finset.Iic (1 : Fin 2) = Finset.univ := by decide
    rw [hIic1, Fin.sum_univ_two, Fin.sum_univ_two, backcomEnergyConsumption_def,
      backcomEnergyConsumption_def, lehHarvestedEnergy_eq_chi1_mul, lehHarvestedEnergy_eq_chi1_mul,
      hχ1 0, hχ1 1] at h1
    have hτ'_sum : τ' 0 + τ' 1 ≤ 1 := by dsimp [δt, Pc] at h1; linarith
    rw [hRd_const, hRd_const, hsum]
    have hRd_pos : 0 < Real.logb 2 (1 + 2 * Θ / 3) := by linarith
    nlinarith
  have hStep_pair : ∀ tCur tNext : Fin 2 → ℝ,
      (0 ≤ tCur 0 ∧ tCur 0 ≤ 1 / 2 ∧ 0 ≤ tCur 1 ∧ tCur 1 ≤ 1 ∧ tCur 0 + tCur 1 = 1) →
      (0 ≤ tNext 0 ∧ tNext 0 ≤ 1 / 2 ∧ 0 ≤ tNext 1 ∧ tNext 1 ≤ 1 ∧ tNext 0 + tNext 1 = 1) →
      IsAlg1Step B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
        η0 q0 tNext η0 q0 z10 z20 := by
    intro tCur tNext htCur htNext
    obtain ⟨hP1_next, hTau_opt⟩ :=
      hGood tNext htNext.1 htNext.2.1 htNext.2.2.1 htNext.2.2.2.1 htNext.2.2.2.2
    have hφ1_nn : ∀ n : Fin 2, 0 ≤ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd := fun n ↦
      varphi1_nonneg hΘ_pos.le (by norm_num) _ _ _
    have hη_opt : ∀ η' : Fin 2 → ℝ,
        IsP11EtaFeasible B δt ω0 Θ Ps α H σ S ηmax ws wd (activeSlotPos q0) tNext η0 η' →
        varphi4 B δt tNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd) η' ≤
          varphi4 B δt tNext (fun n ↦ varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd) η0 := by
      intro η' hη'
      have hη'_box := ((isBackscatterBoxFeasible_iff ..).mp
        ((isP11EtaFeasible_iff ..).mp hη').2.2).2
      rw [varphi4_def, varphi4_def, Fin.sum_univ_two, Fin.sum_univ_two]
      have hle_slot : ∀ n : Fin 2,
          tNext n * δt * Real.logb 2 (1 + varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd * η' n) ≤
            tNext n * δt *
              Real.logb 2 (1 + varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd * η0 n) := by
        intro n
        have hn_nn : 0 ≤ tNext n := by fin_cases n <;> [exact htNext.1; exact htNext.2.2.1]
        have harg_pos : 0 < 1 + varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd * η' n :=
          add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (hφ1_nn n) (hη'_box n).1)
        have harg_le : 1 + varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd * η' n ≤
            1 + varphi1 Θ Ps α H (activeSlotPos q0 n) ws wd * η0 n := by
          have hle_η : η' n ≤ η0 n := by simpa [η0, ηmax] using (hη'_box n).2
          gcongr; exact hφ1_nn n
        exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two harg_pos harg_le)
          (mul_nonneg hn_nn zero_le_one)
      linarith [hle_slot 0, hle_slot 1]
    have hq_opt : ∀ (q' : Fin 3 → HorizPos) (z₁' z₂' : Fin 2 → ℝ),
        IsP12QFeasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ws wd qI qF η0 tNext z10 z20 q' z₁' z₂' →
        scaThroughputQ B δt Θ Ps tNext η0 z10 z20 z₁' z₂' ≤
          scaThroughputQ B δt Θ Ps tNext η0 z10 z20 z10 z20 := by
      intro q' z₁' z₂' hQ
      rcases (isP12QFeasible_iff ..).mp hQ with ⟨_, hq1, hq2, _, _, _, hqT⟩
      have hq_eq : q' = q0 := hq_force q' hqT
      have hz_ge : ∀ n : Fin 2, 3 ≤ z₁' n ∧ 3 ≤ z₂' n := fun n ↦ by
        have h1 := hq1 n; have h2 := hq2 n
        rw [hq_eq, hns n, hpow2, Real.rpow_one] at h1
        rw [hq_eq, hnd n, hpow2, Real.rpow_one] at h2
        dsimp [H] at h1 h2; exact ⟨by linarith, by linarith⟩
      rw [scaThroughputQ_def, scaThroughputQ_def, Fin.sum_univ_two, Fin.sum_univ_two]
      have hslot : ∀ n : Fin 2,
          tNext n * δt * theta2 Θ (η0 n) Ps (z10 n) (z20 n) (z₁' n) (z₂' n) ≤
            tNext n * δt * theta2 Θ (η0 n) Ps (z10 n) (z20 n) (z10 n) (z20 n) := fun n ↦ by
        have hn_nn : 0 ≤ tNext n := by fin_cases n <;> [exact htNext.1; exact htNext.2.2.1]
        rw [theta2_self, theta2_def, hz10_val n, hz20_val n]
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hΘ_nn' : 0 ≤ Θ * η0 n * Ps := by dsimp [η0, Ps]; positivity
        have ht1 : 0 ≤ Θ * η0 n * Ps * (z₁' n - 3) /
            (3 * (3 * 3 + Θ * η0 n * Ps) * Real.log 2) :=
          div_nonneg (mul_nonneg hΘ_nn' (sub_nonneg.mpr (hz_ge n).1)) (by positivity)
        have ht2 : 0 ≤ Θ * η0 n * Ps * (z₂' n - 3) /
            (3 * (3 * 3 + Θ * η0 n * Ps) * Real.log 2) :=
          div_nonneg (mul_nonneg hΘ_nn' (sub_nonneg.mpr (hz_ge n).2)) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn_nn zero_le_one)
      linarith [hslot 0, hslot 1]
    exact (isAlg1Step_iff ..).mpr ⟨((isP1Feasible_iff_isP1TauFeasible ..).mp hP1_next).1, hTau_opt,
      isP11EtaFeasible_self ((isP1EtaFeasible_iff ..).mpr
        ⟨((isP1Feasible_iff ..).mp hP1_next).1, ((isP1Feasible_iff ..).mp hP1_next).2.1,
          hη0_box⟩), hη_opt,
      isP12QFeasible_self zero_lt_two one_pos ((isP1Feasible_iff_isP1QFeasible ..).mp hP1_next).1,
      hq_opt⟩
  have hEven_prop : 0 ≤ τEven 0 ∧ τEven 0 ≤ 1 / 2 ∧ 0 ≤ τEven 1 ∧ τEven 1 ≤ 1 ∧
      τEven 0 + τEven 1 = 1 := by norm_num [τEven]
  have hOdd_prop : 0 ≤ τOdd 0 ∧ τOdd 0 ≤ 1 / 2 ∧ 0 ≤ τOdd 1 ∧ τOdd 1 ≤ 1 ∧
      τOdd 0 + τOdd 1 = 1 := by norm_num [τOdd]
  have hτ_prop : ∀ j : ℕ, 0 ≤ τ j 0 ∧ τ j 0 ≤ 1 / 2 ∧ 0 ≤ τ j 1 ∧ τ j 1 ≤ 1 ∧
      τ j 0 + τ j 1 = 1 := fun j ↦ by
    dsimp [τ]; split_ifs with h <;> [exact hEven_prop; exact hOdd_prop]
  have hτ_0 : τ 0 = τEven := by simp [τ]
  have hP1_0 : IsP1Feasible B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF q0 η0 (τ 0) := by
    rw [hτ_0]
    exact (hGood τEven hEven_prop.1 hEven_prop.2.1 hEven_prop.2.2.1 hEven_prop.2.2.2.1
      hEven_prop.2.2.2.2).1
  have hSeq : IsAlg1IterateSeq B δt ω0 Θ Ps Pc μ α H σ S Vmax ηmax ws wd qI qF
      τ (fun _ ↦ η0) (fun _ ↦ q0) (fun _ ↦ z10) (fun _ ↦ z20) :=
    (isAlg1IterateSeq_iff ..).mpr ⟨hP1_0, fun j ↦ hStep_pair (τ j) (τ (j + 1)) (hτ_prop j)
      (hτ_prop (j + 1))⟩
  have hCache_all : ∀ j : ℕ, IsCacheFeasible B δt ω0 Θ Ps α H σ S ws wd (τ j) η0
      (activeSlotPos q0) := fun j ↦
    ((isP1Feasible_iff ..).mp (hGood (τ j) (hτ_prop j).1 (hτ_prop j).2.1 (hτ_prop j).2.2.1
      (hτ_prop j).2.2.2.1 (hτ_prop j).2.2.2.2).1).1
  have hObj_const : (fun j : ℕ ↦ totalThroughput B δt Θ Ps α H ws wd (τ j) η0
      (activeSlotPos q0)) = fun _ ↦ Real.logb 2 (1 + 2 * Θ / 3) := by
    ext j; rw [hRd_const, (hτ_prop j).2.2.2.2, one_mul]
  have hNoLim : ¬ ∃ τLim : Fin 2 → ℝ, Tendsto τ atTop (𝓝 τLim) := by
    rintro ⟨τLim, hLim⟩
    have h0 : Tendsto (fun j : ℕ ↦ τ j 0) atTop (𝓝 (τLim 0)) :=
      (continuous_apply (0 : Fin 2)).continuousAt.tendsto.comp hLim
    have hEven_lim : Tendsto (fun k : ℕ ↦ τ (2 * k) 0) atTop (𝓝 (τLim 0)) :=
      h0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hOdd_lim : Tendsto (fun k : ℕ ↦ τ (2 * k + 1) 0) atTop (𝓝 (τLim 0)) :=
      h0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hEven_val : (fun k : ℕ ↦ τ (2 * k) 0) = fun _ ↦ (1 / 2 : ℝ) := by
      ext k; dsimp [τ]; simp [even_two_mul k, τEven]
    have hOdd_val : (fun k : ℕ ↦ τ (2 * k + 1) 0) = fun _ ↦ (0 : ℝ) := by
      ext k; dsimp [τ]; simp [Nat.not_even_two_mul_add_one k, τOdd]
    rw [hEven_val] at hEven_lim
    rw [hOdd_val] at hOdd_lim
    have heq1 := tendsto_nhds_unique hEven_lim tendsto_const_nhds
    have heq2 := tendsto_nhds_unique hOdd_lim tendsto_const_nhds
    linarith
  exact ⟨B, δt, ω0, σdSq, Ps, Pc, μ, α, H, σ, S, Vmax, ηmax, ws, wd, qI, qF, τ, fun _ ↦ η0,
    fun _ ↦ q0, fun _ ↦ z10, fun _ ↦ z20, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hws_wd, hqI_qF, hSeq, hCache_all,
    ⟨Real.logb 2 (1 + 2 * Θ / 3), by rw [hObj_const]; exact tendsto_const_nhds⟩, hNoLim⟩

end ErrataSCABackscatterAndTrajectory

end Papers.arxiv_2011_07955
