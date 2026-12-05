module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Cai, Ming-Min Zhao, Kaidi Xu, Rui
   Zhang, "Intelligent Reflecting Surface Aided Full-Duplex Communication: Passive Beamforming
   and Deployment Design", arXiv:2012.07218 (v1), https://arxiv.org/abs/2012.07218, DOI:
   https://doi.org/10.1109/TWC.2021.3095939. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07218.SystemModel

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic FD vs. HD Power Comparisons and Deployment Bounds

Formalizes all deterministic power-consumption comparisons in Section III-A and deterministic
deployment bounds in Section III-B (together with the deterministic steps of Appendices A, B,
and C) of Cai, Zhao, Xu, and Zhang (`arXiv:2012.07218v1`), proved under standard Lean axioms:

1. **Case 1 FD vs. HD comparison**: threshold `U1`, scaled difference bound
   `U1_sub_le_scaled_diff`, and deterministic sufficiency theorems `theorem1_deterministic`,
   `theorem1_deterministic_le_tildeL1`, and `theorem1_deterministic_weightedPower`.
2. **No-IRS FD vs. HD benchmark**: reduced no-IRS objectives `LNoIRS` and `tildeLNoIRS`,
   consistency with zero-element Case 1 channels, and exact equivalence `remark1_noIRS_iff`.
3. **Cases 2 and 3 FD vs. HD comparisons**: optimal power elimination and CGM optimality for
   Cases 2 and 3, thresholds `U2` and `U3`, and deterministic sufficiency theorems
   `theorem2_deterministic`, `theorem2_deterministic_le_tildeL2`, `case3_deterministic`, and
   `case3_deterministic_le_tildeL3`.
4. **Deployment comparison bounds**: Case 1 upper bound `tildeU1` (`theorem3_upperBound`) and
   strict uniform positive lower bounds `case2_lowerBound` and `case3_lowerBound` for
   centralized deployments.

## Main declarations

- `Papers.arxiv_2012_07218.U1`, `theorem1_deterministic`, `theorem1_deterministic_le_tildeL1`.
- `Papers.arxiv_2012_07218.LNoIRS`, `tildeLNoIRS`, `remark1_noIRS_iff`.
- `Papers.arxiv_2012_07218.U2`, `optPowers_le_of_isFeasibleFD2`, `isFeasibleFD2_optPowers`,
  `theorem2_deterministic`, `theorem2_deterministic_le_tildeL2`.
- `Papers.arxiv_2012_07218.U3`, `optPowers_le_of_isFeasibleFD3`, `isFeasibleFD3_optPowers`,
  `case3_deterministic`, `case3_deterministic_le_tildeL3`.
- `Papers.arxiv_2012_07218.tildeU1`, `theorem3_upperBound`, `case2_lowerBound`,
  `case3_lowerBound`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{theorem_1}`, `\label{proof_of_The1}` (`eq:64`):
  `U1`, `U1_sub_le_scaled_diff`, `theorem1_deterministic`, `theorem1_deterministic_le_tildeL1`.
- `\label{condition3}`: `LNoIRS`, `tildeLNoIRS`, `remark1_noIRS_iff`.
- `\label{theorem_2}`, `\label{appendixA}`
  (`eq:differentcase1`): `U2`, `U2_sub_le_scaled_diff`, `theorem2_deterministic`,
  `theorem2_deterministic_le_tildeL2`.
- `\label{powerconsumption2222}` (Section III-A.3): `U3`, `case3_deterministic`,
  `case3_deterministic_le_tildeL3`.
- `\label{Theorem_3}`, `\label{appendixBB}` (`powerconsumption3`),
  `\label{powerconsumption2}`: `tildeU1`, `theorem3_upperBound`, `case2_lowerBound`,
  `case3_lowerBound`.

## Formalization Notes

None in the deterministic bounds formalized here; see `README.md#formalization-notes` for
asymptotic notes in Section III.
-/

@[expose] public section

open Matrix Real

namespace Papers.arxiv_2012_07218

/-! ### Algebraic and Norm Helper Lemmas -/

private theorem two_rpow_two_mul (γ : ℝ) : (2 : ℝ) ^ (2 * γ) = ((2 : ℝ) ^ γ) ^ 2 := by
  rw [two_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2), sq]

private theorem rpow_sub_one_le_iff_le_logb' {γ x : ℝ} (hx : -1 < x) :
    (2 : ℝ) ^ γ - 1 ≤ x ↔ γ ≤ Real.logb 2 (1 + x) := by
  have h1x : 0 < 1 + x := by linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h1x]
  constructor <;> intro h <;> linarith

private theorem norm_sq_sub_le_norm_add_sq (z w : ℂ) :
    ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * ‖z‖ * ‖w‖ ≤ ‖z + w‖ ^ 2 := by
  have h1 : ‖z‖ ≤ ‖z + w‖ + ‖w‖ := by
    simpa only [add_sub_cancel_right] using norm_sub_le (z + w) w
  have h2 : ‖w‖ ≤ ‖z + w‖ + ‖z‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (z + w) z
  nlinarith [norm_nonneg (z + w)]

private theorem norm_add_two_sq_le (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b)]

private theorem norm_add_three_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    linarith [norm_add_le (a + b) c, norm_add_le a b]
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖),
    norm_nonneg (a + b + c)]

private theorem scaled_den_pos (P : SystemParams) {k : ℝ} {N : ℕ} (hk : 0 < k) (hN : 0 < N) :
    0 < k * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2 := by
  have h1 := two_rpow_γD_sub_one_pos P
  have h2 := P.σASq_pos
  have h3 := two_rpow_γA_sub_one_pos P
  positivity

private theorem le_of_mul_div_nonneg {a b c d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (h : 0 ≤ a * (c - b) / d) : b ≤ c := by
  have hmul : 0 ≤ a * (c - b) := by
    have := mul_nonneg h hd.le
    rwa [div_mul_cancel₀ _ hd.ne'] at this
  nlinarith

private theorem hd_sub_fd_scaled_eq (P : SystemParams) {gU gD : ℝ} (gDU : ℝ)
    (hgU : gU ≠ 0) (hgD : gD ≠ 0) :
    gD * gU *
        ((P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) +
            P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD)) -
          (γBar1 P * gDU / (gD * gU) + γBar2 P / gD + γBar3 P / gU)) /
        (((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1)) =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * gD / (2 * ((2 : ℝ) ^ P.γD - 1)) +
        P.κA * ((2 : ℝ) ^ P.γD - 1) * gU * P.σDSq /
          (2 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) -
        P.κA * gDU := by
  have h2A : (2 : ℝ) ^ P.γA - 1 ≠ 0 := (two_rpow_γA_sub_one_pos P).ne'
  have h2D : (2 : ℝ) ^ P.γD - 1 ≠ 0 := (two_rpow_γD_sub_one_pos P).ne'
  have hσA : P.σASq ≠ 0 := P.σASq_pos.ne'
  rw [γBar1_def, γBar2_def, γBar3_def, two_rpow_two_mul P.γA, two_rpow_two_mul P.γD]
  field_simp [hgU, hgD, h2A, h2D, hσA]
  ring

private theorem two_term_scaled_gap_eq (P : SystemParams) {gU gD : ℝ} (gDU : ℝ) {N : ℕ}
    (hgU : gU ≠ 0) (hgD : gD ≠ 0) (hN : 0 < N) :
    gD * gU *
        ((P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) +
            P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD)) -
          (γBar1 P * gDU / (gD * gU) + γBar2 P / gD + γBar3 P / gU)) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * gD / (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
        P.κA * ((2 : ℝ) ^ P.γD - 1) * gU * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
        P.κA * gDU / (2 * (N : ℝ) ^ 2) := by
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h2A : (2 : ℝ) ^ P.γA - 1 ≠ 0 := (two_rpow_γA_sub_one_pos P).ne'
  have h2D : (2 : ℝ) ^ P.γD - 1 ≠ 0 := (two_rpow_γD_sub_one_pos P).ne'
  have hσA : P.σASq ≠ 0 := P.σASq_pos.ne'
  have hscaled := hd_sub_fd_scaled_eq P gDU hgU hgD
  calc
    gD * gU *
        ((P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) +
            P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD)) -
          (γBar1 P * gDU / (gD * gU) + γBar2 P / gD + γBar3 P / gU)) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) =
      (gD * gU *
          ((P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) +
              P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD)) -
            (γBar1 P * gDU / (gD * gU) + γBar2 P / gD + γBar3 P / gU)) /
          (((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1))) /
        (2 * (N : ℝ) ^ 2) := by
      field_simp [h2A, h2D, hσA, hNsq.ne']
    _ = P.κU * ((2 : ℝ) ^ P.γA - 1) * gD / (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
          P.κA * ((2 : ℝ) ^ P.γD - 1) * gU * P.σDSq /
            (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
          P.κA * gDU / (2 * (N : ℝ) ^ 2) := by
      rw [hscaled]
      field_simp [h2A, h2D, hσA, hNsq.ne']
      ring

private theorem fd_power_elim (P : SystemParams) {pU pA gU gD gDU : ℝ}
    (hpU : 0 ≤ pU) (hpA : 0 ≤ pA) (hgU : 0 < gU) (hgD : 0 < gD) (hgDU : 0 ≤ gDU)
    (hrateA : P.γA ≤ Real.logb 2 (1 + pU * gU / P.σASq))
    (hrateD : P.γD ≤ Real.logb 2 (1 + pA * gD / (pU * gDU + P.σDSq))) :
    γBar1 P * gDU / (gD * gU) + γBar2 P / gD + γBar3 P / gU ≤ weightedPower P pU pA := by
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have h2D := two_rpow_γD_sub_one_pos P
  have hargA : -1 < pU * gU / P.σASq := by
    have : 0 ≤ pU * gU / P.σASq := by positivity
    linarith
  have hdenD : 0 < pU * gDU + P.σDSq := by positivity
  have hargD : -1 < pA * gD / (pU * gDU + P.σDSq) := by
    have : 0 ≤ pA * gD / (pU * gDU + P.σDSq) := by positivity
    linarith
  have hA' := (le_div_iff₀ hσA).mp ((rpow_sub_one_le_iff_le_logb' hargA).mpr hrateA)
  have hD' := (le_div_iff₀ hdenD).mp ((rpow_sub_one_le_iff_le_logb' hargD).mpr hrateD)
  have hpU_lb : ((2 : ℝ) ^ P.γA - 1) * P.σASq / gU ≤ pU :=
    (div_le_iff₀ hgU).mpr (by linarith)
  have hmon :
      ((2 : ℝ) ^ P.γD - 1) * (((2 : ℝ) ^ P.γA - 1) * P.σASq / gU * gDU + P.σDSq) ≤
        ((2 : ℝ) ^ P.γD - 1) * (pU * gDU + P.σDSq) := by
    gcongr
  have hpA_lb :
      ((2 : ℝ) ^ P.γD - 1) * (((2 : ℝ) ^ P.γA - 1) * P.σASq / gU * gDU + P.σDSq) / gD ≤ pA :=
    (div_le_iff₀ hgD).mpr (hmon.trans hD')
  have heq :
      P.κU * (((2 : ℝ) ^ P.γA - 1) * P.σASq / gU) +
        P.κA * (((2 : ℝ) ^ P.γD - 1) *
          (((2 : ℝ) ^ P.γA - 1) * P.σASq / gU * gDU + P.σDSq) / gD) =
      γBar1 P * gDU / (gD * gU) + γBar2 P / gD + γBar3 P / gU := by
    rw [γBar1_def, γBar2_def, γBar3_def]
    field_simp [hgU.ne', hgD.ne']
    ring
  rw [← heq, weightedPower_def]
  nlinarith [P.κU_pos, P.κA_pos]

private theorem hd_power_elim (P : SystemParams) {pU pA gU gD : ℝ}
    (hpU : 0 ≤ pU) (hpA : 0 ≤ pA) (hgU : 0 < gU) (hgD : 0 < gD)
    (hrateA : P.γA ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pU * gU / ((1 / 2 : ℝ) * P.σASq)))
    (hrateD : P.γD ≤ (1 / 2 : ℝ) * Real.logb 2 (1 + pA * gD / ((1 / 2 : ℝ) * P.σDSq))) :
    P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) +
      P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD) ≤ weightedPower P pU pA := by
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hargA : -1 < pU * gU / ((1 / 2 : ℝ) * P.σASq) := by
    have : 0 ≤ pU * gU / ((1 / 2 : ℝ) * P.σASq) := by positivity
    linarith
  have hargD : -1 < pA * gD / ((1 / 2 : ℝ) * P.σDSq) := by
    have : 0 ≤ pA * gD / ((1 / 2 : ℝ) * P.σDSq) := by positivity
    linarith
  have hA' := (le_div_iff₀ (by positivity)).mp
    ((rpow_sub_one_le_iff_le_logb' (γ := 2 * P.γA) hargA).mpr (by linarith))
  have hD' := (le_div_iff₀ (by positivity)).mp
    ((rpow_sub_one_le_iff_le_logb' (γ := 2 * P.γD) hargD).mpr (by linarith))
  have hpU_lb : ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) ≤ pU :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpA_lb : ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD) ≤ pA :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have htermU : P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * gU) ≤ P.κU * pU := by
    convert mul_le_mul_of_nonneg_left hpU_lb P.κU_pos.le using 1
    ring
  have htermD : P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * gD) ≤ P.κA * pA := by
    convert mul_le_mul_of_nonneg_left hpA_lb P.κA_pos.le using 1
    ring
  rw [weightedPower_def]
  linarith

/-! ### Case 1 Deterministic FD vs. HD Power Comparison -/

/-- Normalized FD-vs-HD comparison threshold $U(\boldsymbol{\theta}_U^{**},
\boldsymbol{\theta}_D^{**})$ for distributed IRS deployment (Case 1) under channel gain
maximization passive beamforming. -/
noncomputable def U1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (N : ℕ) : ℝ :=
  P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
      2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) * ((2 : ℝ) ^ P.γA - 1) /
      (6 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
    P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
      2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
      (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
    P.κA * (‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 + ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) / (N : ℝ) ^ 2

theorem U1_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) (N : ℕ) :
    U1 P C N =
      P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
          2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) * ((2 : ℝ) ^ P.γA - 1) /
          (6 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
        P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
          2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
          (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
        P.κA * (‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 + ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) /
          (N : ℝ) ^ 2 := rfl

/-- Three-term Cauchy-Schwarz upper bound on the Case 1 UL-to-DL interference gain
$\lambda_{DU}(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D) \le
3(\|g\|^2 + \|\mathbf{f}_{DU}^H \boldsymbol{\theta}_U\|^2 +
\|\mathbf{g}_{DU}^H \boldsymbol{\theta}_D\|^2)$. -/
theorem lambdaDU_le_three_mul_sum_sq {N₁ N₂ : ℕ} (C : Case1Channels N₁ N₂)
    (θU : Fin N₁ → ℂ) (θD : Fin N₂ → ℂ) :
    C.lambdaDU θU θD ≤
      3 * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ θU‖ ^ 2 + ‖star C.gDU ⬝ᵥ θD‖ ^ 2) := by
  rw [Case1Channels.lambdaDU_def]
  exact norm_add_three_sq_le C.g (star C.fDU ⬝ᵥ θU) (star C.gDU ⬝ᵥ θD)

/-- Scaled lower bound on the HD-minus-FD Case 1 power gap under CGM passive beamforming:
$U_1(P, C, N) - \frac{\kappa_A \|g\|^2}{N^2}$ lower-bounds the positively rescaled difference
$\tilde{L}_1(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}) -
L_1(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$. -/
theorem U1_sub_le_scaled_diff {N₁ N₂ : ℕ} (P : SystemParams) {C : Case1Channels N₁ N₂}
    {N : ℕ} (hN : 0 < N) (hlamU : 0 < C.lambdaU (cgmThetaU C))
    (hlamD : 0 < C.lambdaD (cgmThetaD C)) :
    U1 P C N - P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤
      C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) *
        (tildeL1 P C (cgmThetaU C) (cgmThetaD C) -
          L1 P C (cgmThetaU C) (cgmThetaD C)) /
        (3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) := by
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  have hscaled := hd_sub_fd_scaled_eq P (C.lambdaDU (cgmThetaU C) (cgmThetaD C))
    hlamU.ne' hlamD.ne'
  have hrew :
      C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) *
          (tildeL1 P C (cgmThetaU C) (cgmThetaD C) -
            L1 P C (cgmThetaU C) (cgmThetaD C)) /
          (3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) =
        P.κU * ((2 : ℝ) ^ P.γA - 1) * C.lambdaD (cgmThetaD C) /
            (6 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
          P.κA * ((2 : ℝ) ^ P.γD - 1) * C.lambdaU (cgmThetaU C) * P.σDSq /
            (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
          P.κA * C.lambdaDU (cgmThetaU C) (cgmThetaD C) / (3 * (N : ℝ) ^ 2) := by
    have h1 :
        C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) *
            (tildeL1 P C (cgmThetaU C) (cgmThetaD C) -
              L1 P C (cgmThetaU C) (cgmThetaD C)) /
            (3 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) =
          (P.κU * ((2 : ℝ) ^ P.γA - 1) * C.lambdaD (cgmThetaD C) /
              (2 * ((2 : ℝ) ^ P.γD - 1)) +
            P.κA * ((2 : ℝ) ^ P.γD - 1) * C.lambdaU (cgmThetaU C) * P.σDSq /
              (2 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) -
            P.κA * C.lambdaDU (cgmThetaU C) (cgmThetaD C)) / (3 * (N : ℝ) ^ 2) := by
      rw [tildeL1_def, L1_def, ← hscaled]
      field_simp [h2A.ne', h2D.ne', hσA.ne', hNsq.ne']
    rw [h1]
    field_simp [h2A.ne', h2D.ne', hσA.ne', hNsq.ne']
    ring
  rw [hrew, U1_def]
  have hdD :
      ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
        2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ≤ C.lambdaD (cgmThetaD C) := by
    rw [Case1Channels.lambdaD_def]
    exact norm_sq_sub_le_norm_add_sq C.hDA (star C.gDA ⬝ᵥ cgmThetaD C)
  have hdU :
      ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
        2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ≤ C.lambdaU (cgmThetaU C) := by
    rw [Case1Channels.lambdaU_def]
    exact norm_sq_sub_le_norm_add_sq C.hAU (star C.fAU ⬝ᵥ cgmThetaU C)
  have hDU := lambdaDU_le_three_mul_sum_sq C (cgmThetaU C) (cgmThetaD C)
  have hterm1 :
      P.κU * (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
          2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) * ((2 : ℝ) ^ P.γA - 1) /
          (6 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) ≤
        P.κU * ((2 : ℝ) ^ P.γA - 1) * C.lambdaD (cgmThetaD C) /
          (6 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_pos hκU h2A]
  have hterm2 :
      P.κA * (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
          2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) * ((2 : ℝ) ^ P.γD - 1) * P.σDSq /
          (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) ≤
        P.κA * ((2 : ℝ) ^ P.γD - 1) * C.lambdaU (cgmThetaU C) * P.σDSq /
          (6 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_pos (mul_pos hκA h2D) hσD]
  have hterm3 :
      P.κA * C.lambdaDU (cgmThetaU C) (cgmThetaD C) / (3 * (N : ℝ) ^ 2) ≤
        P.κA * (‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 + ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) /
          (N : ℝ) ^ 2 + P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 := by
    have hmul :
        P.κA * C.lambdaDU (cgmThetaU C) (cgmThetaD C) ≤
          3 * P.κA * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 +
            ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) ^ 2)
    convert hdiv using 1
    field_simp [hNsq.ne']
    ring
  linarith

/-- Deterministic Case 1 FD-vs-HD power comparison under CGM passive beamforming:
if $N > 0$, $\lambda_U(\boldsymbol{\theta}_U^{**}) > 0$,
$\lambda_D(\boldsymbol{\theta}_D^{**}) > 0$, and
$\frac{\kappa_A \|g\|^2}{N^2} \le U_1(P, C, N)$, then
$L_1(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}) \le
\tilde{L}_1(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**})$. -/
theorem theorem1_deterministic {N₁ N₂ : ℕ} {P : SystemParams} {C : Case1Channels N₁ N₂}
    {N : ℕ} (hN : 0 < N) (hlamU : 0 < C.lambdaU (cgmThetaU C))
    (hlamD : 0 < C.lambdaD (cgmThetaD C))
    (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U1 P C N) :
    L1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeL1 P C (cgmThetaU C) (cgmThetaD C) := by
  have hbd := (sub_nonneg.mpr hcond).trans (U1_sub_le_scaled_diff P hN hlamU hlamD)
  exact le_of_mul_div_nonneg (mul_pos hlamD hlamU) (scaled_den_pos P (by norm_num) hN) hbd

/-- Deterministic Case 1 FD-vs-HD comparison against an arbitrary unit-modulus HD beamforming
pair $(\boldsymbol{\theta}_U, \boldsymbol{\theta}_D)$ with positive effective channel gains. -/
theorem theorem1_deterministic_le_tildeL1 {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {N : ℕ} {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ}
    (hN : 0 < N) (hθU : IsUnitModulus θU) (hθD : IsUnitModulus θD)
    (hlamU : 0 < C.lambdaU θU) (hlamD : 0 < C.lambdaD θD)
    (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U1 P C N) :
    L1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeL1 P C θU θD := by
  have hcgmU : 0 < C.lambdaU (cgmThetaU C) := hlamU.trans_le (lambdaU_le_cgmThetaU C hθU)
  have hcgmD : 0 < C.lambdaD (cgmThetaD C) := hlamD.trans_le (lambdaD_le_cgmThetaD C hθD)
  exact (theorem1_deterministic hN hcgmU hcgmD hcond).trans
    (tildeL1_cgm_le P C hθU hθD hlamU hlamD)

/-- Full-problem Case 1 FD-vs-HD power guarantee: under $\frac{\kappa_A \|g\|^2}{N^2} \le
U_1(P, C, N)$, the CGM passive beamforming vectors together with $(p_U^*, p_A^*)$ form a
feasible FD Case 1 solution whose weighted transmit power is at most that of every feasible
HD Case 1 solution with positive effective channel gains. -/
theorem theorem1_deterministic_weightedPower {N₁ N₂ : ℕ} {P : SystemParams}
    {C : Case1Channels N₁ N₂} {N : ℕ} {pU pA : ℝ} {θU : Fin N₁ → ℂ} {θD : Fin N₂ → ℂ}
    (hN : 0 < N) (hfeasHD : IsFeasibleHD1 P C pU pA θU θD)
    (hlamU : 0 < C.lambdaU θU) (hlamD : 0 < C.lambdaD θD)
    (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U1 P C N) :
    IsFeasibleFD1 P C (optPU1 P C (cgmThetaU C))
        (optPA1 P C (cgmThetaU C) (cgmThetaD C)) (cgmThetaU C) (cgmThetaD C) ∧
      weightedPower P (optPU1 P C (cgmThetaU C))
        (optPA1 P C (cgmThetaU C) (cgmThetaD C)) ≤ weightedPower P pU pA := by
  rcases hfeasHD with ⟨hpU, hpA, hrateA, hrateD, hθU, hθD⟩
  have hcgmU : 0 < C.lambdaU (cgmThetaU C) := hlamU.trans_le (lambdaU_le_cgmThetaU C hθU)
  have hcgmD : 0 < C.lambdaD (cgmThetaD C) := hlamD.trans_le (lambdaD_le_cgmThetaD C hθD)
  refine ⟨isFeasibleFD1_optPowers (P := P)
    (isUnitModulus_cgmThetaU C) (isUnitModulus_cgmThetaD C) hcgmU hcgmD, ?_⟩
  have hpU_eq : optPU1 P C (cgmThetaU C) =
      ((2 : ℝ) ^ P.γA - 1) * P.σASq / C.lambdaU (cgmThetaU C) := rfl
  have hpA_eq : optPA1 P C (cgmThetaU C) (cgmThetaD C) =
      ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) *
          C.lambdaDU (cgmThetaU C) (cgmThetaD C) /
          (C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C)) +
        ((2 : ℝ) ^ P.γD - 1) * P.σDSq / C.lambdaD (cgmThetaD C) := rfl
  have heq : weightedPower P (optPU1 P C (cgmThetaU C))
      (optPA1 P C (cgmThetaU C) (cgmThetaD C)) = L1 P C (cgmThetaU C) (cgmThetaD C) := by
    rw [weightedPower_def, hpU_eq, hpA_eq, L1_def, γBar1_def, γBar2_def, γBar3_def]
    field_simp [hcgmU.ne', hcgmD.ne']
    ring
  rw [heq]
  exact (theorem1_deterministic_le_tildeL1 hN hθU hθD hlamU hlamD hcond).trans
    (tildeL1_le_weightedPower_of_isFeasibleHD1 ⟨hpU, hpA, hrateA, hrateD, hθU, hθD⟩ hlamU hlamD)

/-! ### No-IRS FD vs. HD Benchmark -/

/-- Minimum weighted transmit power of the FD system without IRSs:
$\frac{\bar{\gamma}_1 \|g\|^2}{\|h_{DA}\|^2 \|h_{AU}\|^2} + \frac{\bar{\gamma}_2}{\|h_{DA}\|^2}
+ \frac{\bar{\gamma}_3}{\|h_{AU}\|^2}$. -/
noncomputable def LNoIRS (P : SystemParams) (hAU hDA g : ℂ) : ℝ :=
  γBar1 P * ‖g‖ ^ 2 / (‖hDA‖ ^ 2 * ‖hAU‖ ^ 2) +
    γBar2 P / ‖hDA‖ ^ 2 + γBar3 P / ‖hAU‖ ^ 2

/-- Minimum weighted transmit power of the HD system without IRSs:
$\frac{\kappa_U(2^{2\gamma_A} - 1)\sigma_A^2}{2\|h_{AU}\|^2} +
\frac{\kappa_A(2^{2\gamma_D} - 1)\sigma_D^2}{2\|h_{DA}\|^2}$. -/
noncomputable def tildeLNoIRS (P : SystemParams) (hAU hDA : ℂ) : ℝ :=
  P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * ‖hAU‖ ^ 2) +
    P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * ‖hDA‖ ^ 2)

theorem LNoIRS_def (P : SystemParams) (hAU hDA g : ℂ) :
    LNoIRS P hAU hDA g =
      γBar1 P * ‖g‖ ^ 2 / (‖hDA‖ ^ 2 * ‖hAU‖ ^ 2) +
        γBar2 P / ‖hDA‖ ^ 2 + γBar3 P / ‖hAU‖ ^ 2 := rfl

theorem tildeLNoIRS_def (P : SystemParams) (hAU hDA : ℂ) :
    tildeLNoIRS P hAU hDA =
      P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * ‖hAU‖ ^ 2) +
        P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * ‖hDA‖ ^ 2) := rfl

/-- When both IRS sizes vanish ($N_1 = N_2 = 0$), the FD Case 1 objective $L_1$ reduces
identically to `LNoIRS`. -/
theorem L1_zero_eq_LNoIRS (P : SystemParams) (C : Case1Channels 0 0)
    (θU θD : Fin 0 → ℂ) :
    L1 P C θU θD = LNoIRS P C.hAU C.hDA C.g := by
  simp [L1_def, LNoIRS_def, Case1Channels.lambdaU_def, Case1Channels.lambdaD_def,
    Case1Channels.lambdaDU_def]

/-- When both IRS sizes vanish ($N_1 = N_2 = 0$), the HD Case 1 objective $\tilde{L}_1$ reduces
identically to `tildeLNoIRS`. -/
theorem tildeL1_zero_eq_tildeLNoIRS (P : SystemParams) (C : Case1Channels 0 0)
    (θU θD : Fin 0 → ℂ) :
    tildeL1 P C θU θD = tildeLNoIRS P C.hAU C.hDA := by
  simp [tildeL1_def, tildeLNoIRS_def, Case1Channels.lambdaU_def, Case1Channels.lambdaD_def]

/-- Exact necessary and sufficient condition for the FD system without IRSs to achieve no higher
weighted power consumption than its HD counterpart when $h_{AU} \ne 0$ and $h_{DA} \ne 0$. -/
theorem remark1_noIRS_iff (P : SystemParams) {hAU hDA : ℂ} (g : ℂ)
    (hhAU : hAU ≠ 0) (hhDA : hDA ≠ 0) :
    LNoIRS P hAU hDA g ≤ tildeLNoIRS P hAU hDA ↔
      P.κA * ‖g‖ ^ 2 ≤
        P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖hDA‖ ^ 2 / (2 * ((2 : ℝ) ^ P.γD - 1)) +
          P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖hAU‖ ^ 2 * P.σDSq /
            (2 * ((2 : ℝ) ^ P.γA - 1) * P.σASq) := by
  have hhAUsq : 0 < ‖hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have hhDAsq : 0 < ‖hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have hden : 0 < ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) :=
    mul_pos (mul_pos (two_rpow_γD_sub_one_pos P) P.σASq_pos) (two_rpow_γA_sub_one_pos P)
  have hprod : 0 < ‖hDA‖ ^ 2 * ‖hAU‖ ^ 2 := mul_pos hhDAsq hhAUsq
  have hid := hd_sub_fd_scaled_eq P (‖g‖ ^ 2) hhAUsq.ne' hhDAsq.ne'
  constructor
  · intro hle
    have hmul :
        0 ≤ ‖hDA‖ ^ 2 * ‖hAU‖ ^ 2 * (tildeLNoIRS P hAU hDA - LNoIRS P hAU hDA g) /
          (((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1)) :=
      div_nonneg (mul_nonneg hprod.le (sub_nonneg.mpr hle)) hden.le
    rw [tildeLNoIRS_def, LNoIRS_def, hid] at hmul
    linarith
  · intro hcond
    refine le_of_mul_div_nonneg hprod hden ?_
    rw [tildeLNoIRS_def, LNoIRS_def, hid]
    linarith

/-! ### Case 2 Deterministic FD vs. HD Power Comparison -/

/-- Exact optimal power elimination for FD Case 2 (Eqs. (15)–(17)): for any feasible tuple
$(p_U, p_A, \boldsymbol{\theta}_{DU})$ with $h_{AU} \ne 0$ and
$\omega_D(\boldsymbol{\theta}_{DU}) > 0$, we have $p_U^* \le p_U$, $p_A^* \le p_A$, and
$L_2(\boldsymbol{\theta}_{DU}) \le \kappa_U p_U + \kappa_A p_A$. -/
theorem optPowers_le_of_isFeasibleFD2 {N : ℕ} {P : SystemParams} {C : Case2Channels N}
    {pU pA : ℝ} {θDU : Fin N → ℂ} (hfeas : IsFeasibleFD2 P C pU pA θDU)
    (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD θDU) :
    optPU2 P C ≤ pU ∧ optPA2 P C θDU ≤ pA ∧ L2 P C θDU ≤ weightedPower P pU pA := by
  rcases hfeas with ⟨hpU, hpA, hrateA, hrateD, _⟩
  have hhAUsq : 0 < ‖C.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have homDU := C.omegaDU_nonneg θDU
  have hargA : -1 < pU * ‖C.hAU‖ ^ 2 / P.σASq := by
    have : 0 ≤ pU * ‖C.hAU‖ ^ 2 / P.σASq := by positivity
    linarith
  have hdenD : 0 < pU * C.omegaDU θDU + P.σDSq := by positivity
  have hargD : -1 < pA * C.omegaD θDU / (pU * C.omegaDU θDU + P.σDSq) := by
    have : 0 ≤ pA * C.omegaD θDU / (pU * C.omegaDU θDU + P.σDSq) := by positivity
    linarith
  have hA' := (le_div_iff₀ hσA).mp ((rpow_sub_one_le_iff_le_logb' hargA).mpr hrateA)
  have hD' := (le_div_iff₀ hdenD).mp ((rpow_sub_one_le_iff_le_logb' hargD).mpr hrateD)
  have hpU_lb : optPU2 P C ≤ pU := by
    rw [optPU2_def, div_le_iff₀ hhAUsq]
    linarith
  have h2D_pos := two_rpow_γD_sub_one_pos P
  have hpA_lb : optPA2 P C θDU ≤ pA := by
    rw [optPA2_def]
    have hmon :
        ((2 : ℝ) ^ P.γD - 1) * (optPU2 P C * C.omegaDU θDU + P.σDSq) ≤
          ((2 : ℝ) ^ P.γD - 1) * (pU * C.omegaDU θDU + P.σDSq) := by
      gcongr
    have hcomb :
        ((2 : ℝ) ^ P.γD - 1) * (optPU2 P C * C.omegaDU θDU + P.σDSq) / C.omegaD θDU ≤ pA :=
      (div_le_iff₀ homD).mpr (hmon.trans (by linarith))
    convert hcomb using 1
    rw [optPU2_def]
    field_simp [hhAUsq.ne', homD.ne']
  refine ⟨hpU_lb, hpA_lb, ?_⟩
  have heq : weightedPower P (optPU2 P C) (optPA2 P C θDU) = L2 P C θDU := by
    rw [weightedPower_def, optPU2_def, optPA2_def, L2_def, γBar1_def, γBar2_def, γBar3_def]
    field_simp [hhAUsq.ne', homD.ne']
    ring
  rw [← heq, weightedPower_def, weightedPower_def]
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  nlinarith

/-- Achievement of $L_2(\boldsymbol{\theta}_{DU})$ by the optimal powers
$(p_U^*, p_A^*(\boldsymbol{\theta}_{DU}))$ in problem (4) whenever $h_{AU} \ne 0$,
$\omega_D(\boldsymbol{\theta}_{DU}) > 0$, and $\boldsymbol{\theta}_{DU}$ is unit-modulus. -/
theorem isFeasibleFD2_optPowers {N : ℕ} {P : SystemParams} {C : Case2Channels N}
    {θDU : Fin N → ℂ} (hθDU : IsUnitModulus θDU) (hhAU : C.hAU ≠ 0)
    (homD : 0 < C.omegaD θDU) :
    IsFeasibleFD2 P C (optPU2 P C) (optPA2 P C θDU) θDU := by
  have hhAUsq : 0 < ‖C.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have homDU := C.omegaDU_nonneg θDU
  have hpU_pos : 0 < optPU2 P C := by rw [optPU2_def]; positivity
  have hpA_pos : 0 < optPA2 P C θDU := by rw [optPA2_def]; positivity
  refine ⟨hpU_pos.le, hpA_pos.le, ?_, ?_, hθDU⟩
  · have hargA : -1 < optPU2 P C * ‖C.hAU‖ ^ 2 / P.σASq := by
      have : 0 ≤ optPU2 P C * ‖C.hAU‖ ^ 2 / P.σASq := by positivity
      linarith
    rw [← rpow_sub_one_le_iff_le_logb' hargA, optPU2_def]
    have heq : ((2 : ℝ) ^ P.γA - 1) * P.σASq / ‖C.hAU‖ ^ 2 * ‖C.hAU‖ ^ 2 / P.σASq =
        (2 : ℝ) ^ P.γA - 1 := by
      field_simp [hhAUsq.ne', hσA.ne']
    exact heq.ge
  · have hdenD : 0 < optPU2 P C * C.omegaDU θDU + P.σDSq := by positivity
    have hargD : -1 < optPA2 P C θDU * C.omegaD θDU /
        (optPU2 P C * C.omegaDU θDU + P.σDSq) := by
      have : 0 ≤ optPA2 P C θDU * C.omegaD θDU /
          (optPU2 P C * C.omegaDU θDU + P.σDSq) := by positivity
      linarith
    rw [← rpow_sub_one_le_iff_le_logb' hargD, optPU2_def, optPA2_def]
    have heq :
        (((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.omegaDU θDU /
            (‖C.hAU‖ ^ 2 * C.omegaD θDU) +
          ((2 : ℝ) ^ P.γD - 1) * P.σDSq / C.omegaD θDU) * C.omegaD θDU /
          (((2 : ℝ) ^ P.γA - 1) * P.σASq / ‖C.hAU‖ ^ 2 * C.omegaDU θDU + P.σDSq) =
        (2 : ℝ) ^ P.γD - 1 := by
      field_simp [hhAUsq.ne', homD.ne', hdenD.ne']
    exact heq.ge

/-- Exact optimal power elimination for FD Case 2: for any feasible tuple
$(p_U, p_A, \boldsymbol{\theta}_{DU})$ with $h_{AU} \ne 0$ and
$\omega_D(\boldsymbol{\theta}_{DU}) > 0$, $L_2(\boldsymbol{\theta}_{DU}) \le
\kappa_U p_U + \kappa_A p_A$. -/
theorem L2_le_weightedPower_of_isFeasibleFD2 {N : ℕ} {P : SystemParams} {C : Case2Channels N}
    {pU pA : ℝ} {θDU : Fin N → ℂ} (hfeas : IsFeasibleFD2 P C pU pA θDU)
    (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD θDU) :
    L2 P C θDU ≤ weightedPower P pU pA :=
  (optPowers_le_of_isFeasibleFD2 hfeas hhAU homD).2.2

/-- Exact optimal power elimination for HD Case 2: for any feasible tuple with $h_{AU} \ne 0$
and $\omega_D(\boldsymbol{\theta}_{DU}) > 0$, $\tilde{L}_2(\boldsymbol{\theta}_{DU}) \le
\kappa_U p_U + \kappa_A p_A$. -/
theorem tildeL2_le_weightedPower_of_isFeasibleHD2 {N : ℕ} {P : SystemParams}
    {C : Case2Channels N} {pU pA : ℝ} {θDU : Fin N → ℂ} (hfeas : IsFeasibleHD2 P C pU pA θDU)
    (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD θDU) :
    tildeL2 P C θDU ≤ weightedPower P pU pA := by
  rcases hfeas with ⟨hpU, hpA, hrateA, hrateD, _⟩
  rw [tildeL2_def]
  exact hd_power_elim P hpU hpA (sq_pos_of_pos (norm_pos_iff.mpr hhAU)) homD hrateA hrateD

/-- Global optimality of $\boldsymbol{\theta}_{DU}^{**}$ for the HD Case 2 objective
$\tilde{L}_2$ over all unit-modulus passive beamforming vectors with positive DL channel gain. -/
theorem tildeL2_cgm_le {N : ℕ} (P : SystemParams) (C : Case2Channels N) {θDU : Fin N → ℂ}
    (hθDU : IsUnitModulus θDU) (homD : 0 < C.omegaD θDU) :
    tildeL2 P C (cgmThetaDU2 C) ≤ tildeL2 P C θDU := by
  have hD_le := omegaD_le_cgmThetaDU2 C hθDU
  have hnumD : 0 < P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq := by
    have h1 := P.κA_pos
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (2 * P.γD) :=
      Real.one_lt_rpow (by norm_num) (by linarith [P.γD_pos])
    have h3 := P.σDSq_pos
    positivity
  rw [tildeL2_def, tildeL2_def]
  have h2 :
      P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.omegaD (cgmThetaDU2 C)) ≤
        P.κA * ((2 : ℝ) ^ (2 * P.γD) - 1) * P.σDSq / (2 * C.omegaD θDU) :=
    div_le_div_of_nonneg_left hnumD.le (by positivity) (by linarith)
  linarith

/-- Normalized FD-vs-HD comparison threshold $U(\boldsymbol{\theta}_{DU}^{**})$ for centralized
DL-side IRS deployment (Case 2) under CGM passive beamforming. -/
noncomputable def U2 {N : ℕ} (P : SystemParams) (C : Case2Channels N) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) *
      (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖ ^ 2 -
        2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖) /
      (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
    P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖C.hAU‖ ^ 2 * P.σDSq /
      (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
    P.κA * ‖star C.gTildeDU ⬝ᵥ cgmThetaDU2 C‖ ^ 2 / (N : ℝ) ^ 2

theorem U2_def {N : ℕ} (P : SystemParams) (C : Case2Channels N) :
    U2 P C =
      P.κU * ((2 : ℝ) ^ P.γA - 1) *
          (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖ ^ 2 -
            2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖) /
          (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
        P.κA * ((2 : ℝ) ^ P.γD - 1) * ‖C.hAU‖ ^ 2 * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
        P.κA * ‖star C.gTildeDU ⬝ᵥ cgmThetaDU2 C‖ ^ 2 / (N : ℝ) ^ 2 := rfl

/-- Scaled lower bound on the HD-minus-FD Case 2 power gap under CGM passive beamforming. -/
theorem U2_sub_le_scaled_diff {N : ℕ} (P : SystemParams) {C : Case2Channels N}
    (hN : 0 < N) (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD (cgmThetaDU2 C)) :
    U2 P C - P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤
      ‖C.hAU‖ ^ 2 * C.omegaD (cgmThetaDU2 C) *
        (tildeL2 P C (cgmThetaDU2 C) - L2 P C (cgmThetaDU2 C)) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) := by
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hhAUsq : 0 < ‖C.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  have hgap := two_term_scaled_gap_eq P (C.omegaDU (cgmThetaDU2 C)) hhAUsq.ne' homD.ne' hN
  rw [tildeL2_def, L2_def, mul_comm (‖C.hAU‖ ^ 2) (C.omegaD (cgmThetaDU2 C)), hgap, U2_def]
  have hdD :
      ‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖ ^ 2 -
        2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖ ≤ C.omegaD (cgmThetaDU2 C) := by
    rw [Case2Channels.omegaD_def]
    exact norm_sq_sub_le_norm_add_sq C.hDA (star C.gTildeDA ⬝ᵥ cgmThetaDU2 C)
  have hDU :
      C.omegaDU (cgmThetaDU2 C) ≤
        2 * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ cgmThetaDU2 C‖ ^ 2) := by
    rw [Case2Channels.omegaDU_def]
    exact norm_add_two_sq_le C.g (star C.gTildeDU ⬝ᵥ cgmThetaDU2 C)
  have hterm1 :
      P.κU * ((2 : ℝ) ^ P.γA - 1) *
          (‖C.hDA‖ ^ 2 + ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖ ^ 2 -
            2 * ‖C.hDA‖ * ‖star C.gTildeDA ⬝ᵥ cgmThetaDU2 C‖) /
          (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) ≤
        P.κU * ((2 : ℝ) ^ P.γA - 1) * C.omegaD (cgmThetaDU2 C) /
          (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_pos hκU h2A]
  have hterm3 :
      P.κA * C.omegaDU (cgmThetaDU2 C) / (2 * (N : ℝ) ^ 2) ≤
        P.κA * ‖star C.gTildeDU ⬝ᵥ cgmThetaDU2 C‖ ^ 2 / (N : ℝ) ^ 2 +
          P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 := by
    have hmul :
        P.κA * C.omegaDU (cgmThetaDU2 C) ≤
          2 * P.κA * (‖C.g‖ ^ 2 + ‖star C.gTildeDU ⬝ᵥ cgmThetaDU2 C‖ ^ 2) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2)
    convert hdiv using 1
    field_simp [hNsq.ne']
    ring
  linarith

/-- Deterministic Case 2 FD-vs-HD power comparison under CGM passive beamforming:
if $N > 0$, $h_{AU} \ne 0$, $\omega_D(\boldsymbol{\theta}_{DU}^{**}) > 0$, and
$\frac{\kappa_A \|g\|^2}{N^2} \le U_2(P, C)$, then
$L_2(\boldsymbol{\theta}_{DU}^{**}) \le \tilde{L}_2(\boldsymbol{\theta}_{DU}^{**})$. -/
theorem theorem2_deterministic {N : ℕ} {P : SystemParams} {C : Case2Channels N}
    (hN : 0 < N) (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD (cgmThetaDU2 C))
    (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U2 P C) :
    L2 P C (cgmThetaDU2 C) ≤ tildeL2 P C (cgmThetaDU2 C) := by
  have hbd := (sub_nonneg.mpr hcond).trans (U2_sub_le_scaled_diff P hN hhAU homD)
  exact le_of_mul_div_nonneg (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hhAU)) homD)
    (scaled_den_pos P (by norm_num) hN) hbd

/-- Deterministic Case 2 FD-vs-HD comparison against any unit-modulus HD beamforming vector
$\boldsymbol{\theta}_{DU}$ with $\omega_D(\boldsymbol{\theta}_{DU}) > 0$. -/
theorem theorem2_deterministic_le_tildeL2 {N : ℕ} {P : SystemParams} {C : Case2Channels N}
    {θDU : Fin N → ℂ} (hN : 0 < N) (hhAU : C.hAU ≠ 0) (hθDU : IsUnitModulus θDU)
    (homD : 0 < C.omegaD θDU) (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U2 P C) :
    L2 P C (cgmThetaDU2 C) ≤ tildeL2 P C θDU := by
  have hcgmD : 0 < C.omegaD (cgmThetaDU2 C) := homD.trans_le (omegaD_le_cgmThetaDU2 C hθDU)
  exact (theorem2_deterministic hN hhAU hcgmD hcond).trans (tildeL2_cgm_le P C hθDU homD)

/-! ### Case 3 Deterministic FD vs. HD Power Comparison -/

/-- Exact optimal power elimination for FD Case 3: for any feasible tuple
$(p_U, p_A, \tilde{\boldsymbol{\theta}}_{DU})$ with $h_{DA} \ne 0$ and
$\xi_U(\tilde{\boldsymbol{\theta}}_{DU}) > 0$, we have $p_U^* \le p_U$, $p_A^* \le p_A$, and
$L_3(\tilde{\boldsymbol{\theta}}_{DU}) \le \kappa_U p_U + \kappa_A p_A$. -/
theorem optPowers_le_of_isFeasibleFD3 {N : ℕ} {P : SystemParams} {C : Case3Channels N}
    {pU pA : ℝ} {θDU : Fin N → ℂ} (hfeas : IsFeasibleFD3 P C pU pA θDU)
    (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU θDU) :
    optPU3 P C θDU ≤ pU ∧ optPA3 P C θDU ≤ pA ∧ L3 P C θDU ≤ weightedPower P pU pA := by
  rcases hfeas with ⟨hpU, hpA, hrateA, hrateD, _⟩
  have hhDAsq : 0 < ‖C.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hxiDU := C.xiDU_nonneg θDU
  have hargA : -1 < pU * C.xiU θDU / P.σASq := by
    have : 0 ≤ pU * C.xiU θDU / P.σASq := by positivity
    linarith
  have hdenD : 0 < pU * C.xiDU θDU + P.σDSq := by positivity
  have hargD : -1 < pA * ‖C.hDA‖ ^ 2 / (pU * C.xiDU θDU + P.σDSq) := by
    have : 0 ≤ pA * ‖C.hDA‖ ^ 2 / (pU * C.xiDU θDU + P.σDSq) := by positivity
    linarith
  have hA' := (le_div_iff₀ hσA).mp ((rpow_sub_one_le_iff_le_logb' hargA).mpr hrateA)
  have hD' := (le_div_iff₀ hdenD).mp ((rpow_sub_one_le_iff_le_logb' hargD).mpr hrateD)
  have hpU_lb : optPU3 P C θDU ≤ pU := by
    rw [optPU3_def, div_le_iff₀ hxiU]
    linarith
  have h2D_pos := two_rpow_γD_sub_one_pos P
  have hpA_lb : optPA3 P C θDU ≤ pA := by
    rw [optPA3_def]
    have hmon :
        ((2 : ℝ) ^ P.γD - 1) * (optPU3 P C θDU * C.xiDU θDU + P.σDSq) ≤
          ((2 : ℝ) ^ P.γD - 1) * (pU * C.xiDU θDU + P.σDSq) := by
      gcongr
    have hcomb :
        ((2 : ℝ) ^ P.γD - 1) * (optPU3 P C θDU * C.xiDU θDU + P.σDSq) / ‖C.hDA‖ ^ 2 ≤ pA :=
      (div_le_iff₀ hhDAsq).mpr (hmon.trans (by linarith))
    convert hcomb using 1
    rw [optPU3_def]
    field_simp [hxiU.ne', hhDAsq.ne']
  refine ⟨hpU_lb, hpA_lb, ?_⟩
  have heq : weightedPower P (optPU3 P C θDU) (optPA3 P C θDU) = L3 P C θDU := by
    rw [weightedPower_def, optPU3_def, optPA3_def, L3_def, γBar1_def, γBar2_def, γBar3_def]
    field_simp [hxiU.ne', hhDAsq.ne']
    ring
  rw [← heq, weightedPower_def, weightedPower_def]
  have hκU := P.κU_pos
  have hκA := P.κA_pos
  nlinarith

/-- Achievement of $L_3(\tilde{\boldsymbol{\theta}}_{DU})$ by the optimal powers
$(p_U^*(\tilde{\boldsymbol{\theta}}_{DU}), p_A^*(\tilde{\boldsymbol{\theta}}_{DU}))$ in
problem (5) whenever $h_{DA} \ne 0$, $\xi_U(\tilde{\boldsymbol{\theta}}_{DU}) > 0$, and
$\tilde{\boldsymbol{\theta}}_{DU}$ is unit-modulus. -/
theorem isFeasibleFD3_optPowers {N : ℕ} {P : SystemParams} {C : Case3Channels N}
    {θDU : Fin N → ℂ} (hθDU : IsUnitModulus θDU) (hhDA : C.hDA ≠ 0)
    (hxiU : 0 < C.xiU θDU) :
    IsFeasibleFD3 P C (optPU3 P C θDU) (optPA3 P C θDU) θDU := by
  have hhDAsq : 0 < ‖C.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hxiDU := C.xiDU_nonneg θDU
  have hpU_pos : 0 < optPU3 P C θDU := by rw [optPU3_def]; positivity
  have hpA_pos : 0 < optPA3 P C θDU := by rw [optPA3_def]; positivity
  refine ⟨hpU_pos.le, hpA_pos.le, ?_, ?_, hθDU⟩
  · have hargA : -1 < optPU3 P C θDU * C.xiU θDU / P.σASq := by
      have : 0 ≤ optPU3 P C θDU * C.xiU θDU / P.σASq := by positivity
      linarith
    rw [← rpow_sub_one_le_iff_le_logb' hargA, optPU3_def]
    have heq : ((2 : ℝ) ^ P.γA - 1) * P.σASq / C.xiU θDU * C.xiU θDU / P.σASq =
        (2 : ℝ) ^ P.γA - 1 := by
      field_simp [hxiU.ne', hσA.ne']
    exact heq.ge
  · have hdenD : 0 < optPU3 P C θDU * C.xiDU θDU + P.σDSq := by positivity
    have hargD : -1 < optPA3 P C θDU * ‖C.hDA‖ ^ 2 /
        (optPU3 P C θDU * C.xiDU θDU + P.σDSq) := by
      have : 0 ≤ optPA3 P C θDU * ‖C.hDA‖ ^ 2 /
          (optPU3 P C θDU * C.xiDU θDU + P.σDSq) := by positivity
      linarith
    rw [← rpow_sub_one_le_iff_le_logb' hargD, optPU3_def, optPA3_def]
    have heq :
        (((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * C.xiDU θDU /
            (‖C.hDA‖ ^ 2 * C.xiU θDU) +
          ((2 : ℝ) ^ P.γD - 1) * P.σDSq / ‖C.hDA‖ ^ 2) * ‖C.hDA‖ ^ 2 /
          (((2 : ℝ) ^ P.γA - 1) * P.σASq / C.xiU θDU * C.xiDU θDU + P.σDSq) =
        (2 : ℝ) ^ P.γD - 1 := by
      field_simp [hxiU.ne', hhDAsq.ne', hdenD.ne']
    exact heq.ge

/-- Exact optimal power elimination for FD Case 3: for any feasible tuple
$(p_U, p_A, \tilde{\boldsymbol{\theta}}_{DU})$ with $h_{DA} \ne 0$ and
$\xi_U(\tilde{\boldsymbol{\theta}}_{DU}) > 0$, $L_3(\tilde{\boldsymbol{\theta}}_{DU}) \le
\kappa_U p_U + \kappa_A p_A$. -/
theorem L3_le_weightedPower_of_isFeasibleFD3 {N : ℕ} {P : SystemParams} {C : Case3Channels N}
    {pU pA : ℝ} {θDU : Fin N → ℂ} (hfeas : IsFeasibleFD3 P C pU pA θDU)
    (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU θDU) :
    L3 P C θDU ≤ weightedPower P pU pA :=
  (optPowers_le_of_isFeasibleFD3 hfeas hhDA hxiU).2.2

/-- Exact optimal power elimination for HD Case 3: for any feasible tuple with $h_{DA} \ne 0$
and $\xi_U(\tilde{\boldsymbol{\theta}}_{DU}) > 0$, $\tilde{L}_3(\tilde{\boldsymbol{\theta}}_{DU})
\le \kappa_U p_U + \kappa_A p_A$. -/
theorem tildeL3_le_weightedPower_of_isFeasibleHD3 {N : ℕ} {P : SystemParams}
    {C : Case3Channels N} {pU pA : ℝ} {θDU : Fin N → ℂ} (hfeas : IsFeasibleHD3 P C pU pA θDU)
    (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU θDU) :
    tildeL3 P C θDU ≤ weightedPower P pU pA := by
  rcases hfeas with ⟨hpU, hpA, hrateA, hrateD, _⟩
  rw [tildeL3_def]
  exact hd_power_elim P hpU hpA hxiU (sq_pos_of_pos (norm_pos_iff.mpr hhDA)) hrateA hrateD

/-- Global optimality of $\tilde{\boldsymbol{\theta}}_{DU}^{**}$ for the HD Case 3 objective
$\tilde{L}_3$ over all unit-modulus passive beamforming vectors with positive UL channel gain. -/
theorem tildeL3_cgm_le {N : ℕ} (P : SystemParams) (C : Case3Channels N) {θDU : Fin N → ℂ}
    (hθDU : IsUnitModulus θDU) (hxiU : 0 < C.xiU θDU) :
    tildeL3 P C (cgmThetaDU3 C) ≤ tildeL3 P C θDU := by
  have hU_le := xiU_le_cgmThetaDU3 C hθDU
  have hnumU : 0 < P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq := by
    have h1 := P.κU_pos
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (2 * P.γA) :=
      Real.one_lt_rpow (by norm_num) (by linarith [P.γA_pos])
    have h3 := P.σASq_pos
    positivity
  rw [tildeL3_def, tildeL3_def]
  have h1 :
      P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.xiU (cgmThetaDU3 C)) ≤
        P.κU * ((2 : ℝ) ^ (2 * P.γA) - 1) * P.σASq / (2 * C.xiU θDU) :=
    div_le_div_of_nonneg_left hnumU.le (by positivity) (by linarith)
  linarith

/-- Normalized FD-vs-HD comparison threshold $U_3(P, C)$ for centralized UL-side IRS deployment
(Case 3) under CGM passive beamforming. -/
noncomputable def U3 {N : ℕ} (P : SystemParams) (C : Case3Channels N) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖C.hDA‖ ^ 2 /
      (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
    P.κA * ((2 : ℝ) ^ P.γD - 1) *
      (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 -
        2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖) * P.σDSq /
      (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
    P.κA * ‖star C.fTildeDU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 / (N : ℝ) ^ 2

theorem U3_def {N : ℕ} (P : SystemParams) (C : Case3Channels N) :
    U3 P C =
      P.κU * ((2 : ℝ) ^ P.γA - 1) * ‖C.hDA‖ ^ 2 /
          (4 * ((2 : ℝ) ^ P.γD - 1) * (N : ℝ) ^ 2) +
        P.κA * ((2 : ℝ) ^ P.γD - 1) *
          (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 -
            2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖) * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) -
        P.κA * ‖star C.fTildeDU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 / (N : ℝ) ^ 2 := rfl

/-- Scaled lower bound on the HD-minus-FD Case 3 power gap under CGM passive beamforming. -/
theorem U3_sub_le_scaled_diff {N : ℕ} (P : SystemParams) {C : Case3Channels N}
    (hN : 0 < N) (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU (cgmThetaDU3 C)) :
    U3 P C - P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤
      ‖C.hDA‖ ^ 2 * C.xiU (cgmThetaDU3 C) *
        (tildeL3 P C (cgmThetaDU3 C) - L3 P C (cgmThetaDU3 C)) /
        (2 * ((2 : ℝ) ^ P.γD - 1) * P.σASq * ((2 : ℝ) ^ P.γA - 1) * (N : ℝ) ^ 2) := by
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  have hhDAsq : 0 < ‖C.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have h2A := two_rpow_γA_sub_one_pos P
  have h2D := two_rpow_γD_sub_one_pos P
  have hσA := P.σASq_pos
  have hσD := P.σDSq_pos
  have hκA := P.κA_pos
  have hgap := two_term_scaled_gap_eq P (C.xiDU (cgmThetaDU3 C)) hxiU.ne' hhDAsq.ne' hN
  rw [tildeL3_def, L3_def, add_right_comm _ (γBar3 P / C.xiU (cgmThetaDU3 C)), hgap, U3_def]
  have hdU :
      ‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 -
        2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖ ≤ C.xiU (cgmThetaDU3 C) := by
    rw [Case3Channels.xiU_def]
    exact norm_sq_sub_le_norm_add_sq C.hAU (star C.fTildeAU ⬝ᵥ cgmThetaDU3 C)
  have hDU :
      C.xiDU (cgmThetaDU3 C) ≤
        2 * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ cgmThetaDU3 C‖ ^ 2) := by
    rw [Case3Channels.xiDU_def]
    exact norm_add_two_sq_le C.g (star C.fTildeDU ⬝ᵥ cgmThetaDU3 C)
  have hterm2 :
      P.κA * ((2 : ℝ) ^ P.γD - 1) *
          (‖C.hAU‖ ^ 2 + ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 -
            2 * ‖C.hAU‖ * ‖star C.fTildeAU ⬝ᵥ cgmThetaDU3 C‖) * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) ≤
        P.κA * ((2 : ℝ) ^ P.γD - 1) * C.xiU (cgmThetaDU3 C) * P.σDSq /
          (4 * ((2 : ℝ) ^ P.γA - 1) * P.σASq * (N : ℝ) ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [mul_pos (mul_pos hκA h2D) hσD]
  have hterm3 :
      P.κA * C.xiDU (cgmThetaDU3 C) / (2 * (N : ℝ) ^ 2) ≤
        P.κA * ‖star C.fTildeDU ⬝ᵥ cgmThetaDU3 C‖ ^ 2 / (N : ℝ) ^ 2 +
          P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 := by
    have hmul :
        P.κA * C.xiDU (cgmThetaDU3 C) ≤
          2 * P.κA * (‖C.g‖ ^ 2 + ‖star C.fTildeDU ⬝ᵥ cgmThetaDU3 C‖ ^ 2) := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ 2)
    convert hdiv using 1
    field_simp [hNsq.ne']
    ring
  linarith

/-- Deterministic Case 3 FD-vs-HD power comparison under CGM passive beamforming:
if $N > 0$, $h_{DA} \ne 0$, $\xi_U(\tilde{\boldsymbol{\theta}}_{DU}^{**}) > 0$, and
$\frac{\kappa_A \|g\|^2}{N^2} \le U_3(P, C)$, then
$L_3(\tilde{\boldsymbol{\theta}}_{DU}^{**}) \le
\tilde{L}_3(\tilde{\boldsymbol{\theta}}_{DU}^{**})$. -/
theorem case3_deterministic {N : ℕ} {P : SystemParams} {C : Case3Channels N}
    (hN : 0 < N) (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU (cgmThetaDU3 C))
    (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U3 P C) :
    L3 P C (cgmThetaDU3 C) ≤ tildeL3 P C (cgmThetaDU3 C) := by
  have hbd := (sub_nonneg.mpr hcond).trans (U3_sub_le_scaled_diff P hN hhDA hxiU)
  exact le_of_mul_div_nonneg (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hhDA)) hxiU)
    (scaled_den_pos P (by norm_num) hN) hbd

/-- Deterministic Case 3 FD-vs-HD comparison against any unit-modulus HD beamforming vector
$\tilde{\boldsymbol{\theta}}_{DU}$ with $\xi_U(\tilde{\boldsymbol{\theta}}_{DU}) > 0$. -/
theorem case3_deterministic_le_tildeL3 {N : ℕ} {P : SystemParams} {C : Case3Channels N}
    {θDU : Fin N → ℂ} (hN : 0 < N) (hhDA : C.hDA ≠ 0) (hθDU : IsUnitModulus θDU)
    (hxiU : 0 < C.xiU θDU) (hcond : P.κA * ‖C.g‖ ^ 2 / (N : ℝ) ^ 2 ≤ U3 P C) :
    L3 P C (cgmThetaDU3 C) ≤ tildeL3 P C θDU := by
  have hcgmU : 0 < C.xiU (cgmThetaDU3 C) := hxiU.trans_le (xiU_le_cgmThetaDU3 C hθDU)
  exact (case3_deterministic hN hhDA hcgmU hcond).trans (tildeL3_cgm_le P C hθDU hxiU)

/-! ### Deterministic Deployment Comparison Bounds -/

/-- Closed-form deterministic upper bound $\tilde{U}(\boldsymbol{\theta}_U^{**},
\boldsymbol{\theta}_D^{**})$ on the FD Case 1 weighted transmit power under CGM passive
beamforming. -/
noncomputable def tildeU1 {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) : ℝ :=
  3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 +
      ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) /
    ((‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
        2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) *
      (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
        2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖)) +
    γBar2 P / (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
        2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) +
    γBar3 P / (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
        2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖)

theorem tildeU1_def {N₁ N₂ : ℕ} (P : SystemParams) (C : Case1Channels N₁ N₂) :
    tildeU1 P C =
      3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 +
          ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) /
        ((‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
            2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) *
          (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
            2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖)) +
        γBar2 P / (‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
            2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖) +
        γBar3 P / (‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
            2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖) := rfl

/-- Deterministic upper bound on FD Case 1 power consumption: whenever
$\|h_{AU}\| \ne \|\mathbf{f}_{AU}^H \boldsymbol{\theta}_U^{**}\|$ and
$\|h_{DA}\| \ne \|\mathbf{g}_{DA}^H \boldsymbol{\theta}_D^{**}\|$,
$L_1(\boldsymbol{\theta}_U^{**}, \boldsymbol{\theta}_D^{**}) \le \tilde{U}_1(P, C)$. -/
theorem theorem3_upperBound {N₁ N₂ : ℕ} (P : SystemParams) {C : Case1Channels N₁ N₂}
    (hhAU : ‖C.hAU‖ ≠ ‖star C.fAU ⬝ᵥ cgmThetaU C‖)
    (hhDA : ‖C.hDA‖ ≠ ‖star C.gDA ⬝ᵥ cgmThetaD C‖) :
    L1 P C (cgmThetaU C) (cgmThetaD C) ≤ tildeU1 P C := by
  set dU : ℝ := ‖C.hAU‖ ^ 2 + ‖star C.fAU ⬝ᵥ cgmThetaU C‖ ^ 2 -
    2 * ‖C.hAU‖ * ‖star C.fAU ⬝ᵥ cgmThetaU C‖
  set dD : ℝ := ‖C.hDA‖ ^ 2 + ‖star C.gDA ⬝ᵥ cgmThetaD C‖ ^ 2 -
    2 * ‖C.hDA‖ * ‖star C.gDA ⬝ᵥ cgmThetaD C‖
  have hdU_pos : 0 < dU := by
    have heq : dU = (‖C.hAU‖ - ‖star C.fAU ⬝ᵥ cgmThetaU C‖) ^ 2 := by ring
    rw [heq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hhAU)
  have hdD_pos : 0 < dD := by
    have heq : dD = (‖C.hDA‖ - ‖star C.gDA ⬝ᵥ cgmThetaD C‖) ^ 2 := by ring
    rw [heq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hhDA)
  have hdU_le : dU ≤ C.lambdaU (cgmThetaU C) := by
    rw [Case1Channels.lambdaU_def]
    exact norm_sq_sub_le_norm_add_sq C.hAU (star C.fAU ⬝ᵥ cgmThetaU C)
  have hdD_le : dD ≤ C.lambdaD (cgmThetaD C) := by
    rw [Case1Channels.lambdaD_def]
    exact norm_sq_sub_le_norm_add_sq C.hDA (star C.gDA ⬝ᵥ cgmThetaD C)
  have hprod_le : dU * dD ≤ C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) := by
    calc
      dU * dD = dD * dU := mul_comm _ _
      _ ≤ C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C) :=
        mul_le_mul hdD_le hdU_le hdU_pos.le (hdD_pos.trans_le hdD_le).le
  have hγ1 := γBar1_pos P
  have hγ2 := γBar2_pos P
  have hγ3 := γBar3_pos P
  have hDU := lambdaDU_le_three_mul_sum_sq C (cgmThetaU C) (cgmThetaD C)
  have hlamDU := C.lambdaDU_nonneg (cgmThetaU C) (cgmThetaD C)
  have hterm1 :
      γBar1 P * C.lambdaDU (cgmThetaU C) (cgmThetaD C) /
          (C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C)) ≤
        3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 +
            ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) / (dU * dD) := by
    have h1 :
        γBar1 P * C.lambdaDU (cgmThetaU C) (cgmThetaD C) /
            (C.lambdaD (cgmThetaD C) * C.lambdaU (cgmThetaU C)) ≤
          γBar1 P * C.lambdaDU (cgmThetaU C) (cgmThetaD C) / (dU * dD) :=
      div_le_div_of_nonneg_left (mul_nonneg hγ1.le hlamDU) (mul_pos hdU_pos hdD_pos) hprod_le
    have h2 :
        γBar1 P * C.lambdaDU (cgmThetaU C) (cgmThetaD C) / (dU * dD) ≤
          3 * γBar1 P * (‖C.g‖ ^ 2 + ‖star C.fDU ⬝ᵥ cgmThetaU C‖ ^ 2 +
              ‖star C.gDU ⬝ᵥ cgmThetaD C‖ ^ 2) / (dU * dD) := by
      refine div_le_div_of_nonneg_right ?_ (mul_pos hdU_pos hdD_pos).le
      nlinarith
    exact h1.trans h2
  have hterm2 : γBar2 P / C.lambdaD (cgmThetaD C) ≤ γBar2 P / dD :=
    div_le_div_of_nonneg_left hγ2.le hdD_pos hdD_le
  have hterm3 : γBar3 P / C.lambdaU (cgmThetaU C) ≤ γBar3 P / dU :=
    div_le_div_of_nonneg_left hγ3.le hdU_pos hdU_le
  rw [L1_def, tildeU1_def]
  linarith

/-- Strict positive $N$-independent lower bound on the FD Case 2 objective: whenever
$h_{AU} \ne 0$ and $\omega_D(\boldsymbol{\theta}_{DU}) > 0$,
$0 < \frac{\bar{\gamma}_3}{\|h_{AU}\|^2} < L_2(\boldsymbol{\theta}_{DU})$. -/
theorem case2_lowerBound {N : ℕ} (P : SystemParams) {C : Case2Channels N} {θDU : Fin N → ℂ}
    (hhAU : C.hAU ≠ 0) (homD : 0 < C.omegaD θDU) :
    0 < γBar3 P / ‖C.hAU‖ ^ 2 ∧ γBar3 P / ‖C.hAU‖ ^ 2 < L2 P C θDU := by
  have hhAUsq : 0 < ‖C.hAU‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhAU)
  have hγ1 := γBar1_pos P
  have hγ2 := γBar2_pos P
  have hγ3 := γBar3_pos P
  have homDU := C.omegaDU_nonneg θDU
  have hpos3 : 0 < γBar3 P / ‖C.hAU‖ ^ 2 := div_pos hγ3 hhAUsq
  have hnonneg1 : 0 ≤ γBar1 P * C.omegaDU θDU / (‖C.hAU‖ ^ 2 * C.omegaD θDU) := by positivity
  have hpos2 : 0 < γBar2 P / C.omegaD θDU := div_pos hγ2 homD
  rw [L2_def]
  exact ⟨hpos3, by linarith⟩

/-- Strict positive $N$-independent lower bound on the FD Case 3 objective: whenever
$h_{DA} \ne 0$ and $\xi_U(\tilde{\boldsymbol{\theta}}_{DU}) > 0$,
$0 < \frac{\bar{\gamma}_2}{\|h_{DA}\|^2} < L_3(\tilde{\boldsymbol{\theta}}_{DU})$. -/
theorem case3_lowerBound {N : ℕ} (P : SystemParams) {C : Case3Channels N} {θDU : Fin N → ℂ}
    (hhDA : C.hDA ≠ 0) (hxiU : 0 < C.xiU θDU) :
    0 < γBar2 P / ‖C.hDA‖ ^ 2 ∧ γBar2 P / ‖C.hDA‖ ^ 2 < L3 P C θDU := by
  have hhDAsq : 0 < ‖C.hDA‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hhDA)
  have hγ1 := γBar1_pos P
  have hγ2 := γBar2_pos P
  have hγ3 := γBar3_pos P
  have hxiDU := C.xiDU_nonneg θDU
  have hpos2 : 0 < γBar2 P / ‖C.hDA‖ ^ 2 := div_pos hγ2 hhDAsq
  have hnonneg1 : 0 ≤ γBar1 P * C.xiDU θDU / (‖C.hDA‖ ^ 2 * C.xiU θDU) := by positivity
  have hpos3 : 0 < γBar3 P / C.xiU θDU := div_pos hγ3 hxiU
  rw [L3_def]
  exact ⟨hpos2, by linarith⟩

end Papers.arxiv_2012_07218
