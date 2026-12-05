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

public import Papers.arxiv_2012_07218.PassiveBeamformingBCD
public import Papers.arxiv_2012_07218.PowerComparison
public import Papers.arxiv_2012_07218.RayleighAsymptotics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Provides compiling counterexamples on genuine carriers (`SystemParams`, `Case1Channels`,
`Case2Channels`, `RayleighChannelProcess`, `Case2RayleighProcess`) witnessing all six mathematical
discrepancies documented in `README.md#formalization-notes` for `arXiv:2012.07218v1`:

1. **Transposed IRS 1 / IRS 2 variance pairing in Eq. (13) and
   Appendix A Eqs. (43)–(45)**: `erratum1_transposed_limit_ne_true_limit`.
2. **Spurious non-vanishing $16|h_{DA}|^2$ numerator term in Eq. (22)**:
   `erratum2_case2_limit_ne_eq22`.
3. **Real auxiliary variable $v \in \mathbb{R}$ in Theorem 4 and modulus
   numerator in Appendix D Eq. (57)**:
   `erratum3_real_v_and_modulus_v_fail_for_trans_prob`.
4. **Phase-angle vector $\boldsymbol{\phi}_D$ after Eq. (31) and
   parenthesization in Eq. (33)**:
   `erratum4_phiD_substitution_and_conj_paren_fail`.
5. **Minus-sign phase alignment $\exp(j(\angle h - \angle v))$ in Eqs. (11), (20) and Appendix A
   (`manuscript.tex:380, 449, 823`)**: `erratum5_cgm_minus_sign_fails`.
6. **Subproblem uniqueness claim in Bertsekas convergence invocation (`manuscript.tex:641`)**:
   `erratum6_bertsekas_uniqueness_fails`.

## Main declarations

- `Papers.arxiv_2012_07218.unitSystemParams`,
  `Papers.arxiv_2012_07218.imagChannelCase1`,
  `Papers.arxiv_2012_07218.unitOneElementChannels`,
  `Papers.arxiv_2012_07218.cgmSignCase1`,
  `Papers.arxiv_2012_07218.cgmSignCase2`,
  `Papers.arxiv_2012_07218.degenerateSubproblemCase1`.
- `Papers.arxiv_2012_07218.erratum1PaperLimit`,
  `Papers.arxiv_2012_07218.erratum1_transposed_limit_ne_true_limit`.
- `Papers.arxiv_2012_07218.erratum2PaperLimit`,
  `Papers.arxiv_2012_07218.erratum2_case2_limit_ne_eq22`.
- `Papers.arxiv_2012_07218.erratum3_real_v_and_modulus_v_fail_for_trans_prob`.
- `Papers.arxiv_2012_07218.erratum4_phiD_substitution_and_conj_paren_fail`.
- `Papers.arxiv_2012_07218.erratum5_cgm_minus_sign_fails`.
- `Papers.arxiv_2012_07218.erratum6_bertsekas_uniqueness_fails`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2012.07218v1`):
- `\label{condition22}`, `\label{proof_of_The1}`: Eq. (13) and Appendix A Eqs. (43)–(45).
- `\label{condition2}`: Eq. (22).
- `\label{trans_prob}`, `\label{appendixCCCCC1}`: Theorem 4 and Appendix D Eq. (57).
- `\label{phi1_subproblem_trans}`, `\label{phi2_subproblem}`: display after Eq. (31), and Eq. (33).
- `\label{eq:suboptimal1111}`, `\label{eq:suboptima2222}`: Eqs. (11), (20) and `manuscript.tex:823`.
- Section IV-B (`manuscript.tex:641`): BCD subproblem uniqueness claim.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory Real
open scoped ComplexOrder

namespace Papers.arxiv_2012_07218

/-- Canonical unit system parameters $\kappa_U = \kappa_A = \sigma_A^2 = \sigma_D^2 = \gamma_A =
\gamma_D = 1 > 0$. -/
def unitSystemParams : SystemParams where
  κU := 1
  κA := 1
  σASq := 1
  σDSq := 1
  γA := 1
  γD := 1
  κU_pos := zero_lt_one
  κA_pos := zero_lt_one
  σASq_pos := zero_lt_one
  σDSq_pos := zero_lt_one
  γA_pos := zero_lt_one
  γD_pos := zero_lt_one

/-- Literal right-hand side of Eq. (13) in `arXiv:2012.07218v1`, where
$(f_{IU}, f_{AI})$ and $(g_{IA}, g_{DI})$ are transposed. -/
noncomputable def erratum1PaperLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : RayleighChannelProcess Ω μ) (ρ : ℝ) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) * (1 - ρ) ^ 2 * Real.pi ^ 2 * R.ϱfIU ^ 2 * R.ϱfAI ^ 2 /
      (96 * ((2 : ℝ) ^ P.γD - 1)) +
    γBar2 P * Real.pi ^ 2 * R.ϱgIA ^ 2 * R.ϱgDI ^ 2 * ρ ^ 2 /
      (96 * ((2 : ℝ) ^ P.γA - 1) * P.σASq)

/-- **Counterexample to Eq. (13) and Appendix A Eqs. (43)–(45).**
On the canonical `RayleighChannelProcess` with asymmetric link variances
$\varrho_{f_{IU}} = \varrho_{f_{AI}} = 1$ and $\varrho_{g_{IA}} = \varrho_{g_{DI}} = 2$ at split
ratio $\rho = 1/3 \in (0, 1)$, the true almost-sure limit `theorem1Limit` equals
$65\pi^2 / 864$, whereas the paper's transposed formula `erratum1PaperLimit` evaluates to
$20\pi^2 / 864 \ne 65\pi^2 / 864$. -/
theorem erratum1_transposed_limit_ne_true_limit :
    let P := unitSystemParams
    let R := canonicalRayleighChannelProcess 1 1 1
      (ϱfIU := 1) (ϱfAI := 1) (ϱfDI := 1) (ϱgIA := 2) (ϱgDI := 2) (ϱgIU := 1)
      zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one
    theorem1Limit P R (1 / 3) = 65 * Real.pi ^ 2 / 864 ∧
      erratum1PaperLimit P R (1 / 3) = 20 * Real.pi ^ 2 / 864 ∧
      theorem1Limit P R (1 / 3) ≠ erratum1PaperLimit P R (1 / 3) := by
  dsimp only
  have hpi : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have htrue : theorem1Limit unitSystemParams
      (canonicalRayleighChannelProcess 1 1 1
        (ϱfIU := 1) (ϱfAI := 1) (ϱfDI := 1) (ϱgIA := 2) (ϱgDI := 2) (ϱgIU := 1)
        zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one) (1 / 3) =
      65 * Real.pi ^ 2 / 864 := by
    rw [theorem1Limit_def, γBar2_def]
    dsimp only [unitSystemParams]
    simp only [canonicalRayleighChannelProcess_ϱfIU, canonicalRayleighChannelProcess_ϱfAI,
      canonicalRayleighChannelProcess_ϱgIA, canonicalRayleighChannelProcess_ϱgDI]
    norm_num
    ring
  have hpaper : erratum1PaperLimit unitSystemParams
      (canonicalRayleighChannelProcess 1 1 1
        (ϱfIU := 1) (ϱfAI := 1) (ϱfDI := 1) (ϱgIA := 2) (ϱgDI := 2) (ϱgIU := 1)
        zero_lt_one zero_lt_one zero_lt_one (by norm_num) (by norm_num) zero_lt_one) (1 / 3) =
      20 * Real.pi ^ 2 / 864 := by
    rw [erratum1PaperLimit, γBar2_def]
    dsimp only [unitSystemParams]
    simp only [canonicalRayleighChannelProcess_ϱfIU, canonicalRayleighChannelProcess_ϱfAI,
      canonicalRayleighChannelProcess_ϱgIA, canonicalRayleighChannelProcess_ϱgDI]
    norm_num
    ring
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  linarith

/-- Literal right-hand side of Eq. (22) in `arXiv:2012.07218v1`, retaining
the non-vanishing $16|h_{DA}|^2$ term in the numerator. -/
noncomputable def erratum2PaperLimit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : SystemParams) (R : Case2RayleighProcess Ω μ) : ℝ :=
  P.κU * ((2 : ℝ) ^ P.γA - 1) * (16 * ‖R.hDA‖ ^ 2 + Real.pi ^ 2 * R.ϱgTildeIA ^ 2 *
      R.ϱgTildeDI ^ 2) / (64 * ((2 : ℝ) ^ P.γD - 1))

/-- **Counterexample to Eq. (22).**
Whenever $h_{DA} \ne 0$ (here $h_{DA} = 1$), the true almost-sure limit `theorem2Limit` of
$U(\boldsymbol{\theta}_{DU}^{**})$ is $\pi^2 / 64$, whereas Eq. (22) includes the spurious
constant $16|h_{DA}|^2 / 64 = 1/4 > 0$ and strictly overestimates the limit. -/
theorem erratum2_case2_limit_ne_eq22 :
    let P := unitSystemParams
    let R := (canonicalRayleighChannelProcess 1 1 1
      (ϱfIU := 1) (ϱfAI := 1) (ϱfDI := 1) (ϱgIA := 1) (ϱgDI := 1) (ϱgIU := 1)
      zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one).toCase2
    theorem2Limit P R = Real.pi ^ 2 / 64 ∧
      erratum2PaperLimit P R = 1 / 4 + Real.pi ^ 2 / 64 ∧
      theorem2Limit P R < erratum2PaperLimit P R := by
  dsimp only
  have htrue : theorem2Limit unitSystemParams
      (canonicalRayleighChannelProcess 1 1 1
        (ϱfIU := 1) (ϱfAI := 1) (ϱfDI := 1) (ϱgIA := 1) (ϱgDI := 1) (ϱgIU := 1)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one).toCase2 =
      Real.pi ^ 2 / 64 := by
    rw [theorem2Limit_def]
    dsimp only [unitSystemParams]
    simp only [RayleighChannelProcess.toCase2_ϱgTildeIA,
      RayleighChannelProcess.toCase2_ϱgTildeDI,
      canonicalRayleighChannelProcess_ϱgIA, canonicalRayleighChannelProcess_ϱgDI]
    norm_num
  have hpaper : erratum2PaperLimit unitSystemParams
      (canonicalRayleighChannelProcess 1 1 1
        (ϱfIU := 1) (ϱfAI := 1) (ϱfDI := 1) (ϱgIA := 1) (ϱgDI := 1) (ϱgIU := 1)
        zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one).toCase2 =
      1 / 4 + Real.pi ^ 2 / 64 := by
    rw [erratum2PaperLimit]
    dsimp only [unitSystemParams]
    simp only [RayleighChannelProcess.toCase2_hDA,
      RayleighChannelProcess.toCase2_ϱgTildeIA, RayleighChannelProcess.toCase2_ϱgTildeDI,
      canonicalRayleighChannelProcess_hDA, canonicalRayleighChannelProcess_ϱgIA,
      canonicalRayleighChannelProcess_ϱgDI]
    norm_num
    ring
  refine ⟨htrue, hpaper, ?_⟩
  rw [htrue, hpaper]
  linarith

/-- Non-degenerate 2-element Case 1 channel ($N_1 = N_2 = 2 \ge 1$) with nonzero IRS link vectors
and purely imaginary complex numerator $b = 4i$ at $\boldsymbol{\phi}_U = \boldsymbol{\phi}_D =
\mathbf{0}$. -/
noncomputable def imagChannelCase1 : Case1Channels 2 2 where
  hAU := 1
  hDA := Complex.I
  g := 0
  fIU := ![1, 1]
  fAI := ![(1 / 2 : ℂ), (1 / 2 : ℂ)]
  fDI := ![(1 : ℂ), (-1 : ℂ)]
  gIA := ![1, 1]
  gDI := ![(-Complex.I / 2), (-Complex.I / 2)]
  gIU := ![(1 : ℂ), (-1 : ℂ)]

/-- **Counterexample to $v \in \mathbb{R}$ in Theorem 4 and the modulus
numerator in Appendix D Eq. (57).**
For `unitSystemParams` and the non-degenerate 2-element channel `imagChannelCase1` ($N_1 = N_2 = 2$,
all nonzero IRS link vectors) at $\boldsymbol{\phi}_U = \boldsymbol{\phi}_D = \mathbf{0}$:
1. The true complex optimal multiplier $v^* = b / a = i / 2 \in \mathbb{C} \setminus \mathbb{R}$
   achieves $\Phi(v^*, \boldsymbol{\phi}) = -2 < 0$.
2. Every real scalar $t \in \mathbb{R}$ satisfies $\Phi(t, \boldsymbol{\phi}) = 8t^2 \ge 0 > -2$,
   so restricting $v \in \mathbb{R}$ fails to reach the minimum $-2$.
3. Evaluating at the modulus ratio $v_{\mathrm{mod}} = |b|/a = 1/2$ written in Eq. (57) gives
   $\Phi(v_{\mathrm{mod}}, \boldsymbol{\phi}) = 2 \ne -2$. -/
theorem erratum3_real_v_and_modulus_v_fail_for_trans_prob :
    let P := unitSystemParams
    let C := imagChannelCase1
    let φU : Fin 2 → ℝ := 0
    let φD : Fin 2 → ℝ := 0
    let vMod : ℂ := ((‖C.hDA + star C.gDA ⬝ᵥ phaseVec φD‖ *
        ‖C.hAU + star C.fAU ⬝ᵥ phaseVec φU‖) /
      denomPow1 P C (phaseVec φU) (phaseVec φD) : ℝ)
    bcdUpdateV P C φU φD = Complex.I / 2 ∧
      quadTransformObj1 P C (bcdUpdateV P C φU φD) φU φD = -2 ∧
      (∀ t : ℝ, 0 ≤ quadTransformObj1 P C (t : ℂ) φU φD) ∧
      quadTransformObj1 P C vMod φU φD = 2 := by
  dsimp only
  have hphase0 : phaseVec (0 : Fin 2 → ℝ) = ![1, 1] := by
    ext i
    fin_cases i <;> simp [phaseVec_apply]
  have hfAU : imagChannelCase1.fAU = ![(1 / 2 : ℂ), (1 / 2 : ℂ)] := by
    ext i; fin_cases i <;> simp [Case1Channels.fAU_def, cascadedChannel_apply, imagChannelCase1]
  have hgDA : imagChannelCase1.gDA = ![(-Complex.I / 2), (-Complex.I / 2)] := by
    ext i; fin_cases i <;> simp [Case1Channels.gDA_def, cascadedChannel_apply, imagChannelCase1]
  have hfDU : imagChannelCase1.fDU = ![(1 : ℂ), (-1 : ℂ)] := by
    ext i; fin_cases i <;> simp [Case1Channels.fDU_def, cascadedChannel_apply, imagChannelCase1]
  have hgDU : imagChannelCase1.gDU = ![(-Complex.I / 2), (Complex.I / 2)] := by
    ext i; fin_cases i <;>
      simp [Case1Channels.gDU_def, cascadedChannel_apply, imagChannelCase1, neg_div]
  have hUsum :
      imagChannelCase1.hAU + star imagChannelCase1.fAU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) = 2 := by
    rw [hphase0, hfAU]
    simp [dotProduct, Fin.sum_univ_two, imagChannelCase1, Complex.conj_ofNat]
    norm_num
  have hDsum : imagChannelCase1.hDA + star imagChannelCase1.gDA ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) =
      2 * Complex.I := by
    rw [hphase0, hgDA]
    simp [dotProduct, Fin.sum_univ_two, imagChannelCase1, map_div₀, Complex.conj_ofNat]
    ring
  have hDUsum : imagChannelCase1.g + star imagChannelCase1.fDU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) +
      star imagChannelCase1.gDU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) = 0 := by
    rw [hphase0, hfDU, hgDU]
    simp [dotProduct, Fin.sum_univ_two, imagChannelCase1, map_div₀, Complex.conj_ofNat]
    ring
  have hden : denomPow1 unitSystemParams imagChannelCase1
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) = 8 := by
    rw [denomPow1_def, γBar1_def, γBar2_def, γBar3_def, Case1Channels.lambdaU_def,
      Case1Channels.lambdaD_def, Case1Channels.lambdaDU_def, hUsum, hDsum, hDUsum]
    dsimp only [unitSystemParams]
    norm_num
  have hnum : numerAmp1 imagChannelCase1
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) = 4 * Complex.I := by
    rw [numerAmp1_def, hDsum, hUsum]
    ring
  have hv : bcdUpdateV unitSystemParams imagChannelCase1 (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) =
      Complex.I / 2 := by
    rw [bcdUpdateV_def, hnum, hden]
    push_cast
    ring
  have hopt : quadTransformObj1 unitSystemParams imagChannelCase1
      (bcdUpdateV unitSystemParams imagChannelCase1 (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ))
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = -2 := by
    rw [quadTransformObj1_bcdUpdateV (by rw [hden]; norm_num), hnum, hden]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    norm_num
  refine ⟨hv, hopt, fun t ↦ ?_, ?_⟩
  · rw [quadTransformObj1_eq, hnum, hden]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.star_def,
      Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.im_ofNat, mul_zero, mul_one, mul_comm (t ^ 2) 8]
    nlinarith [sq_nonneg t]
  · rw [quadTransformObj1_eq, hnum, hden, hDsum, hUsum]
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    norm_num

/-- One-element Case 1 channel with unit direct and cascaded links for testing Eq. (31) and
Eq. (33) algebra. -/
def unitOneElementChannels : Case1Channels 1 1 where
  hAU := 1
  hDA := 1
  g := 0
  fIU := fun _ ↦ 1
  fAI := fun _ ↦ 1
  fDI := fun _ ↦ 0
  gIA := fun _ ↦ 1
  gDI := fun _ ↦ 1
  gIU := fun _ ↦ 0

/-- **Counterexample to the display after Eq. (31) and Eq. (33).**
For `unitSystemParams`, `unitOneElementChannels`, $v = i$, $\boldsymbol{\phi}_U = [0]$, and
$\boldsymbol{\phi}_D = [\pi/2]$:
1. Replacing $\boldsymbol{\psi}_D = \exp(j\boldsymbol{\phi}_D) = [i]$ by the phase-angle vector
   $\boldsymbol{\phi}_D = [\pi/2]$ in $\mathbf{b}_{\psi_U}$ (display after Eq. (31)) alters
   $\mathbf{b}_{\psi_U}$ and breaks the quadratic-form identity `quadTransformObj1_eq_quadFormU`.
2. Misplacing the closing parenthesis in
   `\textrm{conj}(v(h_{DA})+\mathbf{g}^H_{DA}\boldsymbol{\psi}_{D})` (Eq. (33)) produces
   $\overline{v h_{DA} + \mathbf{g}_{DA}^H \boldsymbol{\psi}_D} = -2i \ne 1 - i =
   \overline{v}(h_{DA} + \mathbf{g}_{DA}^H \boldsymbol{\psi}_D)$. -/
theorem erratum4_phiD_substitution_and_conj_paren_fail :
    let P := unitSystemParams
    let C := unitOneElementChannels
    let v : ℂ := Complex.I
    let φU : Fin 1 → ℝ := fun _ ↦ 0
    let φD : Fin 1 → ℝ := fun _ ↦ Real.pi / 2
    let φDComplex : Fin 1 → ℂ := fun i ↦ (φD i : ℂ)
    vecBU P C v (phaseVec φD) 0 ≠ vecBU P C v φDComplex 0 ∧
      quadTransformObj1 P C v φU φD ≠
        (star (phaseVec φU) ⬝ᵥ (matrixAU P C v *ᵥ phaseVec φU) -
            2 * (star (phaseVec φU) ⬝ᵥ vecBU P C v φDComplex)).re +
          ‖v‖ ^ 2 * (γBar1 P * ‖C.g + star C.gDU ⬝ᵥ phaseVec φD‖ ^ 2 +
            γBar2 P * ‖C.hAU‖ ^ 2 + γBar3 P * C.lambdaD (phaseVec φD)) -
          2 * (star v * (C.hDA + star C.gDA ⬝ᵥ phaseVec φD) * C.hAU).re ∧
      star (v * C.hDA + star C.gDA ⬝ᵥ phaseVec φD) ≠
        star v * (C.hDA + star C.gDA ⬝ᵥ phaseVec φD) := by
  dsimp only
  have hpsiD : phaseVec (fun _ : Fin 1 ↦ Real.pi / 2) 0 = Complex.I := by
    rw [phaseVec_apply]
    simp [Complex.exp_pi_div_two_mul_I]
  have hvec : vecBU unitSystemParams unitOneElementChannels Complex.I
      (phaseVec (fun _ : Fin 1 ↦ Real.pi / 2)) 0 ≠
      vecBU unitSystemParams unitOneElementChannels Complex.I
        (fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ Real.pi / 2) i : ℂ)) 0 := by
    simp only [vecBU_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, hpsiD]
    rw [Case1Channels.fAU_def, Case1Channels.gDA_def, Case1Channels.fDU_def,
      Case1Channels.gDU_def]
    dsimp only [unitSystemParams, unitOneElementChannels]
    simp only [cascadedChannel_apply, star_one, star_zero, one_mul, zero_mul, mul_one,
      Complex.norm_I, one_pow, Complex.ofReal_one, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal]
    intro h
    have him := congr_arg Complex.im h
    simp at him
  have hquad : quadTransformObj1 unitSystemParams unitOneElementChannels Complex.I
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ Real.pi / 2) ≠
      (star (phaseVec (fun _ : Fin 1 ↦ 0)) ⬝ᵥ
            (matrixAU unitSystemParams unitOneElementChannels Complex.I *ᵥ
              phaseVec (fun _ : Fin 1 ↦ 0)) -
          2 * (star (phaseVec (fun _ : Fin 1 ↦ 0)) ⬝ᵥ
            vecBU unitSystemParams unitOneElementChannels Complex.I
              (fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ Real.pi / 2) i : ℂ)))).re +
        ‖Complex.I‖ ^ 2 *
          (γBar1 unitSystemParams *
              ‖unitOneElementChannels.g +
                star unitOneElementChannels.gDU ⬝ᵥ phaseVec (fun _ : Fin 1 ↦ Real.pi / 2)‖ ^ 2 +
            γBar2 unitSystemParams * ‖unitOneElementChannels.hAU‖ ^ 2 +
            γBar3 unitSystemParams *
              unitOneElementChannels.lambdaD (phaseVec (fun _ : Fin 1 ↦ Real.pi / 2))) -
        2 * (star Complex.I *
          (unitOneElementChannels.hDA +
            star unitOneElementChannels.gDA ⬝ᵥ phaseVec (fun _ : Fin 1 ↦ Real.pi / 2)) *
          unitOneElementChannels.hAU).re := by
    rw [quadTransformObj1_eq_quadFormU]
    intro h
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at h
    have heq : (star (phaseVec (fun _ : Fin 1 ↦ 0)) ⬝ᵥ
          vecBU unitSystemParams unitOneElementChannels Complex.I
            (phaseVec (fun _ : Fin 1 ↦ Real.pi / 2))).re =
        (star (phaseVec (fun _ : Fin 1 ↦ 0)) ⬝ᵥ
          vecBU unitSystemParams unitOneElementChannels Complex.I
            (fun i : Fin 1 ↦ ((fun _ : Fin 1 ↦ Real.pi / 2) i : ℂ))).re := by
      linarith
    simp only [vecBU_apply, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply] at heq
    rw [hpsiD] at heq
    simp only [phaseVec_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      star_one, one_mul] at heq
    rw [Case1Channels.fAU_def, Case1Channels.gDA_def, Case1Channels.fDU_def,
      Case1Channels.gDU_def] at heq
    dsimp only [unitSystemParams, unitOneElementChannels] at heq
    simp only [cascadedChannel_apply, star_one, star_zero, one_mul, zero_mul, mul_one,
      Complex.norm_I, one_pow, Complex.ofReal_one, Complex.star_def, Complex.conj_I,
      Complex.conj_ofReal, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at heq
    linarith
  have hconj : star (Complex.I * unitOneElementChannels.hDA +
      star unitOneElementChannels.gDA ⬝ᵥ phaseVec (fun _ : Fin 1 ↦ Real.pi / 2)) ≠
      star Complex.I * (unitOneElementChannels.hDA +
        star unitOneElementChannels.gDA ⬝ᵥ phaseVec (fun _ : Fin 1 ↦ Real.pi / 2)) := by
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.star_apply, hpsiD]
    rw [Case1Channels.gDA_def]
    dsimp only [unitOneElementChannels]
    simp only [cascadedChannel_apply, star_one, one_mul, mul_one, Complex.star_def,
      Complex.conj_I, map_add]
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
  exact ⟨hvec, hquad, hconj⟩

/-- 2-element Case 1 channel with $h_{AU} = h_{DA} = 1$ and $\mathbf{f}_{AU} = \mathbf{g}_{DA} =
[1, i]^T$ for refuting the minus-sign phase alignment in Eq. (11) and Appendix A. -/
def cgmSignCase1 : Case1Channels 2 2 where
  hAU := 1
  hDA := 1
  g := 0
  fIU := ![1, 1]
  fAI := ![1, Complex.I]
  fDI := ![1, 1]
  gIA := ![1, 1]
  gDI := ![1, Complex.I]
  gIU := ![1, 1]

/-- 2-element Case 2 channel with $h_{AU} = h_{DA} = 1$ and $\tilde{\mathbf{g}}_{DA} = [1, i]^T$
for refuting the minus-sign phase alignment in Eq. (20). -/
def cgmSignCase2 : Case2Channels 2 where
  hAU := 1
  hDA := 1
  g := 0
  gTildeIA := ![1, 1]
  gTildeDI := ![1, Complex.I]
  gTildeIU := ![1, 1]

/-- **Counterexample to the minus-sign phase alignment $\exp(j(\angle h - \angle v))$ in
Eq. (11), Eq. (20), and Appendix A
(`manuscript.tex:823`).**
For $h_{AU} = 1$ and $\mathbf{f}_{AU} = [1, i]^T$, the paper's minus-sign vector
$\boldsymbol{\theta}_{\mathrm{paper}} = \exp(j(\angle h_{AU}\mathbf{1} - \angle \mathbf{f}_{AU}))
= [1, -i]^T$ yields $\mathbf{f}_{AU}^H \boldsymbol{\theta}_{\mathrm{paper}} = 1 \cdot 1 + (-i)(-i)
= 0$, contradicting $|\mathbf{f}_{AU}^H \boldsymbol{\theta}_U^{**}| = \sum_n |f_{AU,n}| = 2$ in
`manuscript.tex:823` and yielding strictly smaller channel gain $\lambda_U = 1 < 9 =
\lambda_U(\boldsymbol{\theta}_U^{**})$ (and similarly $\omega_D = 1 < 9$ in Case 2). -/
theorem erratum5_cgm_minus_sign_fails :
    let θPaper : Fin 2 → ℂ := ![1, -Complex.I]
    IsUnitModulus θPaper ∧
      ‖star cgmSignCase1.fAU ⬝ᵥ θPaper‖ = 0 ∧
      cgmSignCase1.lambdaU θPaper < cgmSignCase1.lambdaU (cgmThetaU cgmSignCase1) ∧
      cgmSignCase2.omegaD θPaper < cgmSignCase2.omegaD (cgmThetaDU2 cgmSignCase2) := by
  dsimp only
  have hfAU : cgmSignCase1.fAU = ![1, Complex.I] := by
    ext i; fin_cases i <;> simp [Case1Channels.fAU_def, cascadedChannel_apply, cgmSignCase1]
  have hgDA2 : cgmSignCase2.gTildeDA = ![1, Complex.I] := by
    ext i; fin_cases i <;> simp [Case2Channels.gTildeDA_def, cascadedChannel_apply, cgmSignCase2]
  have hunit : IsUnitModulus (![1, -Complex.I] : Fin 2 → ℂ) := by
    intro i; fin_cases i <;> simp
  have hdot_paper : star cgmSignCase1.fAU ⬝ᵥ (![1, -Complex.I] : Fin 2 → ℂ) = 0 := by
    rw [hfAU]
    simp [dotProduct, Fin.sum_univ_two]
  have htheta1 : cgmThetaU cgmSignCase1 = ![1, Complex.I] := by
    ext i
    rw [cgmThetaU_def, hfAU]
    fin_cases i <;> simp [cgmSignCase1, phaseAlignVec_def]
  have htheta2 : cgmThetaDU2 cgmSignCase2 = ![1, Complex.I] := by
    ext i
    rw [cgmThetaDU2_def, hgDA2]
    fin_cases i <;> simp [cgmSignCase2, phaseAlignVec_def]
  have hlamU_paper : cgmSignCase1.lambdaU (![1, -Complex.I] : Fin 2 → ℂ) = 1 := by
    rw [Case1Channels.lambdaU_def, hdot_paper]
    simp [cgmSignCase1]
  have hlamU_true : cgmSignCase1.lambdaU (cgmThetaU cgmSignCase1) = 9 := by
    rw [Case1Channels.lambdaU_def, htheta1, hfAU]
    have hdot : star (![1, Complex.I] : Fin 2 → ℂ) ⬝ᵥ (![1, Complex.I] : Fin 2 → ℂ) = 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hdot]
    dsimp only [cgmSignCase1]
    norm_num
  have homegaD_paper : cgmSignCase2.omegaD (![1, -Complex.I] : Fin 2 → ℂ) = 1 := by
    rw [Case2Channels.omegaD_def, hgDA2]
    have hdot : star (![1, Complex.I] : Fin 2 → ℂ) ⬝ᵥ (![1, -Complex.I] : Fin 2 → ℂ) = 0 := by
      simp [dotProduct, Fin.sum_univ_two]
    rw [hdot]
    simp [cgmSignCase2]
  have homegaD_true : cgmSignCase2.omegaD (cgmThetaDU2 cgmSignCase2) = 9 := by
    rw [Case2Channels.omegaD_def, htheta2, hgDA2]
    have hdot : star (![1, Complex.I] : Fin 2 → ℂ) ⬝ᵥ (![1, Complex.I] : Fin 2 → ℂ) = 2 := by
      simp [dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hdot]
    dsimp only [cgmSignCase2]
    norm_num
  refine ⟨hunit, ?_, ?_, ?_⟩
  · rw [hdot_paper, norm_zero]
  · linarith
  · linarith

/-- 2-element Case 1 channel where $\bar{b}_{\psi_{U, 0}} = \bar{b}_{\psi_{U, 1}} = 0$ at the
stationary point $(v^*, \boldsymbol{\phi}_U^*, \boldsymbol{\phi}_D^*) = (1/2, \mathbf{0},
\mathbf{0})$, making $\Phi(v^*, \boldsymbol{\phi}_U, \boldsymbol{\phi}_D^*) \equiv -1/8$
constant across the entire torus $(S^1)^2$. -/
noncomputable def degenerateSubproblemCase1 : Case1Channels 2 2 where
  hAU := 1
  hDA := 1 / 4
  g := 0
  fIU := ![1, 1]
  fAI := ![-1 / 2, 0]
  fDI := ![0, 0]
  gIA := ![1, 1]
  gDI := ![1 / 4, 0]
  gIU := ![0, 0]

/-- **Counterexample to the subproblem uniqueness claim in Section IV-B (`manuscript.tex:641`).**
For `unitSystemParams` and `degenerateSubproblemCase1` at $(v^*, \boldsymbol{\phi}_U^*,
\boldsymbol{\phi}_D^*) = (1/2, \mathbf{0}, \mathbf{0})$:
1. $(v^*, \boldsymbol{\phi}_U^*, \boldsymbol{\phi}_D^*)$ is an exact fixed point of `bcdSweep`
   with $\bar{b}_{\psi_{U, 0}} = \bar{b}_{\psi_{U, 1}} = 0$.
2. For every $t \in \mathbb{R}$, $\Phi(v^*, [t, t]^T, \boldsymbol{\phi}_D^*) = -1/8$, so every
   point $(e^{it}, e^{is}) \in (S^1)^2$ is a global minimizer of the $\boldsymbol{\phi}_U$
   subproblems — refuting uniqueness both in $\mathbb{R}^{N_1}$ and modulo $2\pi$ on $(S^1)^{N_1}$
   (witnessed by $\boldsymbol{\psi}_U(\mathbf{0}) = [1, 1]^T \ne [-1, -1]^T =
   \boldsymbol{\psi}_U([\pi, \pi]^T)$). -/
theorem erratum6_bertsekas_uniqueness_fails :
    let P := unitSystemParams
    let C := degenerateSubproblemCase1
    let vStar : ℂ := 1 / 2
    let φUStar : Fin 2 → ℝ := 0
    let φDStar : Fin 2 → ℝ := 0
    let φUPi : Fin 2 → ℝ := fun _ ↦ Real.pi
    bcdSweep P C (vStar, φUStar, φDStar) = (vStar, φUStar, φDStar) ∧
      (∀ t : ℝ, quadTransformObj1 P C vStar (fun _ : Fin 2 ↦ t) φDStar = -1 / 8) ∧
      phaseVec φUStar ≠ phaseVec φUPi := by
  dsimp only
  have hphase0 : phaseVec (0 : Fin 2 → ℝ) = ![1, 1] := by
    ext i; fin_cases i <;> simp [phaseVec_apply]
  have hfAU : degenerateSubproblemCase1.fAU = ![(-1 / 2 : ℂ), 0] := by
    ext i; fin_cases i <;>
      simp [Case1Channels.fAU_def, cascadedChannel_apply, degenerateSubproblemCase1]
  have hgDA : degenerateSubproblemCase1.gDA = ![(1 / 4 : ℂ), 0] := by
    ext i; fin_cases i <;>
      simp [Case1Channels.gDA_def, cascadedChannel_apply, degenerateSubproblemCase1]
  have hfDU : degenerateSubproblemCase1.fDU = ![0, 0] := by
    ext i; fin_cases i <;>
      simp [Case1Channels.fDU_def, cascadedChannel_apply, degenerateSubproblemCase1]
  have hgDU : degenerateSubproblemCase1.gDU = ![0, 0] := by
    ext i; fin_cases i <;>
      simp [Case1Channels.gDU_def, cascadedChannel_apply, degenerateSubproblemCase1]
  have hUsum : degenerateSubproblemCase1.hAU +
      star degenerateSubproblemCase1.fAU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) = 1 / 2 := by
    rw [hphase0, hfAU]
    simp [dotProduct, Fin.sum_univ_two, degenerateSubproblemCase1, map_div₀, Complex.conj_ofNat]
    norm_num
  have hDsum : degenerateSubproblemCase1.hDA +
      star degenerateSubproblemCase1.gDA ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) = 1 / 2 := by
    rw [hphase0, hgDA]
    simp [dotProduct, Fin.sum_univ_two, degenerateSubproblemCase1, Complex.conj_ofNat]
    norm_num
  have hDUsum : degenerateSubproblemCase1.g +
      star degenerateSubproblemCase1.fDU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) +
      star degenerateSubproblemCase1.gDU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) = 0 := by
    rw [hphase0, hfDU, hgDU]
    simp [dotProduct, Fin.sum_univ_two, degenerateSubproblemCase1]
  have hv : bcdUpdateV unitSystemParams degenerateSubproblemCase1
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = 1 / 2 := by
    rw [bcdUpdateV_def, numerAmp1_def, denomPow1_def, γBar1_def, γBar2_def, γBar3_def,
      Case1Channels.lambdaU_def, Case1Channels.lambdaD_def, Case1Channels.lambdaDU_def,
      hUsum, hDsum, hDUsum]
    dsimp only [unitSystemParams]
    norm_num
  have hcoeffU : ∀ n : Fin 2, coeffBarBU unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) n = 0 := by
    intro n
    rw [coeffBarBU_def, hphase0, Fin.sum_univ_two]
    fin_cases n <;>
      { simp only [matrixAU_apply, vecBU_apply, hfAU, hfDU, hgDA, hgDU, γBar1_def, γBar2_def,
          Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct,
          Fin.sum_univ_two, unitSystemParams, Complex.star_def, map_div₀, map_neg, map_one,
          map_zero, Complex.conj_ofNat]
        dsimp only [degenerateSubproblemCase1]
        norm_num [Complex.conj_ofNat] }
  have hupdU0 : bcdUpdatePhiUCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) := by
    rw [bcdUpdatePhiUCoord_def, hcoeffU 0, Complex.arg_zero]
    ext i; fin_cases i <;> simp
  have hupdU1 : bcdUpdatePhiUCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 1 = (0 : Fin 2 → ℝ) := by
    rw [bcdUpdatePhiUCoord_def, hcoeffU 1, Complex.arg_zero]
    ext i; fin_cases i <;> simp
  have hswU : bcdSweepPhiU unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = (0 : Fin 2 → ℝ) := by
    rw [bcdSweepPhiU_def, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change bcdUpdatePhiUCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (bcdUpdatePhiUCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
        (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0) (0 : Fin 2 → ℝ) 1 = 0
    rw [hupdU0, hupdU1]
  have hcoeffD0 : coeffBarBD unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) 0 = (3 / 64 : ℝ) := by
    rw [coeffBarBD_def, hphase0, Fin.sum_univ_two]
    simp only [matrixAD_apply, vecBD_apply, hfAU, hfDU, hgDA, hgDU, γBar1_def, γBar3_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two,
      unitSystemParams, Complex.star_def]
    dsimp only [degenerateSubproblemCase1]
    norm_num [Complex.conj_ofNat]
  have hcoeffD1 : coeffBarBD unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (phaseVec (0 : Fin 2 → ℝ)) (phaseVec (0 : Fin 2 → ℝ)) 1 = 0 := by
    rw [coeffBarBD_def, hphase0, Fin.sum_univ_two]
    simp only [matrixAD_apply, vecBD_apply, hfAU, hfDU, hgDA, hgDU, γBar1_def, γBar3_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, Fin.sum_univ_two,
      unitSystemParams, Complex.star_def]
    dsimp only [degenerateSubproblemCase1]
    norm_num [Complex.conj_ofNat]
  have hupdD0 : bcdUpdatePhiDCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0 = (0 : Fin 2 → ℝ) := by
    rw [bcdUpdatePhiDCoord_def, hcoeffD0,
      Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 64)]
    ext i; fin_cases i <;> simp
  have hupdD1 : bcdUpdatePhiDCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 1 = (0 : Fin 2 → ℝ) := by
    rw [bcdUpdatePhiDCoord_def, hcoeffD1, Complex.arg_zero]
    ext i; fin_cases i <;> simp
  have hswD : bcdSweepPhiD unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) = (0 : Fin 2 → ℝ) := by
    rw [bcdSweepPhiD_def, Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_zero]
    change bcdUpdatePhiDCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
      (0 : Fin 2 → ℝ)
      (bcdUpdatePhiDCoord unitSystemParams degenerateSubproblemCase1 (1 / 2 : ℂ)
        (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) 0) 1 = 0
    rw [hupdD0, hupdD1]
  refine ⟨?_, fun t ↦ ?_, ?_⟩
  · rw [bcdSweep_def]
    dsimp only
    rw [hv, hswU, hswD]
  · set z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
    have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
    have hUt : degenerateSubproblemCase1.hAU +
        star degenerateSubproblemCase1.fAU ⬝ᵥ phaseVec (fun _ : Fin 2 ↦ t) =
        1 - (1 / 2 : ℂ) * z := by
      rw [hfAU]
      simp only [dotProduct, Fin.sum_univ_two, phaseVec_apply, Pi.star_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, degenerateSubproblemCase1,
        Complex.star_def, map_div₀, map_neg, map_one, map_zero, Complex.conj_ofNat,
        zero_mul, add_zero]
      change 1 + (-1 / 2 * z) = _
      ring
    have hDUt : degenerateSubproblemCase1.g +
        star degenerateSubproblemCase1.fDU ⬝ᵥ phaseVec (fun _ : Fin 2 ↦ t) +
        star degenerateSubproblemCase1.gDU ⬝ᵥ phaseVec (0 : Fin 2 → ℝ) = 0 := by
      rw [hfDU, hgDU]
      simp [dotProduct, Fin.sum_univ_two, degenerateSubproblemCase1]
    rw [quadTransformObj1_eq, numerAmp1_def, denomPow1_def, γBar1_def, γBar2_def, γBar3_def,
      Case1Channels.lambdaU_def, Case1Channels.lambdaD_def, Case1Channels.lambdaDU_def,
      hUt, hDsum, hDUt]
    dsimp only [unitSystemParams]
    have hnorm_sq : ‖1 - (1 / 2 : ℂ) * z‖ ^ 2 = 5 / 4 - z.re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hz_sq : z.re * z.re + z.im * z.im = 1 := by
        have := congr_arg (fun r : ℝ ↦ r ^ 2) hz_norm
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        simpa using this
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      nlinarith
    rw [hnorm_sq]
    simp only [norm_div, norm_one, norm_zero, Complex.norm_ofNat, Complex.star_def,
      Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, Complex.conj_re, Complex.conj_im]
    ring
  · intro h
    have h0 := congr_fun h 0
    simp [phaseVec_apply, Complex.exp_pi_mul_I] at h0
    norm_num at h0

end Papers.arxiv_2012_07218
