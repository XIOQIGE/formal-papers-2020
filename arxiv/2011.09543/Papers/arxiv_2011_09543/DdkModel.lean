module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09543.WhithamOperators
public import Papers.arxiv_2011_09543.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Solitary and Travelling Waves in the DDK Whitham–Boussinesq Model (Section 5.4)

This module formalizes Section 5.4 of Evgueni Dinvay, *Travelling waves in the Boussinesq type
systems* (`arXiv:2011.09543v2`, `draft_03.tex:1813-1870`), verifying Assumptions 1 and 2 and
proving existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation of solitary and
coupled travelling waves for the DDK (Dinvay–Dutykh–Kalisch) model (`K_c = 1`,
`K_a = K_b = K_d = K⁻¹`) via Theorem 1.

Note on the sign of `T` (see `README.md#formalization-notes`): as in Section 1
(`draft_03.tex:309`), the literal cubic formula displayed in Section 5.4 (`+K²(fgh)/2` at
`draft_03.tex:1843`, `ddkT_pos`) has the opposite sign from eliminating `η` in Eq. (1.2)
(`-K²(fgh)/2`, `ddkT`). Both operators satisfy `IsAdmissibleTrilinearOp (9 / 2) 0`;
`ddk_travelling_wave_existence` proves the coupled Eq. (1.2) theorem for `ddkT`, and
`ddk_solitary_existence_pos` records Eq. (1.3) existence for `ddkT_pos`.

## Main declarations

- `Papers.arxiv_2011_09543.ddkF`, `ddkG`, `ddkH`: multiplier symbols `F = K / 2`, `G = K^2`,
  and `H = K⁻¹` for the DDK model.
- `Papers.arxiv_2011_09543.exists_isAdmissibleSymbolQuadruple_ddk`:
  verification of Assumption 1 with `β = 0` and `sₕ = 1`.
- `Papers.arxiv_2011_09543.ddkT`, `ddkT_pos`, `isAdmissibleTrilinearOp_ddkT`,
  `isAdmissibleTrilinearOp_ddkT_pos`: cubic trilinear operators (`sₜ = 0`) matching Eq. (1.2) and
  the source-displayed formula (`draft_03.tex:1843`).
- `Papers.arxiv_2011_09543.ddkEta`, `SolvesDdkTravellingSys`,
  `solvesDdkTravellingSys_iff_solvesSolitaryEq`: exact equivalence between Eq. (1.2) and
  Eq. (1.3).
- `Papers.arxiv_2011_09543.ddk_travelling_wave_existence`,
  `Papers.arxiv_2011_09543.ddk_solitary_existence_pos`:
  existence, uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation for `s ≥ 1`.

## Source correspondence

- Section 5.4 (`DDK model`, Eq. (1.2), `draft_03.tex:1813-1870`):
  `SolvesDdkTravellingSys`, `ddk_travelling_wave_existence`, `ddk_solitary_existence_pos`
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

/-! ### Subsection 5.4: DDK (Dinvay–Dutykh–Kalisch) model -/

section DdkModel

/-- Quadratic multiplier symbol `F(ξ) = K(ξ) / 2` for the DDK model. -/
@[expose] def ddkF (ξ : ℝ) : ℝ := (1 / 2 : ℝ) * whithamK ξ

/-- Smoothing multiplier symbol `G(ξ) = K(ξ)^2` for the DDK model. -/
@[expose] def ddkG (ξ : ℝ) : ℝ := (whithamK ξ) ^ 2

/-- Inverse multiplier symbol `H(ξ) = K(ξ)⁻¹` for the DDK model. -/
@[expose] def ddkH (ξ : ℝ) : ℝ := (whithamK ξ)⁻¹

@[simp] theorem ddk_gamma_eq : gamma whithamM ddkF ddkG ddkH = 9 / 2 := by
  rw [gamma_def, ddkF, ddkG, ddkH, whithamK_zero, iteratedDeriv_two_whithamM_zero]; norm_num

/-- Verification of Assumption 1 for the DDK model (`β = 0, sₕ = 1`). -/
theorem exists_isAdmissibleSymbolQuadruple_ddk :
    ∃ ξ₁ > 0, IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ 0 1 := by
  obtain ⟨CF', hCF', hF'⟩ := exists_abs_deriv_whithamK_le
  obtain ⟨CG', hCG', hG'⟩ := exists_abs_deriv_whithamK_sq_le
  obtain ⟨CH', hCH', hH'⟩ := exists_abs_deriv_whithamK_inv_le
  obtain ⟨CG, hCG, hGbd⟩ := exists_whithamK_sq_le_rpow
  obtain ⟨CH, hCH, hHbd⟩ := exists_whithamK_inv_le_rpow
  refine isAdmissibleSymbolQuadruple_whitham zero_le_one
    (fun ξ ↦ by simp [ddkF, whithamK_even ξ])
    (fun ξ ↦ by simp [ddkG, whithamK_even ξ])
    (fun ξ ↦ by simp [ddkH, whithamK_even ξ])
    (contDiff_const.mul contDiff_whithamK) contDiff_whithamK_sq contDiff_whithamK_inv
    ⟨1 / 2, by norm_num, fun ξ ↦ by
      rw [ddkF, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos (whithamK_pos ξ)]
      linarith [whithamK_le_one ξ]⟩
    ⟨CG, hCG.le, fun ξ ↦ by
      rw [ddkG, abs_of_pos (sq_pos_of_pos (whithamK_pos ξ))]
      have h1 : (1 + ξ ^ 2) ^ (-(1 : ℝ)) ≤ (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ξ]) (by norm_num)
      exact (hGbd ξ).trans (mul_le_mul_of_nonneg_left h1 hCG.le)⟩
    ⟨CH, hCH.le, fun ξ ↦ by
      rw [ddkH, abs_of_pos (inv_pos.mpr (whithamK_pos ξ))]
      exact hHbd ξ⟩
    ⟨(1 / 2 : ℝ) * CF', by positivity, fun ξ ↦ by
      have hd : deriv ddkF ξ = (1 / 2 : ℝ) * deriv whithamK ξ :=
        ((contDiff_whithamK.differentiable (by simp) ξ).hasDerivAt.const_mul (1 / 2 : ℝ)).deriv
      rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (hF' ξ) (by norm_num)⟩
    ⟨CG', hCG'.le, hG'⟩ ⟨CH', hCH'.le, hH'⟩
    (by norm_num [ddkF, ddkG, ddkH])

/-- Source-displayed cubic operator `T(f, g, h) = (1 / 2) K²(f g h)` (`draft_03.tex:1843`) for
the DDK model on `H_e^s(ℝ)` (`s > 1 / 2`). -/
def ddkT_pos {ξ₁ β : ℝ} (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let postG : EvenRealBesselSpace s →L[ℝ] (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) :=
    (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
      (EvenRealBesselSpace s) (opG0 hA s)).comp (evenRealAlgMul hs)
  (1 / 2 : ℝ) • ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace s)
    (EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) postG).comp (evenRealAlgMul hs))

/-- Sign-corrected cubic operator `T(f, g, h) = -(1 / 2) K²(f g h)` matching Eq. (1.2) for the
DDK model. -/
def ddkT {ξ₁ β : ℝ} (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs : (1 / 2 : ℝ) < s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ]
      EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  -(ddkT_pos hA hs)

@[simp] theorem ddkT_pos_apply {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (f g h : EvenRealBesselSpace s) :
    ddkT_pos hA hs f g h =
      (1 / 2 : ℝ) • opG0 hA s (evenRealAlgMul hs (evenRealAlgMul hs f g) h) := by rfl

@[simp] theorem ddkT_apply {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (f g h : EvenRealBesselSpace s) :
    ddkT hA hs f g h =
      -(1 / 2 : ℝ) • opG0 hA s (evenRealAlgMul hs (evenRealAlgMul hs f g) h) := by
  simp only [ddkT, neg_apply, ddkT_pos_apply, neg_smul]

theorem rescaleTrilinear_ddkT_pos {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (ddkT_pos hA hs) hε f g h =
      (1 / 2 : ℝ) • opGEps0 hA s ε (evenRealAlgMul hs (evenRealAlgMul hs f g) h) := by
  rw [rescaleTrilinear_apply, ddkT_pos_apply, map_smul,
    ← evenRealAlgMul_evenRealDilation hs hε, ← evenRealAlgMul_evenRealDilation hs hε,
    evenRealDilation_inv_opG0 hA s hε]

private lemma rescaleTrilinear_ddkT_apply {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) {ε : ℝ} (hε : ε ≠ 0) (f g h : EvenRealBesselSpace s) :
    rescaleTrilinear (ddkT hA hs) hε f g h = -(rescaleTrilinear (ddkT_pos hA hs) hε f g h) := by
  simp only [ddkT, rescaleTrilinear_apply, neg_apply, map_neg]

theorem isAdmissibleTrilinearOp_ddkT_pos {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (ddkT_pos hA hs) := by
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps0_le hA s
  set K_alg := selbergTesfahunConst s s (-s)
  have hK_alg := selbergTesfahunConst_nonneg s s (-s)
  set C := (1 / 2 : ℝ) * C_G * K_alg ^ 2
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨by norm_num, ⟨C, by positivity, fun ε hε _ ↦ ?_⟩, ?_⟩
  · simp only [neg_zero, Real.rpow_zero, mul_one]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [rescaleTrilinear_ddkT_pos hA hs hε, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (opGEps0 hA s ε).le_of_opNorm_le (hG ε)
      (evenRealAlgMul hs (evenRealAlgMul hs f g) h)
    have h2 := norm_evenRealAlgMul_le hs (evenRealAlgMul hs f g) h
    have h3 := norm_evenRealAlgMul_le hs f g
    calc (1 / 2 : ℝ) * ‖opGEps0 hA s ε (evenRealAlgMul hs (evenRealAlgMul hs f g) h)‖
        ≤ (1 / 2 : ℝ) * (C_G * ‖evenRealAlgMul hs (evenRealAlgMul hs f g) h‖) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖evenRealAlgMul hs f g‖ * ‖h‖)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * (K_alg * ‖f‖ * ‖g‖) * ‖h‖)) := by gcongr
      _ = C * ‖f‖ * ‖g‖ * ‖h‖ := by dsimp [C]; ring
  · set σ := kdvSoliton γ s
    have hlim : Tendsto (fun ε : ℝ ↦ |ε| * (C * ‖σ‖ ^ 3)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul_const _
    refine squeeze_zero' (Eventually.of_forall fun ε ↦ by split_ifs <;> positivity) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [dite_eq_left hε]
    have h1 := (opGEps0 hA s ε).le_of_opNorm_le (hG ε) (evenRealAlgMul hs (evenRealAlgMul hs σ σ) σ)
    have h2 := norm_evenRealAlgMul_le hs (evenRealAlgMul hs σ σ) σ
    have h3 := norm_evenRealAlgMul_le hs σ σ
    have hT : ‖rescaleTrilinear (ddkT_pos hA hs) hε σ σ σ‖ ≤ C * ‖σ‖ ^ 3 := by
      rw [rescaleTrilinear_ddkT_pos hA hs hε, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * ‖opGEps0 hA s ε (evenRealAlgMul hs (evenRealAlgMul hs σ σ) σ)‖
          ≤ (1 / 2 : ℝ) * (C_G * ‖evenRealAlgMul hs (evenRealAlgMul hs σ σ) σ‖) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * ‖evenRealAlgMul hs σ σ‖ * ‖σ‖)) := by gcongr
        _ ≤ (1 / 2 : ℝ) * (C_G * (K_alg * (K_alg * ‖σ‖ * ‖σ‖) * ‖σ‖)) := by gcongr
        _ = C * ‖σ‖ ^ 3 := by dsimp [C]; ring
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg ε)

theorem isAdmissibleTrilinearOp_ddkT {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (γ : ℝ) :
    IsAdmissibleTrilinearOp γ 0 (ddkT hA hs) := by
  have hpos := isAdmissibleTrilinearOp_ddkT_pos hA hs γ
  rw [isAdmissibleTrilinearOp_iff]
  refine ⟨hpos.st_lt_two, ?_, ?_⟩
  · obtain ⟨C, hC, hb⟩ := hpos.exists_opNorm_bound
    refine ⟨C, hC, fun ε hε h1 ↦ ?_⟩
    have hbn := hb ε hε h1
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    rw [rescaleTrilinear_ddkT_apply hA hs hε, norm_neg]
    exact (norm_rescaleTrilinear_le (ddkT_pos hA hs) hε f g h).trans (by gcongr)
  · refine hpos.tendsto_soliton.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
    simp only [dite_eq_left hε, rescaleTrilinear_ddkT_apply hA hs hε, norm_neg]

/-- Surface elevation `η = ω K⁻¹ v - v^2 / 2 ∈ H_e^{s - 1}(ℝ)` in the DDK system. -/
def ddkEta {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    EvenRealBesselSpace (s - 1) :=
  let _ := hs1
  ω • whithamKInvOp s v -
    (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 1 ≤ s)
      (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v)

/-- The coupled DDK travelling-wave system Eq. (1.2) (`K_c = 1`,
`K_a = K_b = K_d = K⁻¹`) for `s ≥ 1`:
`-ω K⁻¹ η + K⁻¹ v + η v = 0` in `H_e^{s - 2}(ℝ)` and `-ω K⁻¹ v + η + v^2 / 2 = 0` in
`H_e^{s - 1}(ℝ)`. -/
def SolvesDdkTravellingSys {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ)
    (η : EvenRealBesselSpace (s - 1)) (v : EvenRealBesselSpace s) : Prop :=
  (-(ω) • evenRealCopy (by ring : (s - 1) - 1 = s - 2) (whithamKInvOp (s - 1) η) +
      evenRealInclusion (by linarith : s - 2 ≤ s - 1) (whithamKInvOp s v) +
      evenRealInclusion (by linarith : s - 2 ≤ s - 1)
        (evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
          (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1))
          η v) = 0) ∧
    (-(ω) • whithamKInvOp s v + η +
      (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 1 ≤ s)
        (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) = 0)

private lemma ddk_sq_inc_eq_opG {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    (s : ℝ) (hs1 : 1 ≤ s) (z : EvenRealBesselSpace (s - 1)) :
    whithamKSqSmoothOp s (evenRealInclusion (by linarith : s - 2 ≤ s - 1) z) = opG hA s z := by
  let _ := hs1
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_whithamKSqSmoothOp s
      (evenRealInclusion (by linarith : s - 2 ≤ s - 1) z),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s - 1) z,
    weightedFourierEquiv_opG hA s z] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; rw [Complex.ofReal_inj]
  have hpow : (1 + ξ ^ 2) ^ (1 : ℝ) * (1 + ξ ^ 2) ^ ((s - 2 - (s - 1)) / 2) =
      (1 + ξ ^ 2) ^ (-(-(1 : ℝ)) / 2) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [mul_right_comm, hpow, ddkG]

private lemma ddk_opF_eq {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs12 : (1 / 2 : ℝ) < s) (v : EvenRealBesselSpace s) :
    opF hA s (evenRealAlgMul hs12 v v) =
      (1 / 2 : ℝ) • whithamKOp s (evenRealAlgMul hs12 v v) := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_opF hA s (evenRealAlgMul hs12 v v),
    coe_wf_smul s (1 / 2 : ℝ) (whithamKOp s (evenRealAlgMul hs12 v v)),
    weightedFourierEquiv_whithamKOp s (evenRealAlgMul hs12 v v)] with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3]; norm_num [ddkF]; ring

private lemma ddk_whithamKInvOp_eq_opH {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    (s : ℝ) (v : EvenRealBesselSpace s) :
    whithamKInvOp s v = opH hA s v := by
  apply Subtype.ext; apply (weightedFourierEquiv (s - 1)).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_whithamKInvOp s v,
    weightedFourierEquiv_opH hA s v] with ξ h1 h2
  simp only [weightedFourierEquiv_apply] at h1 h2 ⊢
  rw [h1, h2]; rfl

private lemma ddk_opG_inc_eq_opG0 {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    (s : ℝ) (z : EvenRealBesselSpace s) :
    opG hA s (evenRealInclusion (by linarith : s - 1 ≤ s) z) = opG0 hA s z := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_opG hA s (evenRealInclusion (by linarith : s - 1 ≤ s) z),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 1 ≤ s) z,
    weightedFourierEquiv_opG0 hA s z] with ξ a1 a2 a3
  simp only [weightedFourierEquiv_apply] at a1 a2 a3 ⊢
  rw [a1, a2, a3, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; rw [Complex.ofReal_inj]
  have hpow : (1 + ξ ^ 2) ^ (-(-(1 : ℝ)) / 2) * (1 + ξ ^ 2) ^ ((s - 1 - s) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show -(-(1 : ℝ)) / 2 + (s - 1 - s) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [mul_right_comm, hpow, one_mul]

private lemma ddk_opG_whithamKInvOp_eq {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    (s : ℝ) (v : EvenRealBesselSpace s) :
    opG hA s (whithamKInvOp s v) = whithamKOp s v := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [weightedFourierEquiv_opG hA s (whithamKInvOp s v),
    weightedFourierEquiv_whithamKInvOp s v, weightedFourierEquiv_whithamKOp s v]
    with ξ h1 h2 h3
  simp only [weightedFourierEquiv_apply] at h1 h2 h3 ⊢
  rw [h1, h2, h3, ← mul_assoc, ← Complex.ofReal_mul]
  congr 1; rw [Complex.ofReal_inj]
  have h12 : (1 + ξ ^ 2) ^ (-(-(1 : ℝ)) / 2) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show -(-(1 : ℝ)) / 2 + -(1 : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hK_ne : whithamK (2 * Real.pi * ξ) ≠ 0 := (whithamK_pos _).ne'
  calc (1 + ξ ^ 2) ^ (-(-(1 : ℝ)) / 2) * ddkG (2 * Real.pi * ξ) *
        ((1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) * (whithamK (2 * Real.pi * ξ))⁻¹)
      = ((1 + ξ ^ 2) ^ (-(-(1 : ℝ)) / 2) * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2)) *
          ((whithamK (2 * Real.pi * ξ) * (whithamK (2 * Real.pi * ξ))⁻¹) *
            whithamK (2 * Real.pi * ξ)) := by dsimp [ddkG]; ring
    _ = whithamK (2 * Real.pi * ξ) := by rw [h12, mul_inv_cancel₀ hK_ne, one_mul, one_mul]

private lemma ddk_mul_eta_split {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ) (v : EvenRealBesselSpace s) :
    evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
        (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) v (ddkEta hs1 ω v) =
      ω • evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
          (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) v (opH hA s v) -
        (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 1 ≤ s)
          (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s)
            (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v v) v) := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have h2 : evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
      (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) v
      (evenRealInclusion (by linarith : s - 1 ≤ s) (evenRealAlgMul hs12 v v)) =
    evenRealInclusion (by linarith : s - 1 ≤ s)
      (evenRealAlgMul hs12 (evenRealAlgMul hs12 v v) v) := by
    rw [evenRealMul_evenRealInclusion_right,
      evenRealAlgMul_comm hs12 (evenRealAlgMul hs12 v v) v]
    have h_alg : evenRealAlgMul hs12 v (evenRealAlgMul hs12 v v) =
        evenRealMul le_rfl le_rfl (by linarith : 0 ≤ s + s)
          (by linarith : (1 / 2 : ℝ) < s + s - s) v (evenRealAlgMul hs12 v v) :=
      DFunLike.congr_fun (DFunLike.congr_fun (evenRealAlgMul_def hs12) v)
        (evenRealAlgMul hs12 v v)
    rw [h_alg]
    exact (evenRealInclusion_evenRealMul (by linarith : s - 1 ≤ s) le_rfl le_rfl
      (by linarith : 0 ≤ s + s) (by linarith : (1 / 2 : ℝ) < s + s - s) v
      (evenRealAlgMul hs12 v v)).symm
  dsimp only [ddkEta]
  rw [map_sub, map_smul, map_smul, ddk_whithamKInvOp_eq_opH hA s v, h2]

private lemma ddk_evenRealMul_eta_comm {s : ℝ} (hs1 : 1 ≤ s)
    (η : EvenRealBesselSpace (s - 1)) (v : EvenRealBesselSpace s) :
    evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
        (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1)) η v =
      evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
        (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) v η :=
  evenRealMul_comm _ _ _ _ η v

private lemma ddk_module_helper {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ω : ℝ) (a b c d e : E) :
    -(ω) • (ω • a - (1 / 2 : ℝ) • c) + b + (ω • d - e) =
      -(((ω ^ 2) • a - b) - (ω • ((1 / 2 : ℝ) • c) + ω • d + -e)) := by
  have h1 : ω • ((1 / 2 : ℝ) • c) = ((1 / 2 : ℝ) * ω) • c := by
    rw [smul_smul]; ring_nf
  have h2 : -(ω) • (ω • a - (1 / 2 : ℝ) • c) =
      -((ω ^ 2) • a) + ((1 / 2 : ℝ) * ω) • c := by
    rw [neg_smul, smul_sub, smul_smul, smul_smul, ← pow_two]
    have hcomm : ω * (1 / 2 : ℝ) = (1 / 2 : ℝ) * ω := mul_comm _ _
    rw [hcomm]; abel
  rw [h1, h2]
  abel

private lemma ddkT_eq_neg_smul {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs12 : (1 / 2 : ℝ) < s) (v : EvenRealBesselSpace s) :
    -((1 / 2 : ℝ) • opG0 hA s (evenRealAlgMul hs12 (evenRealAlgMul hs12 v v) v)) =
      ddkT hA hs12 v v v := by
  simp only [ddkT, neg_apply, ddkT_pos_apply]

private lemma ddk_travelling_eq1_id {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) (hs12 : (1 / 2 : ℝ) < s) (hs_sh : (1 : ℝ) / 2 ≤ s)
    (ω : ℝ) (v : EvenRealBesselSpace s) :
    whithamKSqSmoothOp s
        (-(ω) • evenRealCopy (by ring : (s - 1) - 1 = s - 2)
            (whithamKInvOp (s - 1) (ddkEta hs1 ω v)) +
          evenRealInclusion (by linarith : s - 2 ≤ s - 1) (whithamKInvOp s v) +
          evenRealInclusion (by linarith : s - 2 ≤ s - 1)
            (evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
              (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1))
              (ddkEta hs1 ω v) v)) =
      -(((ω ^ 2) • v - opM hA s (opM hA s v)) -
        (ω • opF hA s (evenRealAlgMul hs12 v v) + ω • bilinearGH hA hs12 hs_sh v v +
          ddkT hA hs12 v v v)) := by
  have h_lin :
      whithamKSqSmoothOp s (-(ω) • evenRealCopy (by ring : (s - 1) - 1 = s - 2)
        (whithamKInvOp (s - 1) (ddkEta hs1 ω v))) =
      -(ω) • (ω • v - (1 / 2 : ℝ) • whithamKOp s (evenRealAlgMul hs12 v v)) := by
    rw [map_smul, whithamKSqSmoothOp_whithamKInvOp s, ddkEta, map_sub, map_smul, map_smul,
      whithamKSmoothOp_whithamKInvOp, whithamKSmoothOp_evenRealInclusion]
  have h_v :
      whithamKSqSmoothOp s
        (evenRealInclusion (by linarith : s - 2 ≤ s - 1) (whithamKInvOp s v)) =
      whithamKOp s v := by
    rw [ddk_sq_inc_eq_opG hA s hs1, ddk_opG_whithamKInvOp_eq hA s v]
  have h_nl :
      whithamKSqSmoothOp s (evenRealInclusion (by linarith : s - 2 ≤ s - 1)
        (evenRealMul (by linarith : s - 1 ≤ s - 1) (by linarith : s - 1 ≤ s)
          (by linarith : 0 ≤ (s - 1) + s) (by linarith : (1 / 2 : ℝ) < (s - 1) + s - (s - 1))
          (ddkEta hs1 ω v) v)) =
      ω • bilinearGH hA hs12 hs_sh v v -
        (1 / 2 : ℝ) • opG0 hA s (evenRealAlgMul hs12 (evenRealAlgMul hs12 v v) v) := by
    rw [ddk_sq_inc_eq_opG hA s hs1, ddk_evenRealMul_eta_comm hs1, ddk_mul_eta_split hA hs1 ω v,
      map_sub, map_smul, map_smul, ddk_opG_inc_eq_opG0 hA s]
    have hB : opG hA s (evenRealMul (by linarith : s - 1 ≤ s) le_rfl (by linarith : 0 ≤ s + (s - 1))
        (by linarith : (1 / 2 : ℝ) < s + (s - 1) - (s - 1)) v (opH hA s v)) =
        bilinearGH hA hs12 hs_sh v v := (bilinearGH_apply hA hs12 hs_sh v v).symm
    rw [hB]
  rw [map_add, map_add, h_lin, h_v, h_nl, opM_opM_eq_whithamKOp hA s v, ddk_opF_eq hA hs12 v,
    ← ddkT_eq_neg_smul hA hs12 v]
  exact ddk_module_helper ω v (whithamKOp s v) (whithamKOp s (evenRealAlgMul hs12 v v))
    (bilinearGH hA hs12 hs_sh v v)
    ((1 / 2 : ℝ) • opG0 hA s (evenRealAlgMul hs12 (evenRealAlgMul hs12 v v) v))

/-- Exact equivalence between the coupled DDK system Eq. (1.2) and Eq. (1.3) with sign-corrected
`ddkT`. -/
theorem solvesDdkTravellingSys_iff_solvesSolitaryEq {ξ₁ β : ℝ}
    (hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ β 1)
    {s : ℝ} (hs1 : 1 ≤ s) (ω : ℝ)
    (η : EvenRealBesselSpace (s - 1)) (v : EvenRealBesselSpace s) :
    SolvesDdkTravellingSys hs1 ω η v ↔
      η = ddkEta hs1 ω v ∧
        SolvesSolitaryEq hA (by linarith : (1 / 2 : ℝ) < s) (by linarith : (1 : ℝ) / 2 ≤ s)
          (ddkT hA (by linarith : (1 / 2 : ℝ) < s)) ω v := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs_sh : (1 : ℝ) / 2 ≤ s := by linarith
  have heq2 : (-(ω) • whithamKInvOp s v + η +
        (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 1 ≤ s)
          (evenRealAlgMul hs12 v v) = 0) ↔ η = ddkEta hs1 ω v := by
    constructor
    · intro h2
      rw [neg_smul] at h2
      dsimp only [ddkEta]
      apply eq_of_sub_eq_zero
      exact (by abel :
        η - (ω • whithamKInvOp s v -
          (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 1 ≤ s)
            (evenRealAlgMul hs12 v v)) =
        -(ω • whithamKInvOp s v) + η +
          (1 / 2 : ℝ) • evenRealInclusion (by linarith : s - 1 ≤ s)
            (evenRealAlgMul hs12 v v)).trans h2
    · rintro rfl; rw [neg_smul]; dsimp only [ddkEta]; abel
  rw [SolvesDdkTravellingSys, heq2]
  refine ⟨fun ⟨h1, hη⟩ ↦ ⟨hη, ?_⟩, fun ⟨hη, hsol⟩ ↦ ⟨?_, hη⟩⟩
  · subst hη
    have h1' := congrArg (whithamKSqSmoothOp s) h1
    rw [map_zero, ddk_travelling_eq1_id hA hs1 hs12 hs_sh ω v, neg_eq_zero, sub_eq_zero] at h1'
    exact (solvesSolitaryEq_iff ..).mpr h1'
  · subst hη
    apply whithamKSqSmoothOp_injective s
    rw [map_zero, ddk_travelling_eq1_id hA hs1 hs12 hs_sh ω v, neg_eq_zero, sub_eq_zero]
    exact (solvesSolitaryEq_iff ..).mp hsol

/-- Existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation of solitary and
coupled travelling waves for the DDK system Eq. (1.2) for `s ≥ 1`. -/
theorem ddk_travelling_wave_existence {s : ℝ} (hs1 : 1 ≤ s) :
    let γ : ℝ := 9 / 2
    ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
      V 0 = kdvSoliton γ s ∧
      ContinuousAt V 0 ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
        let v := (ε ^ 2) • evenRealDilation s hε (V ε)
        let η := ddkEta hs1 (waveSpeed whithamM ε) v
        SolvesDdkTravellingSys hs1 (waveSpeed whithamM ε) η v ∧
        (∀ V' ∈ Metric.closedBall (kdvSoliton γ s) r, ∀ η' : EvenRealBesselSpace (s - 1),
          SolvesDdkTravellingSys hs1 (waveSpeed whithamM ε) η'
            ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε ∧ η' = η) ∧
        ‖V ε - kdvSoliton γ s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, _hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_ddk
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hT := isAdmissibleTrilinearOp_ddkT hA hs12 (gamma whithamM ddkF ddkG ddkH)
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps0_le hA s
  set σ := kdvSoliton (gamma whithamM ddkF ddkG ddkH) s
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (ddkT hA hs12) hε σ σ σ‖ ≤ C := by
    refine ⟨(1 / 2 : ℝ) * C_G * ‖evenRealAlgMul hs12 (evenRealAlgMul hs12 σ σ) σ‖,
      by positivity, fun ε hε _ ↦ ?_⟩
    rw [rescaleTrilinear_ddkT_apply hA hs12 hε, norm_neg, rescaleTrilinear_ddkT_pos hA hs12 hε,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (opGEps0 hA s ε).le_of_opNorm_le (hG ε)
      (evenRealAlgMul hs12 (evenRealAlgMul hs12 σ σ) σ)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [ddk_gamma_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    have hsol' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
      (ddkT hA hs12) (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε (V ε))).mp hsol
    refine ⟨?_, ?_, ?_⟩
    · exact (solvesDdkTravellingSys_iff_solvesSolitaryEq hA hs1
        (waveSpeed whithamM ε) _ _).mpr ⟨rfl, hsol'⟩
    · intro V' hV' η' hsys'
      rw [ddk_gamma_eq] at huniq
      have ⟨hη', hsol''⟩ := (solvesDdkTravellingSys_iff_solvesSolitaryEq hA hs1
        (waveSpeed whithamM ε) η' ((ε ^ 2) • evenRealDilation s hε V')).mp hsys'
      have hsolG'' := (solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith)
        (ddkT hA hs12) (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε V')).mpr hsol''
      have hVeq : V' = V ε := huniq V' hV' hsolG''
      exact ⟨hVeq, hη'.trans (congrArg (fun u ↦ ddkEta hs1 (waveSpeed whithamM ε)
        ((ε ^ 2) • evenRealDilation s hε u)) hVeq)⟩
    · simpa only [ddk_gamma_eq, show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using
        hrate

/-- Solitary-wave existence, local uniqueness, and `O_{H^s}(|ε|^{3/2})` KdV approximation for
Eq. (1.3) with the literal DDK cubic term `ddkT_pos` (`draft_03.tex:1843`). -/
theorem ddk_solitary_existence_pos {s : ℝ} (hs1 : 1 ≤ s) :
    ∃ ξ₁ > 0, ∃ hA : IsAdmissibleSymbolQuadruple whithamM ddkF ddkG ddkH ξ₁ 0 1,
      ∃ (ε₀ r : ℝ) (V : ℝ → EvenRealBesselSpace s) (C : ℝ),
        0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < r ∧ 0 ≤ C ∧
        V 0 = kdvSoliton (9 / 2) s ∧ ContinuousAt V 0 ∧
        (∀ ε ∈ Set.Ioo (-ε₀) ε₀, (hε : ε ≠ 0) →
          SolvesSolitaryEq hA (by linarith) (by linarith) (ddkT_pos hA (by linarith))
            (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε (V ε)) ∧
          (∀ V' ∈ Metric.closedBall (kdvSoliton (9 / 2) s) r,
            SolvesSolitaryEq hA (by linarith) (by linarith) (ddkT_pos hA (by linarith))
              (waveSpeed whithamM ε) ((ε ^ 2) • evenRealDilation s hε V') → V' = V ε) ∧
          ‖V ε - kdvSoliton (9 / 2) s‖ ≤ C * |ε| ^ (3 / 2 : ℝ)) := by
  obtain ⟨ξ₁, hξ₁, hA⟩ := exists_isAdmissibleSymbolQuadruple_ddk
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hT := isAdmissibleTrilinearOp_ddkT_pos hA hs12 (gamma whithamM ddkF ddkG ddkH)
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps0_le hA s
  set σ := kdvSoliton (gamma whithamM ddkF ddkG ddkH) s
  have hT_sol : ∃ C ≥ 0, ∀ ε : ℝ, (hε : ε ≠ 0) → |ε| ≤ 1 →
      ‖rescaleTrilinear (ddkT_pos hA hs12) hε σ σ σ‖ ≤ C := by
    refine ⟨(1 / 2 : ℝ) * C_G * ‖evenRealAlgMul hs12 (evenRealAlgMul hs12 σ σ) σ‖,
      by positivity, fun ε hε _ ↦ ?_⟩
    rw [rescaleTrilinear_ddkT_pos hA hs12 hε, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (opGEps0 hA s ε).le_of_opNorm_le (hG ε)
      (evenRealAlgMul hs12 (evenRealAlgMul hs12 σ σ) σ)
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
  obtain ⟨ε₀, r, V, C, hε₀, hε₁, hr, hC, hV0, hVcont, hprop⟩ :=
    main_theorem_of_soliton_bound hA hs1 hT hT_sol
  refine ⟨ξ₁, hξ₁, hA, ε₀, r, V, C, hε₀, hε₁, hr, hC, ?_, hVcont, fun ε hε_mem hε ↦ ?_⟩
  · simpa only [ddk_gamma_eq] using hV0
  · obtain ⟨hsol, huniq, hrate⟩ := hprop ε hε_mem hε
    rw [ddk_gamma_eq] at huniq hrate
    exact ⟨(solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mp hsol,
      fun V' hV' hsol' ↦ huniq V' hV'
        ((solvesSolitaryEqGeneral_iff_solvesSolitaryEq hA hs1 (by linarith) _ _ _).mpr hsol'),
      by simpa only [show (3 - 2 * (0 : ℝ)) / (2 - (0 : ℝ)) = 3 / 2 by norm_num] using hrate⟩

end DdkModel

end Papers.arxiv_2011_09543

end
