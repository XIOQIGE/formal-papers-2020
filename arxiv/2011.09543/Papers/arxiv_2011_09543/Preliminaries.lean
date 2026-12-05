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

public import Papers.arxiv_2011_09543.Section3FullSpace

/-!
# Bilinear Estimates, Approximation Lemmas, and KdV Invertibility

This module develops the bilinear `G_ε(v · H_ε w)` estimates, `J_{\mathrm{phys}}^{-2}` operator
approximation bounds, Stefanov–Wright resolvent expansion, and invertibility of the linearized KdV
operator `1 - 2 γ J_{\mathrm{phys}}^{-2}(σ ·)` on `EvenRealBesselSpace s` (`H_e^s(ℝ)`),
formalizing Section 3 of Evgueni Dinvay, *Travelling waves in the Boussinesq type systems*
(`arXiv:2011.09543`, `draft_01.tex`).

## Main declarations

- `Papers.«arxiv-2011.09543».bilinearGH`, `bilinearGHEps`, `exists_norm_bilinearGHEps_le`,
  `exists_norm_bilinearGHEps_soliton_le`, `exists_norm_physBessel_inv_two_bilinearGHEps_sub_le`:
  the bilinear operator `G_ε(v · H_ε w)` and its `J_{\mathrm{phys}}^{-2}` approximation.
- `Papers.«arxiv-2011.09543».exists_norm_physBessel_inv_two_sub_const_sq_le`,
  `exists_norm_physBessel_inv_two_sub_const_le`, `exists_norm_physBessel_inv_two_opFEps_sub_le`,
  `exists_norm_physBessel_inv_two_H_eps_sub_le`: operator forms of `\label{main_lemma}`.
- `Papers.«arxiv-2011.09543».exists_norm_physBessel_inv_two_invSumOp_sub_sq_le`,
  `exists_norm_physBessel_inv_two_invSumOp_sub_le`:
  operator forms of `\label{main_corollary}`.
- `Papers.«arxiv-2011.09543».exists_norm_invDiffScaledOp_sub_le`,
  `exists_norm_invSqDiffScaledOp_le`:
  operator forms of `\label{Stefanov_Wright_lemma_1}` / `\label{Stefanov_Wright_inverse}`.
- `Papers.«arxiv-2011.09543».kdvLinearizedEquiv_isInvertible`:
  invertibility of `1 - 2 γ J_{\mathrm{phys}}^{-2}(σ ·)` on `H_e^s(ℝ)`
  (`\label{Stefanov_Wright_lemma_2}`).

## Source correspondence

- `\label{Selberg_Tesfahun_corollary_1}`: `BesselPotentialSpace.physBesselConjMul`,
  `BesselPotentialSpace.norm_physBesselConjMul_le`
- `\label{Selberg_Tesfahun_corollary_2}`:
  `Papers.«arxiv-2011.09543».exists_norm_bilinearGHEps_le`
- `\label{main_lemma}`: `Papers.«arxiv-2011.09543».exists_norm_physBessel_inv_two_sub_const_le`
- `\label{main_corollary}`:
  `Papers.«arxiv-2011.09543».exists_norm_physBessel_inv_two_invSumOp_sub_le`
- `\label{Stefanov_Wright_lemma_1}`, `\label{Stefanov_Wright_inverse}`:
  `Papers.«arxiv-2011.09543».exists_norm_invDiffScaledOp_sub_le`,
  `Papers.«arxiv-2011.09543».exists_norm_invSqDiffScaledOp_le`
- `\label{Stefanov_Wright_lemma_2}`, `\label{K_definition}`:
  `Papers.«arxiv-2011.09543».kdvLinearizedEquiv_isInvertible`

## Formalization notes

None.
-/

public section

noncomputable section

open BesselPotentialSpace MeasureTheory Filter Set Topology
open scoped ENNReal BesselPotentialSpace FourierTransform Real

namespace Papers.arxiv_2011_09543

/-! ### Bilinear operator `G_ε(v · H_ε w)` and Corollary 2 -/

section BilinearGH

variable {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}

/-- Unscaled bilinear operator `(v, w) ↦ G(v · H w)` on `H_e^s(ℝ)` for `s > 1 / 2`, `s ≥ sₕ / 2`.
-/
def bilinearGH (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let Mmul := evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
  let post := (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
      (EvenRealBesselSpace (s - sₕ)) (EvenRealBesselSpace s) (opG hA s)).comp
      ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace (s - sₕ))
        (EvenRealBesselSpace (s - sₕ))).flip (opH hA s))
  post.comp Mmul

@[simp] theorem bilinearGH_apply (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) (v w : EvenRealBesselSpace s) :
    bilinearGH hA hs hs_sh v w = opG hA s (evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s)
      le_rfl (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
      v (opH hA s w)) := by rfl

/-- Rescaled bilinear operator `(v, w) ↦ G_ε(v · H_ε w)` on `H_e^s(ℝ)` for `0 < |ε| ≤ 1`. -/
def bilinearGHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) :
    EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s :=
  let Mmul := evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
  let post := (ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s)
      (EvenRealBesselSpace (s - sₕ)) (EvenRealBesselSpace s) (opGEps hA s hε0 hε1)).comp
      ((ContinuousLinearMap.compL ℝ (EvenRealBesselSpace s) (EvenRealBesselSpace (s - sₕ))
        (EvenRealBesselSpace (s - sₕ))).flip (opHEps hA s hε1))
  post.comp Mmul

@[simp] theorem bilinearGHEps_apply (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v w : EvenRealBesselSpace s) :
    bilinearGHEps hA hs hs_sh hε0 hε1 v w =
      opGEps hA s hε0 hε1 (evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
        v (opHEps hA s hε1 w)) := by rfl

/-- Spatial-dilation equivariance of `bilinearGHEps`. -/
theorem evenRealDilation_bilinearGHEps (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (v w : EvenRealBesselSpace s) :
    evenRealDilation s hε0 (bilinearGHEps hA hs hs_sh hε0 hε1 v w) =
      bilinearGH hA hs hs_sh (evenRealDilation s hε0 v) (evenRealDilation s hε0 w) := by
  rw [bilinearGHEps_apply, bilinearGH_apply, evenRealDilation_opGEps,
    evenRealMul_evenRealDilation, evenRealDilation_opHEps]

/-- **Corollary 2 (`\label{Selberg_Tesfahun_corollary_2}`)**: for `s > 1 / 2`, `s ≥ sₕ / 2`, and
`0 < |ε| ≤ 1`, `‖G_ε(v · H_ε w)‖_{H^s} ≤ C |ε|^{-sₕ} ‖v‖_{H^s} ‖w‖_{H^s}`. -/
theorem exists_norm_bilinearGHEps_le (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) → ∀ v w : EvenRealBesselSpace s,
      ‖bilinearGHEps hA hs hs_sh hε0 hε1 v w‖ ≤ C * |ε| ^ (-sₕ) * ‖v‖ * ‖w‖ := by
  obtain ⟨C_G, hC_G, hG⟩ := exists_norm_opGEps_le hA s
  obtain ⟨C_H, hC_H, hH⟩ := exists_norm_opHEps_le hA s
  set K : ℝ := selbergTesfahunConst s (s - sₕ) (-(s - sₕ))
  have hK : 0 ≤ K := selbergTesfahunConst_nonneg _ _ _
  refine ⟨C_G * K * C_H, by positivity, fun ε hε0 hε1 v w ↦ ?_⟩
  rw [bilinearGHEps_apply]
  have h1 := (opGEps hA s hε0 hε1).le_of_opNorm_le (hG ε hε0 hε1)
    (evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
      (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
      v (opHEps hA s hε1 w))
  have h2 := norm_evenRealMul_le (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
    (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
    v (opHEps hA s hε1 w)
  have h3 := (opHEps hA s hε1).le_of_opNorm_le (hH ε hε1) w
  calc ‖opGEps hA s hε0 hε1 (evenRealMul _ _ _ _ v (opHEps hA s hε1 w))‖
      ≤ (C_G * |ε| ^ (-sₕ)) * ‖evenRealMul _ _ _ _ v (opHEps hA s hε1 w)‖ := h1
    _ ≤ (C_G * |ε| ^ (-sₕ)) * (K * ‖v‖ * ‖opHEps hA s hε1 w‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hC_G (Real.rpow_nonneg (abs_nonneg ε) _))
    _ ≤ (C_G * |ε| ^ (-sₕ)) * (K * ‖v‖ * (C_H * ‖w‖)) := by gcongr
    _ = (C_G * K * C_H) * |ε| ^ (-sₕ) * ‖v‖ * ‖w‖ := by ring

private theorem opHEps_kdvSoliton_eq_inclusion
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s γ : ℝ) {ε : ℝ} (hε1 : |ε| ≤ 1) :
    opHEps hA s hε1 (kdvSoliton γ s) =
      evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s)
        (evenRealCopy (by ring : (s + sₕ) - sₕ = s)
          (opHEps hA (s + sₕ) hε1 (kdvSoliton γ (s + sₕ)))) := by
  have hinc_sol : evenRealInclusion (by linarith [hA.sh_nonneg] : s ≤ s + sₕ)
      (kdvSoliton γ (s + sₕ)) = kdvSoliton γ s := by
    rw [kdvSoliton_def, kdvSoliton_def, map_smul, evenRealInclusion_kdvSechSqEvenReal]
  rw [← hinc_sol]; apply Subtype.ext; apply (weightedFourierEquiv (s - sₕ)).injective
  refine Lp.ext ?_
  have h3 := weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s)
    (evenRealCopy (by ring : (s + sₕ) - sₕ = s)
      (opHEps hA (s + sₕ) hε1 (kdvSoliton γ (s + sₕ))))
  rw [wf_copy] at h3
  filter_upwards [weightedFourierEquiv_opHEps hA s hε1
      (evenRealInclusion (by linarith [hA.sh_nonneg] : s ≤ s + sₕ) (kdvSoliton γ (s + sₕ))),
    weightedFourierEquiv_evenRealInclusion (by linarith [hA.sh_nonneg] : s ≤ s + sₕ)
      (kdvSoliton γ (s + sₕ)),
    h3, weightedFourierEquiv_opHEps hA (s + sₕ) hε1 (kdvSoliton γ (s + sₕ))]
    with ξ a1 a2 a3 a4
  simp only [weightedFourierEquiv_apply] at a1 a2 a3 a4 ⊢
  rw [a1, a2, a3, a4, show (s - (s + sₕ)) / 2 = (s - sₕ - s) / 2 by ring]; ring

/-- Smooth-input uniform bound at the KdV soliton `σ`: for `s > 1 / 2`, `s ≥ sₕ / 2`, and
`0 < |ε| ≤ 1`, `‖G_ε(v · H_ε σ)‖_{H^s} ≤ C ‖v‖_{H^s}` with `C` independent of `ε`. -/
theorem exists_norm_bilinearGHEps_soliton_le
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ}
    (hs : (1 / 2 : ℝ) < s) (hs_sh : sₕ / 2 ≤ s) (γ : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) → ∀ v : EvenRealBesselSpace s,
      ‖bilinearGHEps hA hs hs_sh hε0 hε1 v (kdvSoliton γ s)‖ ≤ C * ‖v‖ := by
  obtain ⟨C_G, hC_G, hG0⟩ := exists_norm_opGEps0_le hA s
  obtain ⟨C_H, hC_H, hH⟩ := exists_norm_opHEps_le hA (s + sₕ)
  set K : ℝ := selbergTesfahunConst s s (-s)
  have hK : 0 ≤ K := selbergTesfahunConst_nonneg _ _ _
  refine ⟨C_G * K * C_H * ‖kdvSoliton γ (s + sₕ)‖, by positivity, fun ε hε0 hε1 v ↦ ?_⟩
  set w : EvenRealBesselSpace s :=
    evenRealCopy (by ring : (s + sₕ) - sₕ = s) (opHEps hA (s + sₕ) hε1 (kdvSoliton γ (s + sₕ)))
  have hEq : bilinearGHEps hA hs hs_sh hε0 hε1 v (kdvSoliton γ s) =
      opGEps0 hA s ε (evenRealAlgMul hs v w) := by
    rw [bilinearGHEps_apply, opHEps_kdvSoliton_eq_inclusion hA s γ hε1]
    have hmul :
        evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
            (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
            v (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) w) =
          evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) (evenRealAlgMul hs v w) := by
      rw [evenRealMul_evenRealInclusion_right, evenRealAlgMul_def, evenRealInclusion_evenRealMul]
    rw [hmul, opGEps_comp_evenRealInclusion]
  rw [hEq]
  have hw_norm : ‖w‖ ≤ C_H * ‖kdvSoliton γ (s + sₕ)‖ := by
    dsimp only [w]; rw [LinearIsometryEquiv.norm_map]
    exact (opHEps hA (s + sₕ) hε1).le_of_opNorm_le (hH ε hε1) _
  calc ‖opGEps0 hA s ε (evenRealAlgMul hs v w)‖
      ≤ C_G * ‖evenRealAlgMul hs v w‖ := (opGEps0 hA s ε).le_of_opNorm_le (hG0 ε) _
    _ ≤ C_G * (K * ‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left (norm_evenRealAlgMul_le hs v w) hC_G
    _ ≤ C_G * (K * ‖v‖ * (C_H * ‖kdvSoliton γ (s + sₕ)‖)) := by gcongr
    _ = (C_G * K * C_H * ‖kdvSoliton γ (s + sₕ)‖) * ‖v‖ := by ring

end BilinearGH

/-! ### Operator forms of Lemma 2, Corollary 3, and Lemma 3 -/

section ApproximationLemmas

private theorem continuous_inv_one_add_sq : Continuous (fun k : ℝ ↦ (1 + k ^ 2)⁻¹) :=
  (continuous_const.add (continuous_id.pow 2)).inv₀
    (fun k ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg k)).ne')

private theorem norm_physBessel_inv_two_op_sub_const_le (s : ℝ)
    (T : EvenRealBesselSpace s →L[ℝ] EvenRealBesselSpace s) {φ : ℝ → ℝ}
    (hc : Continuous φ) (heven : Function.Even φ) (c : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hsym : ∀ k : ℝ, (1 + k ^ 2) ^ (-1 : ℝ) * |φ k - c| ≤ B)
    (hT : ∀ u : EvenRealBesselSpace s, 𝓕 ((T u : H^{s}(ℝ)).toLp) =ᵐ[volume]
      fun ξ : ℝ ↦ ((φ (2 * Real.pi * ξ) : ℝ) : ℂ) * 𝓕 (u : H^{s}(ℝ)).toLp ξ) :
    ‖((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
        (evenRealInclusion (by linarith : s - 2 ≤ s))).comp
      (T - c • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s))‖ ≤ B := by
  set ψ : ℝ → ℝ := fun k ↦ (1 + k ^ 2)⁻¹ * (φ k - c)
  have hψ_cont : Continuous ψ := continuous_inv_one_add_sq.mul (hc.sub continuous_const)
  have hψ_even : Function.Even ψ := fun k ↦ by simp [ψ, heven k]
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ B := fun k ↦ by
    dsimp [ψ]; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + k ^ 2)),
      ← Real.rpow_neg_one]; exact hsym k
  refine opNorm_le_of_weightedFourier_mul s _ hψ_cont.aestronglyMeasurable hψ_even hB hψ_bound
    fun u ↦ ?_
  set z : EvenRealBesselSpace s := T u - c • u
  have hz_eq : 𝓕 (z : H^{s}(ℝ)).toLp =
      𝓕 ((T u : H^{s}(ℝ)).toLp) - (c : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp := by rw [wf_sub, wf_smul]
  filter_upwards [weightedFourierEquiv_physBessel_inv_two s z,
    Lp.coeFn_sub (𝓕 ((T u : H^{s}(ℝ)).toLp)) ((c : ℂ) • 𝓕 (u : H^{s}(ℝ)).toLp),
    Lp.coeFn_smul (c : ℂ) (𝓕 (u : H^{s}(ℝ)).toLp), hT u] with ξ h1 h2 h3 h4
  change 𝓕 (((physBesselEquiv s 2).symm
    (evenRealInclusion (by linarith : s - 2 ≤ s) z) : H^{s}(ℝ)).toLp) ξ = _
  rw [h1, hz_eq, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4]; dsimp [ψ]; push_cast; ring

/-- **Sharp quadratic operator form of Lemma 2 (`\label{main_lemma}`)**:
for an even differentiable `φ : ℝ → ℝ` (not assumed globally bounded) with
`|φ'(ξ)| ≤ C₁ (1 + ξ^2)^{β/2}` (`β < 1`) and `|φ''(ξ)| ≤ C₂` on `(-ξ₁, ξ₁)` (`ξ₁ > 0`),
`‖J_{\mathrm{phys}}^{-2} (φ(ε D) - φ(0))‖_{H_e^s → H_e^s} ≤ C * ε^2` for all `ε : ℝ`. -/
theorem exists_norm_physBessel_inv_two_sub_const_sq_le
    (s : ℝ) {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ) (hξ₁ : 0 < ξ₁) (hβ : β < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε : ℝ,
      ‖(physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          ((evenRealInclusion (by linarith : s - 2 ≤ s - 2)).comp
              (physMultiplierOfBound s 2
                (continuous_rescaleSymbol hdiff.continuous ε).aestronglyMeasurable
                (rescaleSymbol_even hEven ε)
                (add_nonneg (abs_nonneg _)
                  (mul_nonneg (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                    hderiv2).choose_spec.1 (sq_nonneg ε)))
                (rescaleSymbol_quad_growth
                  (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                    hderiv2).choose_spec.2 ε)) -
            (φ 0) • evenRealInclusion (by linarith : s - 2 ≤ s))‖ ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, hsym⟩ :=
    symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2 hderiv2
  refine ⟨C, hC, fun ε ↦ ?_⟩
  set B : ℝ := C * ε ^ 2
  have hB : 0 ≤ B := mul_nonneg hC (sq_nonneg ε)
  set ψ : ℝ → ℝ := fun k ↦ (1 + k ^ 2)⁻¹ * (rescaleSymbol φ ε k - φ 0)
  have hψ_cont : Continuous ψ := continuous_inv_one_add_sq.mul
    ((continuous_rescaleSymbol hdiff.continuous ε).sub continuous_const)
  have hψ_even : Function.Even ψ := fun k ↦ by simp [ψ, rescaleSymbol_even hEven ε k]
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ B := fun k ↦ by
    dsimp [ψ]; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + k ^ 2)),
      ← Real.rpow_neg_one, rescaleSymbol_def]; exact hsym ε k
  refine opNorm_le_of_weightedFourier_mul s _ hψ_cont.aestronglyMeasurable hψ_even hB hψ_bound
    fun u ↦ ?_
  set OpPhi := physMultiplierOfBound s 2
    (continuous_rescaleSymbol hdiff.continuous ε).aestronglyMeasurable
    (rescaleSymbol_even hEven ε)
    (add_nonneg (abs_nonneg _)
      (mul_nonneg (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
        hderiv2).choose_spec.1 (sq_nonneg ε)))
    (rescaleSymbol_quad_growth
      (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
        hderiv2).choose_spec.2 ε)
  set z : EvenRealBesselSpace (s - 2) :=
    evenRealInclusion (by linarith : s - 2 ≤ s - 2) (OpPhi u) -
      (φ 0) • evenRealInclusion (by linarith : s - 2 ≤ s) u
  have hz_eq : 𝓕 (z : H^{s - 2}(ℝ)).toLp =
      𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s - 2) (OpPhi u) : H^{s - 2}(ℝ)).toLp -
      ((φ 0 : ℝ) : ℂ) • 𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s) u : H^{s - 2}(ℝ)).toLp := by
    rw [wf_sub, wf_smul]
  filter_upwards [wf_physBessel_symm_two s z,
    Lp.coeFn_sub
      (𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s - 2) (OpPhi u) : H^{s - 2}(ℝ)).toLp)
      (((φ 0 : ℝ) : ℂ) • 𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s) u : H^{s - 2}(ℝ)).toLp),
    Lp.coeFn_smul ((φ 0 : ℝ) : ℂ)
      (𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s) u : H^{s - 2}(ℝ)).toLp),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s - 2) (OpPhi u),
    weightedFourierEquiv_physMultiplierOfBound s 2 _ _ _ _ u,
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) u]
    with ξ h1 h2 h3 h4 h5 h6
  change 𝓕 (((physBesselEquiv s 2).symm z : H^{s}(ℝ)).toLp) ξ = _
  rw [h1, hz_eq, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  have hpow : (1 + ξ ^ 2) ^ ((s - 2 - (s - 2)) / 2) * (1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) =
      (1 + ξ ^ 2) ^ ((s - 2 - s) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]; congr 1; ring
  set p : ℝ := (1 + (2 * Real.pi * ξ) ^ 2)⁻¹
  have hreal : ((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * p) *
        ((1 + ξ ^ 2) ^ ((s - 2 - (s - 2)) / 2) * ((1 + ξ ^ 2) ^ (-(2 : ℝ) / 2) *
          rescaleSymbol φ ε (2 * Real.pi * ξ)) - φ 0 * (1 + ξ ^ 2) ^ ((s - 2 - s) / 2)) =
        p * (rescaleSymbol φ ε (2 * Real.pi * ξ) - φ 0) := by
    linear_combination (1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * p * rescaleSymbol φ ε (2 * Real.pi * ξ) *
      hpow + p * (rescaleSymbol φ ε (2 * Real.pi * ξ) - φ 0) * rpow_two_sub_cancel s ξ
  have hC' := congrArg Complex.ofReal hreal
  dsimp [ψ]; rw [physBesselSymbol_rpow_neg_two]
  change _ = ((p * (rescaleSymbol φ ε (2 * Real.pi * ξ) - φ 0) : ℝ) : ℂ) * _
  rw [← hC']; simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring

/-- **Operator form of Lemma 2 (`\label{main_lemma}`)**:
for an even differentiable `φ : ℝ → ℝ` (not assumed globally bounded) with
`|φ'(ξ)| ≤ C₁ (1 + ξ^2)^{β/2}` (`β < 1`) and `|φ''(ξ)| ≤ C₂` on `(-ξ₁, ξ₁)` (`ξ₁ > 0`),
`‖J_{\mathrm{phys}}^{-2} (φ(ε D) - φ(0))‖_{H_e^s → H_e^s} ≤ C * |ε|^{(3 - 2β)/(2 - β)}`
for `|ε| ≤ 1`. -/
theorem exists_norm_physBessel_inv_two_sub_const_le
    (s : ℝ) {φ : ℝ → ℝ} {ξ₁ β C₁ C₂ : ℝ}
    (hEven : Function.Even φ) (hξ₁ : 0 < ξ₁) (hβ : β < 1)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hdiff : Differentiable ℝ φ)
    (hderiv : ∀ ξ, |deriv φ ξ| ≤ C₁ * (1 + ξ ^ 2) ^ (β / 2))
    (hdiff2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, DifferentiableAt ℝ (deriv φ) ξ)
    (hderiv2 : ∀ ξ ∈ Ioo (-ξ₁) ξ₁, |iteratedDeriv 2 φ ξ| ≤ C₂) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 →
      ‖(physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          ((evenRealInclusion (by linarith : s - 2 ≤ s - 2)).comp
              (physMultiplierOfBound s 2
                (continuous_rescaleSymbol hdiff.continuous ε).aestronglyMeasurable
                (rescaleSymbol_even hEven ε)
                (add_nonneg (abs_nonneg _)
                  (mul_nonneg (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                    hderiv2).choose_spec.1 (sq_nonneg ε)))
                (rescaleSymbol_quad_growth
                  (symbol_diff_bessel_bound_sq hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
                    hderiv2).choose_spec.2 ε)) -
            (φ 0) • evenRealInclusion (by linarith : s - 2 ≤ s))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C, hC, hsq⟩ :=
    exists_norm_physBessel_inv_two_sub_const_sq_le s hEven hξ₁ hβ hC₁ hC₂ hdiff hderiv hdiff2
      hderiv2
  refine ⟨C, hC, fun ε hε ↦ (hsq ε).trans ?_⟩
  gcongr
  have hden : 0 < 2 - β := by linarith
  have hexp_pos : 0 < (3 - 2 * β) / (2 - β) := div_pos (by linarith) hden
  have hexp_le : (3 - 2 * β) / (2 - β) ≤ 2 := by rw [div_le_iff₀ hden]; linarith
  by_cases hε0 : ε = 0
  · subst hε0; simp [Real.zero_rpow hexp_pos.ne']
  · calc ε ^ 2 = |ε| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      _ ≤ |ε| ^ ((3 - 2 * β) / (2 - β)) :=
          Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hε0) hε hexp_le

/-- Operator form of Lemma 2 (`\label{main_lemma}`) specialized to `opFEps`. -/
theorem exists_norm_physBessel_inv_two_opFEps_sub_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 →
      ‖((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          (evenRealInclusion (by linarith : s - 2 ≤ s))).comp
        (opFEps hA s ε - (F 0) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C₁, hC₁, hderiv⟩ := hA.exists_deriv_growth_bound
  obtain ⟨C₂, hC₂, hderiv2⟩ := hA.exists_second_deriv_bound_FGH_Ioo
  obtain ⟨C, hC, hsym⟩ := symbol_diff_bessel_bound hA.even_F hA.xi1_pos hA.beta_lt_one hC₁ hC₂
    hA.differentiable_F (fun ξ ↦ (hderiv ξ).2.1)
    (fun ξ hξ ↦ (hA.differentiableAt_deriv_FGH_Ioo ξ hξ).1) (fun ξ hξ ↦ (hderiv2 ξ hξ).1)
  exact ⟨C, hC, fun ε hε ↦ norm_physBessel_inv_two_op_sub_const_le s _
    (continuous_rescaleSymbol hA.differentiable_F.continuous ε) (rescaleSymbol_even hA.even_F ε)
    (F 0) (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg ε) _))
    (fun k ↦ by rw [rescaleSymbol_def]; exact hsym ε hε k) (weightedFourierEquiv_opFEps hA s ε)⟩

/-- Unbounded-symbol version of Lemma 2 (`\label{main_lemma}`) for `H_ε` when `sₕ ≤ 2`. -/
theorem exists_norm_physBessel_inv_two_H_eps_sub_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (hsₕ2 : sₕ ≤ 2) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε1 : |ε| ≤ 1) →
      ‖(physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          ((evenRealInclusion (by linarith : s - 2 ≤ s - sₕ)).comp (opHEps hA s hε1) -
            (H 0) • evenRealInclusion (by linarith : s - 2 ≤ s))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C₁, hC₁, hderiv⟩ := hA.exists_deriv_growth_bound
  obtain ⟨C₂, hC₂, hderiv2⟩ := hA.exists_second_deriv_bound_FGH_Ioo
  obtain ⟨C, hC, hsym⟩ := symbol_diff_bessel_bound hA.even_H hA.xi1_pos hA.beta_lt_one hC₁ hC₂
    hA.differentiable_H (fun ξ ↦ (hderiv ξ).2.2.2)
    (fun ξ hξ ↦ (hA.differentiableAt_deriv_FGH_Ioo ξ hξ).2.2) (fun ξ hξ ↦ (hderiv2 ξ hξ).2.2)
  refine ⟨C, hC, fun ε hε1 ↦ ?_⟩
  set B : ℝ := C * |ε| ^ ((3 - 2 * β) / (2 - β))
  have hB : 0 ≤ B := mul_nonneg hC (Real.rpow_nonneg (abs_nonneg ε) _)
  set ψ : ℝ → ℝ := fun k ↦ (1 + k ^ 2)⁻¹ * (rescaleSymbol H ε k - H 0)
  have hψ_cont : Continuous ψ := continuous_inv_one_add_sq.mul
    ((continuous_rescaleSymbol hA.differentiable_H.continuous ε).sub continuous_const)
  have hψ_even : Function.Even ψ := fun k ↦ by simp [ψ, rescaleSymbol_even hA.even_H ε k]
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ B := fun k ↦ by
    dsimp [ψ]; rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + k ^ 2)),
      ← Real.rpow_neg_one, rescaleSymbol_def]; exact hsym ε hε1 k
  refine opNorm_le_of_weightedFourier_mul s _ hψ_cont.aestronglyMeasurable hψ_even hB hψ_bound
    fun u ↦ ?_
  set z : EvenRealBesselSpace (s - 2) :=
    evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) (opHEps hA s hε1 u) -
      (H 0) • evenRealInclusion (by linarith : s - 2 ≤ s) u
  have hz_eq : 𝓕 (z : H^{s - 2}(ℝ)).toLp =
      𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) (opHEps hA s hε1 u) :
        H^{s - 2}(ℝ)).toLp -
      ((H 0 : ℝ) : ℂ) • 𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s) u : H^{s - 2}(ℝ)).toLp := by
    rw [wf_sub, wf_smul]
  filter_upwards [wf_physBessel_symm_two s z,
    Lp.coeFn_sub
      (𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) (opHEps hA s hε1 u) :
        H^{s - 2}(ℝ)).toLp)
      (((H 0 : ℝ) : ℂ) •
        𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s) u : H^{s - 2}(ℝ)).toLp),
    Lp.coeFn_smul ((H 0 : ℝ) : ℂ)
      (𝓕 (evenRealInclusion (by linarith : s - 2 ≤ s) u : H^{s - 2}(ℝ)).toLp),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) (opHEps hA s hε1 u),
    weightedFourierEquiv_opHEps hA s hε1 u,
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) u]
    with ξ h1 h2 h3 h4 h5 h6
  change 𝓕 (((physBesselEquiv s 2).symm z : H^{s}(ℝ)).toLp) ξ = _
  rw [h1, hz_eq, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  have hpow : (1 + ξ ^ 2) ^ ((s - 2 - (s - sₕ)) / 2) * (1 + ξ ^ 2) ^ (-sₕ / 2) =
      (1 + ξ ^ 2) ^ ((s - 2 - s) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]; congr 1; ring
  set p : ℝ := (1 + (2 * Real.pi * ξ) ^ 2)⁻¹
  have hreal : ((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * p) *
        ((1 + ξ ^ 2) ^ ((s - 2 - (s - sₕ)) / 2) * ((1 + ξ ^ 2) ^ (-sₕ / 2) *
          rescaleSymbol H ε (2 * Real.pi * ξ)) - H 0 * (1 + ξ ^ 2) ^ ((s - 2 - s) / 2)) =
        p * (rescaleSymbol H ε (2 * Real.pi * ξ) - H 0) := by
    linear_combination (1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) * p * rescaleSymbol H ε (2 * Real.pi * ξ) *
      hpow + p * (rescaleSymbol H ε (2 * Real.pi * ξ) - H 0) * rpow_two_sub_cancel s ξ
  have hC := congrArg Complex.ofReal hreal
  dsimp [ψ]; rw [physBesselSymbol_rpow_neg_two]
  change _ = ((p * (rescaleSymbol H ε (2 * Real.pi * ξ) - H 0) : ℝ) : ℂ) * _
  rw [← hC]; simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring

private theorem physBessel_inv_two_opGEps_comm
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hsₕ2 : sₕ ≤ 2)
    {ε : ℝ} (hε0 : ε ≠ 0) (hε1 : |ε| ≤ 1) (u : EvenRealBesselSpace (s - sₕ)) :
    (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s) (opGEps hA s hε0 hε1 u)) =
      opGEps0 hA s ε ((physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) u)) := by
  apply Subtype.ext; apply (weightedFourierEquiv s).injective; refine Lp.ext ?_
  filter_upwards [wf_physBessel_symm_two s
      (evenRealInclusion (by linarith : s - 2 ≤ s) (opGEps hA s hε0 hε1 u)),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s) (opGEps hA s hε0 hε1 u),
    weightedFourierEquiv_opGEps hA s hε0 hε1 u, weightedFourierEquiv_opGEps0 hA s ε
      ((physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) u)),
    wf_physBessel_symm_two s (evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) u),
    weightedFourierEquiv_evenRealInclusion (by linarith : s - 2 ≤ s - sₕ) u]
    with ξ a1 a2 a3 b1 b2 b3
  simp only [weightedFourierEquiv_apply] at a1 a2 a3 b1 b2 b3 ⊢
  rw [a1, a2, a3, b1, b2, b3]
  have hpow : (1 + ξ ^ 2) ^ ((s - 2 - s) / 2) * (1 + ξ ^ 2) ^ (-(-sₕ) / 2) =
      (1 + ξ ^ 2) ^ ((s - 2 - (s - sₕ)) / 2) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ξ ^ 2)]; congr 1; ring
  have hpowC := congrArg Complex.ofReal hpow
  push_cast at hpowC ⊢
  linear_combination (((1 + ξ ^ 2) ^ (- -(2 : ℝ) / 2) : ℝ) : ℂ) *
    (((physBesselSymbol ξ) ^ (-(2 : ℝ)) : ℝ) : ℂ) *
    (rescaleSymbol G ε (2 * Real.pi * ξ) : ℂ) * 𝓕 (u : H^{s - sₕ}(ℝ)).toLp ξ * hpowC

/-- **Bilinear `J_{\mathrm{phys}}^{-2} G_ε(v · H_ε w)` approximation**:
for `1 ≤ s`, `sₕ ≤ 2`, and `0 < |ε| ≤ 1`,
`‖J_{\mathrm{phys}}^{-2} G_ε(v · H_ε w) - G(0) H(0) J_{\mathrm{phys}}^{-2}(v · w)‖_{H^s}`
is bounded by `C * |ε|^{(3 - 2β)/(2 - β)} * ‖v‖_{H^s} * ‖w‖_{H^s}`. -/
theorem exists_norm_physBessel_inv_two_bilinearGHEps_sub_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) {s : ℝ} (hs1 : 1 ≤ s) (hsₕ2 : sₕ ≤ 2) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → (hε1 : |ε| ≤ 1) → ∀ v w : EvenRealBesselSpace s,
      ‖(physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
          (bilinearGHEps hA (by linarith : (1 / 2 : ℝ) < s) (by linarith : sₕ / 2 ≤ s)
            hε0 hε1 v w)) -
        (G 0 * H 0) • (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealAlgMul (by linarith : (1 / 2 : ℝ) < s) v w))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by
  have hs12 : (1 / 2 : ℝ) < s := by linarith
  have hs_sh : sₕ / 2 ≤ s := by linarith
  obtain ⟨C₁, hC₁, hderiv⟩ := hA.exists_deriv_growth_bound
  obtain ⟨C₂, hC₂, hderiv2⟩ := hA.exists_second_deriv_bound_FGH_Ioo
  obtain ⟨C_Gdiff, hC_Gdiff, hGsym⟩ := symbol_diff_bessel_bound hA.even_G hA.xi1_pos hA.beta_lt_one
    hC₁ hC₂ hA.differentiable_G (fun ξ ↦ (hderiv ξ).2.2.1)
    (fun ξ hξ ↦ (hA.differentiableAt_deriv_FGH_Ioo ξ hξ).2.1) (fun ξ hξ ↦ (hderiv2 ξ hξ).2.1)
  have hGdiff : ∀ ε : ℝ, |ε| ≤ 1 →
      ‖((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          (evenRealInclusion (by linarith : s - 2 ≤ s))).comp
        (opGEps0 hA s ε - (G 0) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s))‖ ≤
        C_Gdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) := fun ε hε ↦
    norm_physBessel_inv_two_op_sub_const_le s _
      (continuous_rescaleSymbol hA.differentiable_G.continuous ε) (rescaleSymbol_even hA.even_G ε)
      (G 0) (mul_nonneg hC_Gdiff (Real.rpow_nonneg (abs_nonneg ε) _))
      (fun k ↦ by rw [rescaleSymbol_def]; exact hGsym ε hε k) (weightedFourierEquiv_opGEps0 hA s ε)
  obtain ⟨C_Hdiff, hC_Hdiff, hHdiff⟩ := exists_norm_physBessel_inv_two_H_eps_sub_le hA hsₕ2 s
  obtain ⟨C_G0, hC_G0, hG0⟩ := exists_norm_opGEps0_le hA s
  set K_alg : ℝ := selbergTesfahunConst s s (-s)
  set K_conj : ℝ := (2 * Real.pi) ^ (2 : ℝ) * selbergTesfahunConst s (s - 2) (2 - s)
  have hK_alg : 0 ≤ K_alg := selbergTesfahunConst_nonneg _ _ _
  have hK_conj : 0 ≤ K_conj :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (selbergTesfahunConst_nonneg _ _ _)
  refine ⟨|H 0| * C_Gdiff * K_alg + C_G0 * K_conj * C_Hdiff, by positivity,
    fun ε hε0 hε1 v w ↦ ?_⟩
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  set L_G := Jinv.comp (opGEps0 hA s ε - (G 0) • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s))
  set L_H := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    ((evenRealInclusion (by linarith : s - 2 ≤ s - sₕ)).comp (opHEps hA s hε1) -
      (H 0) • evenRealInclusion (by linarith : s - 2 ≤ s))
  set t1 := (H 0) • L_G (evenRealAlgMul hs12 v w)
  set t2 := opGEps0 hA s ε (physBesselConjMul hs1 v (L_H w))
  have hsplit : (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s)
      (bilinearGHEps hA hs12 hs_sh hε0 hε1 v w)) -
      (G 0 * H 0) • (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s) (evenRealAlgMul hs12 v w)) = t1 + t2 := by
    have hconj : physBesselConjMul hs1 v (L_H w) =
        (physBesselEquiv s 2).symm (evenRealInclusion (by linarith : s - 2 ≤ s - sₕ)
          (evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
            (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
            v (opHEps hA s hε1 w))) - (H 0) • Jinv (evenRealAlgMul hs12 v w) := by
      dsimp only [L_H]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, FunLike.coe_sub,
        Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply]
      rw [map_sub, map_smul, map_sub, map_smul, physBesselConjMul_apply_physBesselEquiv_symm,
        physBesselConjMul_eq_on_higher hs1 v w]
      congr 1; congr 1; rw [evenRealMul_evenRealInclusion_right, evenRealInclusion_evenRealMul]
    have hG_J_comm : opGEps0 hA s ε (Jinv (evenRealAlgMul hs12 v w)) =
        Jinv (opGEps0 hA s ε (evenRealAlgMul hs12 v w)) := by
      have h1 := physBessel_inv_two_opGEps_comm hA hsₕ2 hε0 hε1
        (evenRealInclusion (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) (evenRealAlgMul hs12 v w))
      rw [opGEps_comp_evenRealInclusion, evenRealInclusion_comp] at h1; exact h1.symm
    have hLHS := physBessel_inv_two_opGEps_comm hA hsₕ2 hε0 hε1
      (evenRealMul (by linarith [hA.sh_nonneg] : s - sₕ ≤ s) le_rfl
        (by linarith : 0 ≤ s + (s - sₕ)) (by linarith : (1 / 2 : ℝ) < s + (s - sₕ) - (s - sₕ))
        v (opHEps hA s hε1 w))
    rw [bilinearGHEps_apply, hLHS]; dsimp only [t1, t2, L_G]
    rw [hconj, map_sub, map_smul, hG_J_comm]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.id_apply, map_sub, map_smul, smul_sub, smul_smul,
      mul_comm (H 0) (G 0)]; abel
  rw [hsplit]
  have ht1 : ‖t1‖ ≤ (|H 0| * C_Gdiff * K_alg) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by
    have hnorm_G : ‖L_G‖ ≤ C_Gdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) := hGdiff ε hε1
    have hstep := L_G.le_of_opNorm_le hnorm_G (evenRealAlgMul hs12 v w)
    calc ‖t1‖ = |H 0| * ‖L_G (evenRealAlgMul hs12 v w)‖ := by
          dsimp [t1]; rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |H 0| * (C_Gdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖evenRealAlgMul hs12 v w‖) :=
          mul_le_mul_of_nonneg_left hstep (abs_nonneg _)
      _ ≤ |H 0| * (C_Gdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) * (K_alg * ‖v‖ * ‖w‖)) := by
          gcongr; exact norm_evenRealAlgMul_le hs12 v w
      _ = (|H 0| * C_Gdiff * K_alg) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by ring
  have ht2 : ‖t2‖ ≤ (C_G0 * K_conj * C_Hdiff) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by
    have hstep1 := (opGEps0 hA s ε).le_of_opNorm_le (hG0 ε) (physBesselConjMul hs1 v (L_H w))
    have hstep2 := norm_physBesselConjMul_apply_le hs1 v (L_H w)
    have hstep3 := L_H.le_of_opNorm_le (hHdiff ε hε1) w
    calc ‖t2‖ ≤ C_G0 * ‖physBesselConjMul hs1 v (L_H w)‖ := hstep1
      _ ≤ C_G0 * (K_conj * ‖v‖ * ‖L_H w‖) := mul_le_mul_of_nonneg_left hstep2 hC_G0
      _ ≤ C_G0 * (K_conj * ‖v‖ * (C_Hdiff * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖w‖)) := by gcongr
      _ = (C_G0 * K_conj * C_Hdiff) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by ring
  calc ‖t1 + t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_add_le t1 t2
    _ ≤ (|H 0| * C_Gdiff * K_alg) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ +
          (C_G0 * K_conj * C_Hdiff) * |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ :=
        add_le_add ht1 ht2
    _ = (|H 0| * C_Gdiff * K_alg + C_G0 * K_conj * C_Hdiff) *
          |ε| ^ ((3 - 2 * β) / (2 - β)) * ‖v‖ * ‖w‖ := by ring

private theorem continuous_inv_waveSpeed_add {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (ε : ℝ) :
    Continuous (fun k : ℝ ↦ (waveSpeed M ε + rescaleSymbol M ε k)⁻¹) :=
  (continuous_const.add (continuous_rescaleSymbol hA.differentiable_M.continuous ε)).inv₀
    (fun k ↦ by
      rw [Pi.add_apply, rescaleSymbol_def]
      exact (lt_of_lt_of_le hA.exists_pos_le_waveSpeed_add_M.choose_spec.1
        (hA.exists_pos_le_waveSpeed_add_M.choose_spec.2 ε k)).ne')

/-- **Sharp quadratic operator form of Corollary 3 (`\label{main_corollary}`)**:
`‖J_{\mathrm{phys}}^{-2} ((ω_ε + M_ε)⁻¹ - (2 M(0))⁻¹)‖_{H_e^s → H_e^s} ≤ C * ε^2` for all `ε : ℝ`.
-/
theorem exists_norm_physBessel_inv_two_invSumOp_sub_sq_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ,
      ‖((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          (evenRealInclusion (by linarith : s - 2 ≤ s))).comp
        (invSumOpEps hA s ε -
          (2 * M 0)⁻¹ • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s))‖ ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, hsym⟩ := inv_waveSpeed_add_symbol_bessel_bound_sq hA
  refine ⟨C, hC, fun ε ↦ norm_physBessel_inv_two_op_sub_const_le s _
    (continuous_inv_waveSpeed_add hA ε)
    (fun k ↦ by simp [rescaleSymbol_even hA.even_M ε k]) (2 * M 0)⁻¹
    (mul_nonneg hC (sq_nonneg ε)) (fun k ↦ by rw [rescaleSymbol_def]; exact hsym ε k)
    (weightedFourierEquiv_invSumOpEps hA s ε)⟩

/-- **Operator form of Corollary 3 (`\label{main_corollary}`)**:
`‖J_{\mathrm{phys}}^{-2} ((ω_ε + M_ε)⁻¹ - (2 M(0))⁻¹)‖_{H_e^s → H_e^s} ≤ C |ε|^{(3 - 2β)/(2 - β)}`.
-/
theorem exists_norm_physBessel_inv_two_invSumOp_sub_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, |ε| ≤ 1 →
      ‖((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
          (evenRealInclusion (by linarith : s - 2 ≤ s))).comp
        (invSumOpEps hA s ε -
          (2 * M 0)⁻¹ • ContinuousLinearMap.id ℝ (EvenRealBesselSpace s))‖ ≤
        C * |ε| ^ ((3 - 2 * β) / (2 - β)) := by
  obtain ⟨C, hC, hsym⟩ := inv_waveSpeed_add_symbol_bessel_bound hA
  refine ⟨C, hC, fun ε hε ↦ norm_physBessel_inv_two_op_sub_const_le s _
    (continuous_inv_waveSpeed_add hA ε)
    (fun k ↦ by simp [rescaleSymbol_even hA.even_M ε k]) (2 * M 0)⁻¹
    (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg ε) _))
    (fun k ↦ by rw [rescaleSymbol_def]; exact hsym ε hε k)
    (weightedFourierEquiv_invSumOpEps hA s ε)⟩

/-- **Operator form of Lemma 3** (`\label{Stefanov_Wright_lemma_1}`,
`\label{Stefanov_Wright_inverse}`): there exists `C > 0` such that for every `ε ≠ 0`,
`‖ε^2 (ω_ε - M_ε)⁻¹ - (-2 / M''(0)) J_{\mathrm{phys}}^{-2}‖_{H_e^s → H_e^s} ≤ C * ε^2`. -/
theorem exists_norm_invDiffScaledOp_sub_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C > 0, ∀ ε : ℝ, (hε : ε ≠ 0) →
      ‖invDiffScaledOpEps hA s hε -
        (-2 / iteratedDeriv 2 M 0) •
          ((physBesselEquiv s 2).symm.toContinuousLinearMap.comp
            (evenRealInclusion (by linarith : s - 2 ≤ s)))‖ ≤ C * ε ^ 2 := by
  obtain ⟨C, hC, hsw⟩ := stefanov_wright_resolvent_bound hA
  refine ⟨C, hC, fun ε hε ↦ ?_⟩
  set ψ : ℝ → ℝ := fun k ↦
    ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε k) - (-2 / iteratedDeriv 2 M 0) * (1 + k ^ 2)⁻¹
  have hψ_cont : Continuous ψ :=
    (continuous_const.div
      (continuous_const.sub (continuous_rescaleSymbol hA.differentiable_M.continuous ε))
      (fun k ↦ by
        rw [Pi.sub_apply, rescaleSymbol_def]
        exact (hA.waveSpeed_sub_M_pos hε k).ne')).sub
      (continuous_const.mul continuous_inv_one_add_sq)
  have hψ_even : Function.Even ψ := fun k ↦ by simp [ψ, rescaleSymbol_even hA.even_M ε k]
  have hB : 0 ≤ C * ε ^ 2 := mul_nonneg hC.le (sq_nonneg ε)
  have hψ_bound : ∀ k : ℝ, |ψ k| ≤ C * ε ^ 2 := fun k ↦ by
    have hrew : ψ k = ε ^ 2 / (waveSpeed M ε - M (ε * k)) +
        2 / (iteratedDeriv 2 M 0 * (1 + k ^ 2)) := by
      dsimp [ψ]; rw [rescaleSymbol_def]
      have h1 : iteratedDeriv 2 M 0 ≠ 0 := hA.iteratedDeriv_two_M_zero_neg.ne
      have h2 : (1 + k ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    rw [hrew]; exact hsw ε hε k
  refine opNorm_le_of_weightedFourier_mul s _ hψ_cont.aestronglyMeasurable hψ_even hB hψ_bound
    fun u ↦ ?_
  set c : ℝ := -2 / iteratedDeriv 2 M 0
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  have hsub_eq :
      𝓕 ((invDiffScaledOpEps hA s hε u - c • Jinv u : EvenRealBesselSpace s) : H^{s}(ℝ)).toLp =
        𝓕 ((invDiffScaledOpEps hA s hε u : H^{s}(ℝ)).toLp) -
          (c : ℂ) • 𝓕 ((Jinv u : H^{s}(ℝ)).toLp) := by rw [wf_sub, wf_smul]
  filter_upwards [Lp.coeFn_sub (𝓕 ((invDiffScaledOpEps hA s hε u : H^{s}(ℝ)).toLp))
      ((c : ℂ) • 𝓕 ((Jinv u : H^{s}(ℝ)).toLp)),
    Lp.coeFn_smul (c : ℂ) (𝓕 ((Jinv u : H^{s}(ℝ)).toLp)),
    weightedFourierEquiv_invDiffScaledOpEps hA s hε u, weightedFourierEquiv_physBessel_inv_two s u]
    with ξ h1 h2 h3 h4
  change 𝓕 ((invDiffScaledOpEps hA s hε u - c • Jinv u : EvenRealBesselSpace s) :
    H^{s}(ℝ)).toLp ξ = _
  rw [hsub_eq, h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
  change ((ε ^ 2 / (waveSpeed M ε - rescaleSymbol M ε (2 * Real.pi * ξ)) : ℝ) : ℂ) *
      𝓕 (u : H^{s}(ℝ)).toLp ξ -
      (c : ℂ) * 𝓕 (((physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s) u) : H^{s}(ℝ)).toLp) ξ = _
  rw [h4]; dsimp [ψ, c]; push_cast; ring

/-- Uniform operator norm bound for `invSqDiffScaledOpEps hA s hε` for `0 < |ε| ≤ 1`. -/
theorem exists_norm_invSqDiffScaledOp_le
    {M F G H : ℝ → ℝ} {ξ₁ β sₕ : ℝ}
    (hA : IsAdmissibleSymbolQuadruple M F G H ξ₁ β sₕ) (s : ℝ) :
    ∃ C ≥ 0, ∀ ε : ℝ, (hε0 : ε ≠ 0) → |ε| ≤ 1 → ‖invSqDiffScaledOpEps hA s hε0‖ ≤ C := by
  obtain ⟨C₁, hC₁, hdiff⟩ := exists_norm_invDiffScaledOp_sub_le hA s
  obtain ⟨C₂, hC₂, hsum⟩ := exists_norm_invSumOpEps_le hA s
  set Jinv := (physBesselEquiv s 2).symm.toContinuousLinearMap.comp
    (evenRealInclusion (by linarith : s - 2 ≤ s))
  refine ⟨(C₁ + ‖(-2 / iteratedDeriv 2 M 0) • Jinv‖) * C₂, by positivity, fun ε hε0 hε1 ↦ ?_⟩
  have hε2 : ε ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_one₀ (abs_nonneg ε) hε1 (n := 2)
  have hD : ‖invDiffScaledOpEps hA s hε0‖ ≤ C₁ + ‖(-2 / iteratedDeriv 2 M 0) • Jinv‖ := by
    have htri := norm_le_norm_sub_add (invDiffScaledOpEps hA s hε0)
      ((-2 / iteratedDeriv 2 M 0) • Jinv)
    linarith [(hdiff ε hε0).trans (mul_le_of_le_one_right hC₁.le hε2)]
  rw [invSqDiffScaledOpEps_def]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hD (hsum ε) (norm_nonneg _) (by positivity))

end ApproximationLemmas

/-! ### Lemma 4 (`\label{Stefanov_Wright_lemma_2}`): invertibility of `1 - 2 γ J^{-2}(σ ·)` -/

section KdVInvertibility

private theorem toDistr_smul_coe {s : ℝ} (c : ℝ) (u : EvenRealBesselSpace s) :
    ((c • u : EvenRealBesselSpace s) : H^{s}(ℝ)).toDistr = (c : ℂ) • (u : H^{s}(ℝ)).toDistr :=
  toDistr_smul (c : ℂ) (u : H^{s}(ℝ))

/-- **Lemma 4 (`\label{Stefanov_Wright_lemma_2}`, `\label{K_definition}`)**:
for every `s : ℝ` and `γ ≠ 0`, the linearized KdV operator
`𝒦 = 1 - 2 γ J_{\mathrm{phys}}^{-2} (σ_γ ·)` is bounded and invertible on `H_e^s(ℝ)`
(matching `evenRealSchwartzMul` for all `s : ℝ`, and `evenRealAlgMul` for `s > 1 / 2`). -/
theorem kdvLinearizedEquiv_isInvertible (s : ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (kdvLinearizedOp s).IsInvertible ∧
      (∀ w : EvenRealBesselSpace s, kdvLinearizedOp s w = w - (2 * γ) • (physBesselEquiv s 2).symm
        (evenRealInclusion (by linarith : s - 2 ≤ s)
          (evenRealSchwartzMul s (kdvSolitonSchwartz_im γ) (kdvSolitonSchwartz_even γ) w))) ∧
      (∀ (hs : (1 / 2 : ℝ) < s) (w : EvenRealBesselSpace s),
        kdvLinearizedOp s w = w - (2 * γ) • (physBesselEquiv s 2).symm
          (evenRealInclusion (by linarith : s - 2 ≤ s)
            (evenRealAlgMul hs (kdvSoliton γ s) w))) := by
  refine ⟨isInvertible_kdvLinearizedOp s, fun w ↦ ?_, fun hs w ↦ kdvLinearizedOp_eq_sub_mul hγ hs w⟩
  rw [kdvLinearizedOp_apply, kdvCompactOp_apply]; congr 1
  rw [← map_smul (physBesselEquiv s 2).symm, ← map_smul (evenRealInclusion _),
    ← map_smul (physBesselEquiv s 2).symm, ← map_smul (evenRealInclusion _)]
  congr 2; apply Subtype.ext; apply BesselPotentialSpace.ext
  rw [toDistr_smul_coe, toDistr_smul_coe, toDistr_evenRealSchwartzMul, toDistr_evenRealSchwartzMul]
  change ((3 : ℝ) : ℂ) •
      TemperedDistribution.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) (w : H^{s}(ℝ)).toDistr =
    ((2 * γ : ℝ) : ℂ) •
      TemperedDistribution.smulLeftCLM ℂ (kdvSolitonSchwartz γ : ℝ → ℂ) (w : H^{s}(ℝ)).toDistr
  ext φ
  have hsch : SchwartzMap.smulLeftCLM ℂ (kdvSolitonSchwartz γ : ℝ → ℂ) φ =
      ((3 / (2 * γ) : ℝ) : ℂ) • SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) φ := by
    ext x
    simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply kdvSechSqSchwartz.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (kdvSolitonSchwartz γ).hasTemperateGrowth,
      kdvSolitonSchwartz_apply, kdvSechSqSchwartz_apply, kdvSolitonFun_def, smul_eq_mul]
    push_cast; ring
  change ((3 : ℝ) : ℂ) *
      (w : H^{s}(ℝ)).toDistr (SchwartzMap.smulLeftCLM ℂ (kdvSechSqSchwartz : ℝ → ℂ) φ) =
    ((2 * γ : ℝ) : ℂ) *
      (w : H^{s}(ℝ)).toDistr (SchwartzMap.smulLeftCLM ℂ (kdvSolitonSchwartz γ : ℝ → ℂ) φ)
  rw [hsch, map_smul, smul_eq_mul, ← mul_assoc]
  congr 1; push_cast; field_simp [hγ]

end KdVInvertibility
end Papers.arxiv_2011_09543
end
