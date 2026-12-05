module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Christopher Hofmann,
   Peter Mathé, and Robert Plato, "Nonlinear Tikhonov regularization in Hilbert scales with
   oversmoothing penalty: inspecting balancing principles", arXiv:2012.11216 (v1),
   https://arxiv.org/abs/2012.11216v1 (DOI: 10.1201/9781003050575-4). Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
   Section 5). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2012_11216.ProximalAuxiliary
public import Papers.arxiv_2012_11216.QuasiOptimality
public import Papers.arxiv_2012_11216.TikhonovFunctional

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Oversmoothing Error Decomposition and Prototypical Smoothness Regimes

Oversmoothing Tikhonov error decomposition under general spectral source conditions and its
specializations to Hölder smoothness, logarithmic smoothness, and the source-free regime from
Section 2.2 of `arXiv:2012.11216v1` (`hhmp.tex`, ,
, , , ,
, , , , and
).

## Formalization Notes

None.
-/

public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped InnerProductSpace LinearPMap

namespace Papers.arxiv_2012_11216

/-- Noise-amplification constant `K₂ := max 1 (2 / c_a)` in the oversmoothing error bound. -/
noncomputable def oversmoothingK2 (c_a : ℝ) : ℝ := max 1 (2 / c_a)
theorem oversmoothingK2_def (c_a : ℝ) : oversmoothingK2 c_a = max 1 (2 / c_a) := by rfl

/-- `oversmoothingK2 c_a` is always at least `1`. -/
theorem one_le_oversmoothingK2 (c_a : ℝ) : 1 ≤ oversmoothingK2 c_a := le_max_left 1 (2 / c_a)

/-- `oversmoothingK2 c_a` dominates `2 / c_a`. -/
theorem two_div_le_oversmoothingK2 (c_a : ℝ) : 2 / c_a ≤ oversmoothingK2 c_a := le_max_right _ _

/-- `oversmoothingK2 c_a` is strictly positive for every `c_a : ℝ`. -/
theorem oversmoothingK2_pos (c_a : ℝ) : 0 < oversmoothingK2 c_a :=
  zero_lt_one.trans_le (one_le_oversmoothingK2 c_a)

/-- Noise-amplification index function `λ(α) := α ^ (a / (2a + 2)) / max 1 (2 / c_a)`. -/
noncomputable def oversmoothingLambda (c_a a α : ℝ) : ℝ :=
  noiseLambda (oversmoothingK2 c_a) (a / (2 * a + 2)) α
theorem oversmoothingLambda_def (c_a a α : ℝ) :
    oversmoothingLambda c_a a α = noiseLambda (oversmoothingK2 c_a) (a / (2 * a + 2)) α := by rfl

/-- Strict positivity of `oversmoothingLambda c_a a α` for `α > 0`. -/
theorem oversmoothingLambda_pos (c_a a : ℝ) {α : ℝ} (hα : 0 < α) :
    0 < oversmoothingLambda c_a a α := noiseLambda_pos (oversmoothingK2_pos c_a) _ hα

/-- Explicit power representation of `δ / oversmoothingLambda c_a a α` for `α > 0`. -/
theorem div_oversmoothingLambda_eq (c_a a δ : ℝ) {α : ℝ} (hα : 0 < α) :
    δ / oversmoothingLambda c_a a α = oversmoothingK2 c_a * δ * α ^ (-(a / (2 * a + 2))) :=
  div_noiseLambda_eq hα

/-- Whenever `a > 0`, `oversmoothingLambda c_a a` is an index function. -/
theorem isIndexFunction_oversmoothingLambda (c_a : ℝ) {a : ℝ} (ha : 0 < a) :
    IsIndexFunction (oversmoothingLambda c_a a) :=
  isIndexFunction_noiseLambda (oversmoothingK2_pos c_a) (div_pos ha (by positivity))

section MainResults

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SeminormedAddCommGroup Y] {B : X →ₗ.[ℝ] X} {DF : Set X} {F : X → Y} {xdag xbar w v : X}
  {ψ φ : ℝ → ℝ}

private noncomputable def qualOp (hB : IsHilbertScaleGenerator B) (a θ α : ℝ) : X →L[ℝ] X :=
  cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) ∘L hB.auxResolvent a α
private noncomputable def qualTerm (hB : IsHilbertScaleGenerator B) (a θ α : ℝ) (z : X) : ℝ :=
  α ^ (1 - θ) * ‖qualOp hB a θ α z‖
private noncomputable def biasK1 (c_a C_a : ℝ) : ℝ := max (C_a / c_a + 1) C_a
private noncomputable def biasL1 (c_a : ℝ) : ℝ := max (1 / c_a) 2
private lemma biasK1_pos {c_a C_a : ℝ} (hc : 0 < c_a) (hC : c_a ≤ C_a) : 0 < biasK1 c_a C_a :=
  (hc.trans_le hC).trans_le (le_max_right _ _)
private lemma biasL1_pos (c_a : ℝ) : 0 < biasL1 c_a := two_pos.trans_le (le_max_right _ _)
private lemma continuousOn_inv_add_spectrum_G (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ}
    (hα : 0 < α) : ContinuousOn (fun t : ℝ ↦ (t + α)⁻¹) (spectrum ℝ (hB.auxOperatorG a)) :=
  (continuous_id'.add continuous_const).continuousOn.inv₀ fun t ht ↦ by
    have ht0 : 0 ≤ t := hB.spectrum_auxOperatorG_subset a ht; change t + α ≠ 0; linarith
private lemma qualOp_eq_cfc (hB : IsHilbertScaleGenerator B) (a : ℝ) {θ α : ℝ} (hθ0 : 0 ≤ θ)
    (hα : 0 < α) : qualOp hB a θ α = cfc (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹) (hB.auxOperatorG a) := by
  dsimp only [qualOp]; rw [← ContinuousLinearMap.mul_def, hB.auxResolvent_def,
    ← cfc_mul (fun t : ℝ ↦ t ^ θ) (fun t : ℝ ↦ (t + α)⁻¹) (hB.auxOperatorG a)
      (Real.continuous_rpow_const hθ0).continuousOn (continuousOn_inv_add_spectrum_G hB a hα)]
private lemma opNorm_cfc_auxOperatorG_le (hB : IsHilbertScaleGenerator B) (a : ℝ) (f : ℝ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (h0 : ∀ t ∈ Icc 0 ‖hB.auxOperatorG a‖, 0 ≤ f t)
    (hle : ∀ t ∈ Icc 0 ‖hB.auxOperatorG a‖, f t ≤ M) : ‖cfc f (hB.auxOperatorG a)‖ ≤ M :=
  norm_cfc_le hM fun t ht ↦ by
    have ht' := hB.spectrum_auxOperatorG_subset_Icc a ht
    rw [Real.norm_of_nonneg (h0 t ht')]; exact hle t ht'
private lemma auxElement_sub_xdag_eq (hB : IsHilbertScaleGenerator B) (a : ℝ) {α : ℝ} (hα : 0 < α) :
    hB.auxElement a α xdag xbar - xdag = -(α • hB.auxResolvent a α (xdag - xbar)) := by
  rw [hB.auxElement_eq_sub a hα xdag xbar]; abel
private lemma norm_auxElement_sub_xdag_eq (hB : IsHilbertScaleGenerator B) {a α : ℝ} (ha : 0 < a)
    (hα : 0 < α) : ‖hB.auxElement a α xdag xbar - xdag‖ = qualTerm hB a 0 α (xdag - xbar) := by
  have hid : cfc (fun t : ℝ ↦ t ^ (0 : ℝ)) (hB.auxOperatorG a) = ContinuousLinearMap.id ℝ X := by
    rw [hB.cfc_rpow_auxOperatorG ha le_rfl, mul_zero, hB.invPow_zero]
  dsimp only [qualTerm, qualOp]; rw [sub_zero, Real.rpow_one, ContinuousLinearMap.comp_apply, hid,
    ContinuousLinearMap.id_apply, auxElement_sub_xdag_eq hB a hα, norm_neg, norm_smul,
    Real.norm_of_nonneg hα.le]
private lemma scaleNorm_neg_auxElement_sub_xdag_eq (hB : IsHilbertScaleGenerator B) {a α : ℝ}
    (ha : 0 < a) (hα : 0 < α) : hB.scaleNorm (-a) (hB.auxElement a α xdag xbar - xdag) =
      α ^ (a / (2 * a + 2)) * qualTerm hB a (a / (2 * a + 2)) α (xdag - xbar) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  set θ := a / (2 * a + 2)
  have hcfc : cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) = hB.invPow a := by
    rw [hB.cfc_rpow_auxOperatorG ha (div_nonneg ha.le h2a2.le), mul_div_cancel₀ a h2a2.ne']
  dsimp only [qualTerm, qualOp]; rw [hB.scaleNorm_neg_of_pos ha, auxElement_sub_xdag_eq hB a hα,
    map_neg, map_smul, norm_neg, norm_smul, Real.norm_of_nonneg hα.le,
    ContinuousLinearMap.comp_apply, ← hcfc]
  conv_lhs => lhs; rw [show α = α ^ θ * α ^ (1 - θ) by
    rw [← Real.rpow_add hα, add_sub_cancel, Real.rpow_one]]
  ring
private lemma sqrt_mul_norm_apply_auxElement_sub_xbar_eq (hB : IsHilbertScaleGenerator B) {a α : ℝ}
    (ha : 0 < a) (hα : 0 < α) : Real.sqrt α * ‖B ⟨hB.auxElement a α xdag xbar - xbar,
      hB.auxElement_sub_xbar_mem_domain ha α xdag xbar⟩‖ =
      α ^ (a / (2 * a + 2)) * qualTerm hB a ((2 * a + 1) / (2 * a + 2)) α (xdag - xbar) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  set θ := (2 * a + 1) / (2 * a + 2)
  have hcfc : cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) = hB.invPow (2 * a + 1) := by
    rw [hB.cfc_rpow_auxOperatorG ha (by positivity), mul_div_cancel₀ (2 * a + 1) h2a2.ne']
  dsimp only [qualTerm, qualOp]; rw [hB.apply_auxElement_sub_xbar ha α xdag xbar,
    ContinuousLinearMap.comp_apply, ← hcfc, show Real.sqrt α = α ^ (a / (2 * a + 2)) * α ^ (1 - θ)
      by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα]; congr 1; dsimp only [θ]; field_simp; ring,
    mul_assoc]

/-- Qualification bound on `G ^ θ (G + α I)⁻¹ (x† - x̄)` for `0 ≤ θ ≤ (2a + 1) / (2a + 2)`. -/
theorem IsHilbertScaleGenerator.rpow_auxOperatorG_auxResolvent_bound
    (hB : IsHilbertScaleGenerator B) {a θ : ℝ} (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2))) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ (2 * a + 1) / (2 * a + 2)) (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) :
    ∃ C > 0, ∀ {α : ℝ}, 0 < α → α ^ (1 - θ) *
      ‖cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) (hB.auxResolvent a α (xdag - xbar))‖ ≤
      C * ψ α := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    qualification_rpow_mul_bound ha hψ hsub hθ0 hθ1 (norm_nonneg (hB.auxOperatorG a))
  refine ⟨C₀ * (‖w‖ + 1), by positivity, fun {α} hα ↦ ?_⟩
  have hcomp : qualOp hB a θ α ∘L hB.spectralIndexOp a ψ =
      cfc (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹ * extZero ψ t) (hB.auxOperatorG a) := by
    rw [qualOp_eq_cfc hB a hθ0 hα, ← ContinuousLinearMap.mul_def, hB.spectralIndexOp_def,
      ← cfc_mul (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹) (extZero ψ) (hB.auxOperatorG a)
        ((Real.continuous_rpow_const hθ0).continuousOn.mul
          (continuousOn_inv_add_spectrum_G hB a hα)) hψ.continuous_extZero.continuousOn]
  have hα_pow : 0 < α ^ (1 - θ) := Real.rpow_pos_of_pos hα (1 - θ)
  have hop_le := opNorm_cfc_auxOperatorG_le hB a (fun t ↦ t ^ θ * (t + α)⁻¹ * extZero ψ t)
    (mul_nonneg (inv_nonneg.mpr hα_pow.le) (mul_nonneg hC₀_pos.le (hψ.nonneg hα)))
    (fun t ht ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1 θ)
      (inv_nonneg.mpr (by linarith [ht.1]))) (hψ.extZero_nonneg t))
    (fun t ht ↦ (le_inv_mul_iff₀ hα_pow).mpr (hC₀ α hα t ht))
  change α ^ (1 - θ) * ‖qualOp hB a θ α (xdag - xbar)‖ ≤ _
  rw [hsrc, ← ContinuousLinearMap.comp_apply, hcomp]
  have hw_le := (mul_le_mul_of_nonneg_left
    ((cfc (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹ * extZero ψ t) (hB.auxOperatorG a)).le_opNorm w)
    hα_pow.le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop_le (norm_nonneg w)) hα_pow.le)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hα_pow.ne', one_mul] at hw_le
  nlinarith [hC₀_pos, hψ.nonneg hα]

/-- Ambient `X`-norm approximation bound `‖x̂_α - x†‖ ≤ C₀ * ψ(α)` (`θ = 0`) for `x̂_α`. -/
theorem IsHilbertScaleGenerator.norm_auxElement_sub_xdag_bound (hB : IsHilbertScaleGenerator B)
    {a : ℝ} (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) :
    ∃ C₀ > 0, ∀ {α : ℝ}, 0 < α → ‖hB.auxElement a α xdag xbar - xdag‖ ≤ C₀ * ψ α := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    hB.rpow_auxOperatorG_auxResolvent_bound ha hψ hsub le_rfl (by positivity) hsrc
  exact ⟨C₀, hC₀_pos, fun {α} hα ↦ (norm_auxElement_sub_xdag_eq hB ha hα).trans_le (hC₀ hα)⟩

/-- Weak Hilbert-scale bound `‖x̂_α - x†‖_{-a} ≤ C₁ * α ^ (a / (2a + 2)) * ψ(α)`. -/
theorem IsHilbertScaleGenerator.scaleNorm_neg_auxElement_sub_xdag_bound
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) : ∃ C₁ > 0, ∀ {α : ℝ}, 0 < α →
      hB.scaleNorm (-a) (hB.auxElement a α xdag xbar - xdag) ≤
        C₁ * α ^ (a / (2 * a + 2)) * ψ α := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hB.rpow_auxOperatorG_auxResolvent_bound ha hψ hsub
    (div_nonneg ha.le h2a2.le) (div_le_div_of_nonneg_right (by linarith) h2a2.le) hsrc
  exact ⟨C₁, hC₁_pos, fun {α} hα ↦ (scaleNorm_neg_auxElement_sub_xdag_eq hB ha hα).trans_le
    ((mul_le_mul_of_nonneg_left (hC₁ hα) (Real.rpow_nonneg hα.le _)).trans_eq (by ring))⟩

/-- Penalty bound `√α * ‖B(x̂_α - x̄)‖ ≤ C₂ * α ^ (a / (2a + 2)) * ψ(α)`. -/
theorem IsHilbertScaleGenerator.sqrt_mul_norm_apply_auxElement_sub_xbar_bound
    (hB : IsHilbertScaleGenerator B) {a : ℝ} (ha : 0 < a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) :
    ∃ C₂ > 0, ∀ {α : ℝ}, 0 < α → Real.sqrt α * ‖B ⟨hB.auxElement a α xdag xbar - xbar,
      hB.auxElement_sub_xbar_mem_domain ha α xdag xbar⟩‖ ≤ C₂ * α ^ (a / (2 * a + 2)) * ψ α := by
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    hB.rpow_auxOperatorG_auxResolvent_bound ha hψ hsub (by positivity) le_rfl hsrc
  exact ⟨C₂, hC₂_pos, fun {α} hα ↦ (sqrt_mul_norm_apply_auxElement_sub_xbar_eq hB ha hα).trans_le
    ((mul_le_mul_of_nonneg_left (hC₂ hα) (Real.rpow_nonneg hα.le _)).trans_eq (by ring))⟩

private lemma rpow_mul_norm_le_of_scaleNorm_and_sqrt_apply_le (hB : IsHilbertScaleGenerator B)
    {a α S : ℝ} (ha : 0 < a) (hα : 0 < α) (d : B.domain) (hscale : hB.scaleNorm (-a) (d : X) ≤ S)
    (hpen : Real.sqrt α * ‖B d‖ ≤ S) : α ^ (a / (2 * a + 2)) * ‖(d : X)‖ ≤ S := by
  have hS : 0 ≤ S := (hB.scaleNorm_nonneg (-a) (d : X)).trans hscale
  have hw : 1 / (a + 1) + a / (a + 1) = 1 := by field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left (hB.norm_le_scaleNorm_neg_rpow_mul_norm_apply_rpow ha d)
    (Real.rpow_nonneg (Real.sqrt_nonneg α) (a / (a + 1)))
  rw [show (Real.sqrt α) ^ (a / (a + 1)) *
      ((hB.scaleNorm (-a) (d : X)) ^ (1 / (a + 1)) * ‖B d‖ ^ (a / (a + 1))) =
      (hB.scaleNorm (-a) (d : X)) ^ (1 / (a + 1)) * (Real.sqrt α * ‖B d‖) ^ (a / (a + 1)) by
        rw [Real.mul_rpow (Real.sqrt_nonneg α) (norm_nonneg _)]; ring,
    show (Real.sqrt α) ^ (a / (a + 1)) = α ^ (a / (2 * a + 2)) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hα.le]; congr 1; field_simp] at h1
  refine h1.trans ((mul_le_mul ?_ (Real.rpow_le_rpow (by positivity) hpen (by positivity))
    (by positivity) (Real.rpow_nonneg hS (1 / (a + 1)))).trans_eq ?_)
  · exact Real.rpow_le_rpow (hB.scaleNorm_nonneg (-a) _) hscale (by positivity)
  · rw [← Real.rpow_add' hS (by rw [hw]; exact one_ne_zero), hw, Real.rpow_one]
private lemma tikhonov_minimizer_comparison_bound (hB : IsHilbertScaleGenerator B)
    {xad xref : X} {yd : Y} {a c_a C_a α δ : ℝ} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a)
    (hxbar_B : xbar ∈ B.domain) (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hα : 0 < α) (hδ : 0 ≤ δ) (hyd : ‖F xdag - yd‖ ≤ δ)
    (hmin : IsTikhonovMinimizer B DF F xbar yd α xad)
    (hxref_DF : xref ∈ DF) (hxref_sub : xref - xbar ∈ B.domain) :
    ‖xad - xdag‖ ≤ ‖xref - xdag‖ + (biasK1 c_a C_a * hB.scaleNorm (-a) (xref - xdag) +
      biasL1 c_a * (Real.sqrt α * ‖B ⟨xref - xbar, hxref_sub⟩‖)) / α ^ (a / (2 * a + 2)) +
      δ / oversmoothingLambda c_a a α := by
  have hC_a_pos : 0 < C_a := hc_a.trans_le hC_a
  set hxad_sub := hmin.sub_mem_domain; set E_a := hB.scaleNorm (-a) (xref - xdag)
  have hE_a : 0 ≤ E_a := hB.scaleNorm_nonneg (-a) (xref - xdag)
  set E_1 := Real.sqrt α * ‖B ⟨xref - xbar, hxref_sub⟩‖; have hE_1 : 0 ≤ E_1 := by positivity
  set R := C_a * E_a + E_1 + δ; have hR : 0 ≤ R := by positivity
  have htik_xad : tikhonovValue B F xbar yd α xad hxad_sub ≤ R ^ 2 := by
    refine (hmin.le hxref_DF hxref_sub).trans ?_
    rw [tikhonovValue_def, show α * ‖B ⟨xref - xbar, hxref_sub⟩‖ ^ 2 = E_1 ^ 2 by
      dsimp only [E_1]; rw [mul_pow, Real.sq_sqrt hα.le]]
    have hmis := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le_norm_sub_add_norm_sub (F xref) (F xdag) yd).trans (add_le_add (hF.upper_le
        hxref_DF (by simpa only [sub_add_cancel] using B.domain.add_mem hxref_sub hxbar_B)) hyd)) 2
    dsimp only [R]; nlinarith [mul_nonneg (add_nonneg (mul_nonneg hC_a_pos.le hE_a) hδ) hE_1]
  rw [tikhonovValue_def] at htik_xad
  have hF_xad_yd : ‖F xad - yd‖ ≤ R := (sq_le_sq₀ (norm_nonneg _) hR).mp
    (by linarith [mul_nonneg hα.le (sq_nonneg ‖B ⟨xad - xbar, hxad_sub⟩‖)])
  have hpen_xad : Real.sqrt α * ‖B ⟨xad - xbar, hxad_sub⟩‖ ≤ R := (sq_le_sq₀ (by positivity) hR).mp
    (by rw [mul_pow, Real.sq_sqrt hα.le]; linarith [sq_nonneg ‖F xad - yd‖])
  have hd : xad - xref ∈ B.domain := by
    simpa only [sub_sub_sub_cancel_right] using B.domain.sub_mem hxad_sub hxref_sub
  set B_bias := biasK1 c_a C_a * E_a + biasL1 c_a * E_1; set S := B_bias + oversmoothingK2 c_a * δ
  have hscale_d : hB.scaleNorm (-a) (xad - xref) ≤ S := by
    have hlow := (hF.lower_le hmin.mem_DF (hmin.mem_domain hxbar_B)).trans
      ((norm_sub_le_norm_sub_add_norm_sub (F xad) yd (F xdag)).trans
        (add_le_add hF_xad_yd (by rw [norm_sub_rev]; exact hyd : ‖yd - F xdag‖ ≤ δ)))
    have hscale_xad : hB.scaleNorm (-a) (xad - xdag) ≤
        (C_a / c_a) * E_a + (1 / c_a) * E_1 + (2 / c_a) * δ := by
      rw [show (C_a / c_a) * E_a + (1 / c_a) * E_1 + (2 / c_a) * δ =
        (C_a * E_a + E_1 + 2 * δ) / c_a by ring, le_div_iff₀ hc_a]; dsimp only [R] at hlow; linarith
    have htri_s : hB.scaleNorm (-a) (xad - xref) ≤ hB.scaleNorm (-a) (xad - xdag) + E_a := by
      rw [show E_a = hB.scaleNorm (-a) (xdag - xref) by
          dsimp only [E_a]; rw [hB.scaleNorm_neg_of_pos ha, hB.scaleNorm_neg_of_pos ha,
            show xdag - xref = -(xref - xdag) by abel, map_neg, norm_neg],
        show xad - xref = (xad - xdag) + (xdag - xref) by abel]
      exact hB.scaleNorm_add_le_of_nonpos (neg_nonpos.mpr ha.le) _ _
    dsimp only [S, B_bias, biasK1, biasL1]
    nlinarith [le_max_left (C_a / c_a + 1) C_a, le_max_left (1 / c_a) 2,
      two_div_le_oversmoothingK2 c_a, hE_a, hE_1, hδ]
  have hpen_d : Real.sqrt α * ‖B ⟨xad - xref, hd⟩‖ ≤ S := by
    rw [show (⟨xad - xref, hd⟩ : B.domain) = ⟨xad - xbar, hxad_sub⟩ - ⟨xref - xbar, hxref_sub⟩ by
      ext; simp, B.map_sub]
    have h1 := mul_le_mul_of_nonneg_left
      (norm_sub_le (B ⟨xad - xbar, hxad_sub⟩) (B ⟨xref - xbar, hxref_sub⟩)) (Real.sqrt_nonneg α)
    dsimp only [S, B_bias, R, E_1, biasK1, biasL1] at h1 hpen_xad ⊢
    nlinarith [le_max_right (C_a / c_a + 1) C_a, le_max_right (1 / c_a) 2,
      one_le_oversmoothingK2 c_a, hE_a, hE_1, hδ]
  have hnorm_d :
      ‖xad - xref‖ ≤ B_bias / α ^ (a / (2 * a + 2)) + δ / oversmoothingLambda c_a a α := by
    rw [oversmoothingLambda_def, noiseLambda_def, div_div_eq_mul_div, ← add_div,
      mul_comm δ (oversmoothingK2 c_a), le_div_iff₀ (Real.rpow_pos_of_pos hα _), mul_comm]
    exact rpow_mul_norm_le_of_scaleNorm_and_sqrt_apply_le hB ha hα ⟨xad - xref, hd⟩ hscale_d hpen_d
  linarith [norm_sub_le_norm_sub_add_norm_sub xad xref xdag]
private noncomputable def smallAlphaBias (hB : IsHilbertScaleGenerator B) (a c_a C_a : ℝ) (z : X)
    (α : ℝ) : ℝ :=
  qualTerm hB a 0 α z + biasK1 c_a C_a * qualTerm hB a (a / (2 * a + 2)) α z +
    biasL1 c_a * qualTerm hB a ((2 * a + 1) / (2 * a + 2)) α z
private lemma exists_tikhonov_deterministic_bias_bound (hB : IsHilbertScaleGenerator B)
    {a c_a C_a : ℝ} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF)
    (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a) :
    ∃ α₁ > 0, ∃ M_large ≥ 0, ∀ {α δ : ℝ} {yd : Y} {xad : X},
      0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α xad →
        ‖xad - xdag‖ ≤ (if α ≤ α₁ then smallAlphaBias hB a c_a C_a (xdag - xbar) α else M_large) +
          δ / oversmoothingLambda c_a a α := by
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hB.eventually_auxElement_mem_of_mem_interior ha.le hxdag xbar)
  have hα₁_pos : 0 < r / 2 := half_pos hr_pos; have hKa := biasK1_pos hc_a hC_a
  refine ⟨r / 2, hα₁_pos, ‖xbar - xdag‖ +
    (biasK1 c_a C_a * hB.scaleNorm (-a) (xbar - xdag)) / (r / 2) ^ (a / (2 * a + 2)),
    add_nonneg (norm_nonneg _) (div_nonneg (mul_nonneg hKa.le (hB.scaleNorm_nonneg (-a) _))
      (Real.rpow_pos_of_pos hα₁_pos _).le), fun {α δ yd xad} hα hδ hyd hmin ↦ ?_⟩
  rcases le_or_gt α (r / 2) with hle | hgt
  · simp only [hle, ↓reduceIte]
    have hxhat_DF : hB.auxElement a α xdag xbar ∈ DF := hr ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα]; linarith, hα⟩
    have hcomp := tikhonov_minimizer_comparison_bound hB ha hc_a hC_a hxbar_B hF hα hδ hyd hmin
      hxhat_DF (hB.auxElement_sub_xbar_mem_domain ha α xdag xbar)
    rw [norm_auxElement_sub_xdag_eq hB ha hα, scaleNorm_neg_auxElement_sub_xdag_eq hB ha hα,
      sqrt_mul_norm_apply_auxElement_sub_xbar_eq hB ha hα] at hcomp
    set κ := a / (2 * a + 2)
    rw [show biasK1 c_a C_a * (α ^ κ * qualTerm hB a κ α (xdag - xbar)) +
        biasL1 c_a * (α ^ κ * qualTerm hB a ((2 * a + 1) / (2 * a + 2)) α (xdag - xbar)) =
      (biasK1 c_a C_a * qualTerm hB a κ α (xdag - xbar) +
        biasL1 c_a * qualTerm hB a ((2 * a + 1) / (2 * a + 2)) α (xdag - xbar)) * α ^ κ by ring,
      mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hα κ).ne'] at hcomp
    dsimp only [smallAlphaBias]; linarith
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hsub0 : xbar - xbar ∈ B.domain := by rw [sub_self]; exact B.domain.zero_mem
    have hcomp := tikhonov_minimizer_comparison_bound hB ha hc_a hC_a hxbar_B hF hα hδ hyd hmin
      hxbar_DF hsub0
    rw [show ‖B ⟨xbar - xbar, hsub0⟩‖ = 0 by
      rw [show (⟨xbar - xbar, hsub0⟩ : B.domain) = 0 by ext; simp, B.map_zero, norm_zero],
      mul_zero, mul_zero, add_zero] at hcomp
    linarith [div_le_div_of_nonneg_left (mul_nonneg hKa.le (hB.scaleNorm_nonneg (-a) (xbar - xdag)))
      (Real.rpow_pos_of_pos hα₁_pos (a / (2 * a + 2)))
      (Real.rpow_le_rpow hα₁_pos.le hgt.le (div_nonneg ha.le (by positivity)))]

/-- General oversmoothing Tikhonov error decomposition under `x† - x̄ = ψ(G) w` and sub-linear
`ψ ^ (2a + 2)`. -/
theorem tikhonov_oversmoothing_error_estimate (hB : IsHilbertScaleGenerator B) {a c_a C_a : ℝ}
    (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF)
    (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a) (hψ : IsIndexFunction ψ)
    (hsub : IsSublinearIndexFunction (fun t ↦ (ψ t) ^ (2 * a + 2)))
    (hsrc : xdag - xbar = hB.spectralIndexOp a ψ w) :
    ∃ c₁ > 0, ∀ {α δ : ℝ} {yd : Y} {xad : X},
      0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α xad →
        ‖xad - xdag‖ ≤ c₁ * ψ α + δ / oversmoothingLambda c_a a α := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  obtain ⟨α₁, hα₁_pos, M_large, _, hdet⟩ :=
    exists_tikhonov_deterministic_bias_bound hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    hB.rpow_auxOperatorG_auxResolvent_bound ha hψ hsub le_rfl (by positivity) hsrc
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hB.rpow_auxOperatorG_auxResolvent_bound ha hψ hsub
    (div_nonneg ha.le h2a2.le) (div_le_div_of_nonneg_right (by linarith) h2a2.le) hsrc
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    hB.rpow_auxOperatorG_auxResolvent_bound ha hψ hsub (by positivity) le_rfl hsrc
  have hKa := biasK1_pos hc_a hC_a; have hLa := biasL1_pos c_a
  set c_s := C₀ + biasK1 c_a C_a * C₁ + biasL1 c_a * C₂; set c₁ := max c_s ((M_large + 1) / ψ α₁)
  have hc₁_pos : 0 < c₁ := (by positivity : 0 < c_s).trans_le (le_max_left _ _)
  refine ⟨c₁, hc₁_pos, fun {α δ yd xad} hα hδ hyd hmin ↦ ?_⟩
  have herr := hdet hα hδ hyd hmin
  rcases le_or_gt α α₁ with hle | hgt
  · simp only [hle, ↓reduceIte] at herr
    linarith [show smallAlphaBias hB a c_a C_a (xdag - xbar) α ≤ c₁ * ψ α from
      ((add_le_add (add_le_add (hC₀ hα) (mul_le_mul_of_nonneg_left (hC₁ hα) hKa.le))
        (mul_le_mul_of_nonneg_left (hC₂ hα) hLa.le)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _ : c_s ≤ c₁) (hψ.nonneg hα))]
  · simp only [not_le.mpr hgt, ↓reduceIte] at herr; have hψ₁ : 0 < ψ α₁ := hψ.pos hα₁_pos
    linarith [(show M_large ≤ ((M_large + 1) / ψ α₁) * ψ α₁ by
      rw [div_mul_cancel₀ _ hψ₁.ne']; linarith).trans
      (mul_le_mul (le_max_right _ _) (hψ.monotoneOn hα₁_pos hα hgt.le) hψ₁.le hc₁_pos.le)]

/-- Oversmoothing error decomposition under Hölder smoothness `x† - x̄ ∈ X_p` (`0 < p ≤ 1`). -/
theorem tikhonov_oversmoothing_holder_error_estimate (hB : IsHilbertScaleGenerator B)
    {a c_a C_a p : ℝ} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) :
    ∃ c₁ > 0, ∀ {α δ : ℝ} {yd : Y} {xad : X},
      0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α xad →
        ‖xad - xdag‖ ≤ c₁ * α ^ (p / (2 * a + 2)) + δ / oversmoothingLambda c_a a α := by
  rw [hB.scaleSubmodule_of_pos hp0] at hsrc; obtain ⟨w₀, hw⟩ := hsrc
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := tikhonov_oversmoothing_error_estimate hB ha hc_a hC_a hxdag hxbar_DF
    hxbar_B hF (isIndexFunction_powerIndex (div_pos hp0 (by positivity)))
    (isSublinearIndexFunction_powerIndex_oversmoothing ha hp0 hp1)
    (by rw [hB.spectralIndexOp_powerIndex ha hp0]; exact hw.symm)
  exact ⟨c₁, hc₁_pos, fun {α δ yd xad} hα hδ hyd hmin ↦ by
    simpa only [powerIndex_of_pos _ hα] using hc₁ hα hδ hyd hmin⟩

/-- Exact balancing identity at `α_* = δ ^ ((2a + 2) / (a + p))` for `p > 0` and `a > 0`. -/
theorem apriori_holder_sum_eq (c_a : ℝ) {a p δ : ℝ} (ha : 0 < a) (hp : 0 < p) (hδ : 0 < δ) :
    powerIndex (p / (2 * a + 2)) (δ ^ ((2 * a + 2) / (a + p))) +
      δ / oversmoothingLambda c_a a (δ ^ ((2 * a + 2) / (a + p))) =
      (1 + oversmoothingK2 c_a) * δ ^ (p / (a + p)) := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  have hap : 0 < a + p := add_pos ha hp
  set αStar := δ ^ ((2 * a + 2) / (a + p)); have hα_pos : 0 < αStar := Real.rpow_pos_of_pos hδ _
  have h1 : powerIndex (p / (2 * a + 2)) αStar = δ ^ (p / (a + p)) := by
    rw [powerIndex_of_pos _ hα_pos, ← Real.rpow_mul hδ.le]; congr 1; field_simp
  have h2 : δ / oversmoothingLambda c_a a αStar = oversmoothingK2 c_a * δ ^ (p / (a + p)) := by
    rw [div_oversmoothingLambda_eq c_a a δ hα_pos, ← Real.rpow_mul hδ.le,
      show ((2 * a + 2) / (a + p)) * -(a / (2 * a + 2)) = -(a / (a + p)) by field_simp, mul_assoc]
    congr 1; conv_lhs => lhs; rw [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ]; congr 1; field_simp; ring
  rw [h1, h2]; ring

/-- Uniform Hölder rate `‖xad - x†‖ ≤ C * δ ^ (p / (a + p))` at `α_* = δ ^ ((2a + 2) / (a + p))`. -/
theorem tikhonov_apriori_holder_rate (hB : IsHilbertScaleGenerator B) {a c_a C_a p : ℝ}
    (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) :
    ∃ C > 0, ∀ {δ : ℝ} {yd : Y} {xad : X}, 0 < δ → ‖F xdag - yd‖ ≤ δ →
      IsTikhonovMinimizer B DF F xbar yd (δ ^ ((2 * a + 2) / (a + p))) xad →
      ‖xad - xdag‖ ≤ C * δ ^ (p / (a + p)) := by
  obtain ⟨c₁, _, hc₁⟩ := tikhonov_oversmoothing_holder_error_estimate hB ha hc_a hC_a hp0 hp1
    hxdag hxbar_DF hxbar_B hF hsrc
  refine ⟨max c₁ 1 * (1 + oversmoothingK2 c_a),
    mul_pos (zero_lt_one.trans_le (le_max_right c₁ 1)) (by linarith [oversmoothingK2_pos c_a]),
    fun {δ yd xad} hδ hyd hmin ↦ ?_⟩
  set αStar := δ ^ ((2 * a + 2) / (a + p)); have hα_pos : 0 < αStar := Real.rpow_pos_of_pos hδ _
  have h1 : 0 ≤ powerIndex (p / (2 * a + 2)) αStar := by rw [powerIndex_of_pos _ hα_pos]; positivity
  have h2 := div_nonneg hδ.le (oversmoothingLambda_pos c_a a hα_pos).le
  have hb : ‖xad - xdag‖ ≤
      c₁ * powerIndex (p / (2 * a + 2)) αStar + δ / oversmoothingLambda c_a a αStar := by
    rw [powerIndex_of_pos _ hα_pos]; exact hc₁ hα_pos hδ.le hyd hmin
  have hM : ‖xad - xdag‖ ≤
      max c₁ 1 * (powerIndex (p / (2 * a + 2)) αStar + δ / oversmoothingLambda c_a a αStar) := by
    nlinarith [le_max_left c₁ 1, le_max_right c₁ 1]
  rwa [apriori_holder_sum_eq c_a ha hp0 hδ, ← mul_assoc] at hM

/-- Asymptotic Hölder rate `‖x_{α_*}^δ - x†‖ = O(δ ^ (p / (a + p)))` as `δ → 0⁺` for `0 < p ≤ 1`. -/
theorem tikhonov_apriori_holder_isBigO (hB : IsHilbertScaleGenerator B) {a c_a C_a p : ℝ}
    {yd : ℝ → Y} {xad : ℝ → X} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hsrc : xdag - xbar ∈ hB.scaleSubmodule p) (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ)
    (hmin : ∀ᶠ δ in 𝓝[>] 0,
      IsTikhonovMinimizer B DF F xbar (yd δ) (δ ^ ((2 * a + 2) / (a + p))) (xad δ)) :
    (fun δ ↦ ‖xad δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ δ ^ (p / (a + p))) := by
  obtain ⟨C, _, hC⟩ :=
    tikhonov_apriori_holder_rate hB ha hc_a hC_a hp0 hp1 hxdag hxbar_DF hxbar_B hF hsrc
  refine IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin, hyd, hmin] with δ (hpos : 0 < δ) hyd_δ hmin_δ
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  exact hC hpos hyd_δ hmin_δ

/-- Oversmoothing error decomposition under `x† - x̄ = (logIndex K μ)(G) w` (`K > 0`, `μ > 0`). -/
theorem tikhonov_oversmoothing_log_error_estimate (hB : IsHilbertScaleGenerator B)
    {a c_a C_a K μ : ℝ} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hK : 0 < K) (hμ : 0 < μ)
    (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w) :
    ∃ c₁ > 0, ∀ {α δ : ℝ} {yd : Y} {xad : X},
      0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α xad →
        ‖xad - xdag‖ ≤ c₁ * logIndex K μ α + δ / oversmoothingLambda c_a a α :=
  tikhonov_oversmoothing_error_estimate hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
    (isIndexFunction_logIndex hK hμ) (isSublinearIndexFunction_logIndex_rpow ha hK hμ) hsrc

/-- At `α_* = δ`, `logIndex K μ δ + δ / oversmoothingLambda c_a a δ = O((log(1 / δ)) ^ (-μ))`. -/
theorem apriori_log_sum_isBigO (c_a : ℝ) {a K μ : ℝ} (ha : 0 < a) (hK : 0 < K) (hμ : 0 < μ) :
    (fun δ ↦ logIndex K μ δ + δ / oversmoothingLambda c_a a δ) =O[𝓝[>] 0]
      (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) := by
  set β := (a + 2) / (2 * a + 2); set s := β / μ; have hs_pos : 0 < s := div_pos (by positivity) hμ
  refine IsBigO.of_bound (K + oversmoothingK2 c_a * (s⁻¹) ^ μ) ?_
  filter_upwards [Ioc_mem_nhdsGT (Real.exp_pos (-1))] with δ hδ
  have hδ_pos : 0 < δ := hδ.1; have ht_pos : 0 < 1 / δ := div_pos zero_lt_one hδ_pos
  have hlog_pos := Real.log_pos ((one_lt_div hδ_pos).mpr
    (hδ.2.trans_lt (by simp : Real.exp (-1) < 1)))
  have hlog_le : Real.log (1 / δ) ≤ s⁻¹ * (1 / δ) ^ s := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos s)
    rw [Real.log_rpow ht_pos s] at h1; rw [← div_eq_inv_mul, le_div_iff₀' hs_pos]; linarith
  have hpow_le : (Real.log (1 / δ)) ^ μ ≤ (s⁻¹) ^ μ * δ ^ (-β) :=
    (Real.rpow_le_rpow hlog_pos.le hlog_le hμ.le).trans_eq <| by
      rw [Real.mul_rpow (inv_nonneg.mpr hs_pos.le) (Real.rpow_nonneg ht_pos.le s),
        ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ β hμ.ne', one_div, Real.inv_rpow hδ_pos.le,
        Real.rpow_neg hδ_pos.le]
  have hδβ_le : δ ^ β ≤ (s⁻¹) ^ μ * (Real.log (1 / δ)) ^ (-μ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg (Real.rpow_nonneg hδ_pos.le β) (Real.rpow_nonneg hlog_pos.le (-μ)))
    rwa [show δ ^ β * (Real.log (1 / δ)) ^ (-μ) * (Real.log (1 / δ)) ^ μ = δ ^ β by
        rw [mul_assoc, ← Real.rpow_add hlog_pos, neg_add_cancel, Real.rpow_zero, mul_one],
      show δ ^ β * (Real.log (1 / δ)) ^ (-μ) * ((s⁻¹) ^ μ * δ ^ (-β)) =
          (s⁻¹) ^ μ * (Real.log (1 / δ)) ^ (-μ) by
        rw [show δ ^ β * (Real.log (1 / δ)) ^ (-μ) * ((s⁻¹) ^ μ * δ ^ (-β)) =
          (δ ^ β * δ ^ (-β)) * ((s⁻¹) ^ μ * (Real.log (1 / δ)) ^ (-μ)) by ring,
          ← Real.rpow_add hδ_pos, add_neg_cancel, Real.rpow_zero, one_mul]] at hmul
  have hnoise_eq : δ / oversmoothingLambda c_a a δ = oversmoothingK2 c_a * δ ^ β := by
    rw [div_oversmoothingLambda_eq c_a a δ hδ_pos, mul_assoc]; congr 1
    conv_lhs => lhs; rw [← Real.rpow_one δ]
    rw [← Real.rpow_add hδ_pos]; congr 1; dsimp only [β]; field_simp; ring
  rw [Real.norm_of_nonneg (add_nonneg ((isIndexFunction_logIndex hK hμ).nonneg hδ_pos)
    (div_nonneg hδ_pos.le (oversmoothingLambda_pos c_a a hδ_pos).le)),
    Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _), logIndex_of_mem_Ioc K μ hδ, hnoise_eq]
  nlinarith [oversmoothingK2_pos c_a]

/-- Asymptotic logarithmic rate `‖x_δ^δ - x†‖ = O((log(1 / δ)) ^ (-μ))` as `δ → 0⁺` at `α_* = δ`. -/
theorem tikhonov_apriori_log_isBigO (hB : IsHilbertScaleGenerator B) {a c_a C_a K μ : ℝ}
    {yd : ℝ → Y} {xad : ℝ → X} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hK : 0 < K)
    (hμ : 0 < μ) (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (logIndex K μ) w)
    (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ)
    (hmin : ∀ᶠ δ in 𝓝[>] 0, IsTikhonovMinimizer B DF F xbar (yd δ) δ (xad δ)) :
    (fun δ ↦ ‖xad δ - xdag‖) =O[𝓝[>] 0] (fun δ ↦ (Real.log (1 / δ)) ^ (-μ)) := by
  obtain ⟨c₁, _, hc₁⟩ :=
    tikhonov_oversmoothing_log_error_estimate hB ha hc_a hC_a hK hμ hxdag hxbar_DF hxbar_B hF hsrc
  refine (IsBigO.of_bound (max c₁ 1) ?_).trans (apriori_log_sum_isBigO c_a ha hK hμ)
  filter_upwards [self_mem_nhdsWithin, hyd, hmin] with δ (hpos : 0 < δ) hyd_δ hmin_δ
  have h1 := (isIndexFunction_logIndex hK hμ).nonneg hpos
  have h2 := div_nonneg hpos.le (oversmoothingLambda_pos c_a a hpos).le
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (add_nonneg h1 h2)]
  nlinarith [hc₁ hpos hpos.le hyd_δ hmin_δ, le_max_left c₁ 1, le_max_right c₁ 1]

/-- Concave source-profile reduction with `ψ = φ ^ (1 / (2a + 2))` for concave `φ` on `(0, ∞)`. -/
theorem tikhonov_oversmoothing_concave_source_error_estimate (hB : IsHilbertScaleGenerator B)
    {a c_a C_a : ℝ} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF)
    (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a) (hφ : IsIndexFunction φ)
    (hconc : ConcaveOn ℝ (Ioi 0) φ)
    (hsrc : xdag - xbar = hB.spectralIndexOp a (fun t ↦ (φ t) ^ (1 / (2 * a + 2))) v) :
    ∃ c₁ > 0, ∀ {α δ : ℝ} {yd : Y} {xad : X},
      0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α xad →
        ‖xad - xdag‖ ≤ c₁ * (φ α) ^ (1 / (2 * a + 2)) + δ / oversmoothingLambda c_a a α := by
  have h2a2 : 0 < 2 * a + 2 := by positivity
  exact tikhonov_oversmoothing_error_estimate hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
    (hφ.rpow (by positivity))
    ((IsSublinearIndexFunction.of_concaveOn hφ hconc).congr fun t ht ↦ by
      rw [← Real.rpow_mul (hφ.nonneg ht), one_div_mul_cancel h2a2.ne', Real.rpow_one]) hsrc

/-- Contraction bound `α ^ (1 - θ) * ‖G ^ θ (G + α I)⁻¹ z‖ ≤ ‖z‖` for `θ ∈ [0, 1]` and `α > 0`. -/
theorem IsHilbertScaleGenerator.rpow_auxOperatorG_auxResolvent_le_norm
    (hB : IsHilbertScaleGenerator B) (a : ℝ) {θ α : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hα : 0 < α)
    (z : X) :
    α ^ (1 - θ) * ‖cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) (hB.auxResolvent a α z)‖ ≤ ‖z‖ := by
  have hα_pow : 0 < α ^ (1 - θ) := Real.rpow_pos_of_pos hα (1 - θ)
  have hop_le := opNorm_cfc_auxOperatorG_le hB a (fun t ↦ t ^ θ * (t + α)⁻¹)
    (inv_nonneg.mpr hα_pow.le)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg ht.1 θ) (inv_nonneg.mpr (by linarith [ht.1])))
    fun t ht ↦ by
      have htα : 0 < t + α := by linarith [ht.1]
      rw [inv_eq_one_div (α ^ (1 - θ)), le_div_iff₀' hα_pow, ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (mul_le_mul
        (Real.rpow_le_rpow hα.le (by linarith [ht.1]) (sub_nonneg.mpr hθ1))
        (Real.rpow_le_rpow ht.1 (by linarith : t ≤ t + α) hθ0) (Real.rpow_nonneg ht.1 θ)
        (Real.rpow_nonneg htα.le _)) (inv_nonneg.mpr htα.le)).trans_eq ?_
      rw [← Real.rpow_add htα, sub_add_cancel, Real.rpow_one, mul_inv_cancel₀ htα.ne']
  change α ^ (1 - θ) * ‖qualOp hB a θ α z‖ ≤ ‖z‖; rw [qualOp_eq_cfc hB a hθ0 hα]
  have hle := (mul_le_mul_of_nonneg_left
    ((cfc (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹) (hB.auxOperatorG a)).le_opNorm z) hα_pow.le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop_le (norm_nonneg z)) hα_pow.le)
  rwa [← mul_assoc, mul_inv_cancel₀ hα_pow.ne', one_mul] at hle

/-- Convergence `α ^ (1 - θ) * ‖G ^ θ (G + α I)⁻¹ z‖ → 0` as `α → 0⁺` for `a ≥ 0`, `θ ∈ [0, 1)`. -/
theorem IsHilbertScaleGenerator.tendsto_rpow_auxOperatorG_auxResolvent_zero
    (hB : IsHilbertScaleGenerator B) {a θ : ℝ} (ha : 0 ≤ a) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (z : X) :
    Tendsto
      (fun α ↦ α ^ (1 - θ) * ‖cfc (fun t : ℝ ↦ t ^ θ) (hB.auxOperatorG a) (hB.auxResolvent a α z)‖)
      (𝓝[>] 0) (𝓝 0) := Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ by
  obtain ⟨_, ⟨u, rfl⟩, hy_dist⟩ := Metric.mem_closure_iff.mp
    ((hB.auxOperatorG_def a ▸ hB.denseRange_invPow (by positivity) : DenseRange _) z)
    (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hy_dist; set r := z - hB.auxOperatorG a u
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp (show
      Tendsto (fun α : ℝ ↦ α ^ (1 - θ) * (‖hB.auxOperatorG a‖ ^ θ * ‖u‖)) (𝓝[>] 0) (𝓝 0) by
    simpa only [zero_mul, Real.zero_rpow h1θ_pos.ne'] using
      (((Real.continuousAt_rpow_const 0 (1 - θ) (Or.inr h1θ_pos.le)).tendsto.mono_left
        nhdsWithin_le_nhds).mul_const (‖hB.auxOperatorG a‖ ^ θ * ‖u‖))) (ε / 2) (half_pos hε)
  refine ⟨η, hη_pos, fun α (hα : 0 < α) hα_dist ↦ ?_⟩
  have hα_pow : 0 < α ^ (1 - θ) := Real.rpow_pos_of_pos hα (1 - θ)
  have hGu_bound : ‖qualOp hB a θ α (hB.auxOperatorG a u)‖ ≤ ‖hB.auxOperatorG a‖ ^ θ * ‖u‖ := by
    have hcomp_Gu : qualOp hB a θ α ∘L hB.auxOperatorG a =
        cfc (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹ * t) (hB.auxOperatorG a) := by
      rw [qualOp_eq_cfc hB a hθ0 hα, ← ContinuousLinearMap.mul_def]
      conv_lhs => rhs; rw [← cfc_id' ℝ (hB.auxOperatorG a) (hB.isSelfAdjoint_auxOperatorG a)]
      rw [← cfc_mul (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹) (fun t : ℝ ↦ t) (hB.auxOperatorG a)
        ((Real.continuous_rpow_const hθ0).continuousOn.mul
          (continuousOn_inv_add_spectrum_G hB a hα)) continuousOn_id]
    have hop_Gu := opNorm_cfc_auxOperatorG_le hB a (fun t ↦ t ^ θ * (t + α)⁻¹ * t)
      (Real.rpow_nonneg (norm_nonneg (hB.auxOperatorG a)) θ)
      (fun t ht ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1 θ)
        (inv_nonneg.mpr (by linarith [ht.1]))) ht.1) fun t ht ↦ by
        rw [mul_assoc]
        have hrpow : t ^ θ ≤ ‖hB.auxOperatorG a‖ ^ θ := by
          rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos; · simp
          exact Real.rpow_le_rpow ht.1 ht.2 hθ_pos.le
        exact (mul_le_mul hrpow (by rw [inv_mul_le_iff₀ (by linarith [ht.1]), mul_one]; linarith)
          (mul_nonneg (inv_nonneg.mpr (by linarith [ht.1])) ht.1)
          (Real.rpow_nonneg (norm_nonneg _) θ)).trans_eq (mul_one _)
    rw [← ContinuousLinearMap.comp_apply, hcomp_Gu]
    exact ((cfc (fun t : ℝ ↦ t ^ θ * (t + α)⁻¹ * t) (hB.auxOperatorG a)).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hop_Gu (norm_nonneg u))
  have hr_bound : α ^ (1 - θ) * ‖qualOp hB a θ α r‖ ≤ ‖r‖ :=
    hB.rpow_auxOperatorG_auxResolvent_le_norm a hθ0 hθ1.le hα r
  have hGu_lt : α ^ (1 - θ) * (‖hB.auxOperatorG a‖ ^ θ * ‖u‖) < ε / 2 := by
    have hd := hη hα hα_dist; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  change dist (α ^ (1 - θ) * ‖qualOp hB a θ α z‖) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hmul_tri := mul_le_mul_of_nonneg_left (show ‖qualOp hB a θ α z‖ ≤
      ‖qualOp hB a θ α (hB.auxOperatorG a u)‖ + ‖qualOp hB a θ α r‖ by
    rw [show z = hB.auxOperatorG a u + r by simp [r], map_add]; exact norm_add_le _ _) hα_pow.le
  rw [mul_add] at hmul_tri
  linarith [mul_le_mul_of_nonneg_left hGu_bound hα_pow.le, (hy_dist : ‖r‖ < ε / 2)]

private lemma exists_indexFunction_ge {b : ℝ → ℝ} {M : ℝ} (hb_nonneg : ∀ t > 0, 0 ≤ b t)
    (hb_le : ∀ t > 0, b t ≤ M) (hb_lim : Tendsto b (𝓝[>] 0) (𝓝 0)) :
    ∃ φ : ℝ → ℝ, IsIndexFunction φ ∧ ∀ t > 0, b t ≤ φ t := by
  let m : ℝ → ℝ := fun s ↦ if 0 < s then sSup (b '' Ioc 0 s) + min s 1 else 0
  have hbdd (s : ℝ) : BddAbove (b '' Ioc 0 s) := ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact hb_le x hx.1⟩
  have hmem {s : ℝ} (hs : 0 < s) : b s ≤ sSup (b '' Ioc 0 s) :=
    le_csSup (hbdd s) ⟨s, ⟨hs, le_rfl⟩, rfl⟩
  have hm_pos {s : ℝ} (hs : 0 < s) : 0 < m s := by
    simp only [m, hs, ↓reduceIte]
    exact add_pos_of_nonneg_of_pos ((hb_nonneg s hs).trans (hmem hs)) (lt_min hs zero_lt_one)
  have hm_mono : Monotone m := fun x y hxy ↦ by
    by_cases hx : 0 < x
    · have hy : 0 < y := hx.trans_le hxy; simp only [m, hx, hy, ↓reduceIte]
      exact add_le_add (csSup_le_csSup (hbdd y) ⟨b x, x, ⟨hx, le_rfl⟩, rfl⟩
        (image_mono (Ioc_subset_Ioc_right hxy))) (min_le_min_right 1 hxy)
    · simp only [m, hx, ↓reduceIte]; exact if hy : 0 < y then (hm_pos hy).le else by simp [hy]
  have hm_lim : Tendsto m (𝓝[>] 0) (𝓝 0) := Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ by
    obtain ⟨r, hr0, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hb_lim (ε / 3) (by positivity)
    refine ⟨min r (ε / 3), lt_min hr0 (by positivity), fun s (hs : 0 < s) hs_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hs_dist
    have hsup : sSup (b '' Ioc 0 s) ≤ ε / 3 := csSup_le ⟨b s, s, ⟨hs, le_rfl⟩, rfl⟩ <| by
      rintro _ ⟨x, hx, rfl⟩
      have hxd := hr hx.1 (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2, min_le_left r (ε / 3)])
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb_nonneg x hx.1)] at hxd; exact hxd.le
    rw [Real.dist_eq, sub_zero, abs_of_pos (hm_pos hs)]; simp only [m, hs, ↓reduceIte]
    linarith [min_le_left s 1, min_le_right r (ε / 3)]
  let φ : ℝ → ℝ := fun t ↦ ∫ u in (1 : ℝ)..2, m (t * u)
  have hInt {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable (fun u ↦ m (t * u)) volume 1 2 :=
    (hm_mono.comp fun _ _ huv ↦ mul_le_mul_of_nonneg_left huv ht).intervalIntegrable
  have hconst (c : ℝ) : ∫ _ in (1 : ℝ)..2, c = c := by
    rw [intervalIntegral.integral_const]; norm_num
  have hm_le_φ {t : ℝ} (ht : 0 < t) : m t ≤ φ t := by
    rw [← hconst (m t)]; exact intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const (hInt ht.le) fun u hu ↦ hm_mono (by nlinarith [hu.1])
  have h2_cont : Continuous (fun t : ℝ ↦ 2 * t) := continuous_const.mul continuous_id'
  refine ⟨φ, isIndexFunction_iff.mpr ⟨fun t ht ↦ (hm_pos ht).trans_le (hm_le_φ ht), ?_,
    fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ intervalIntegral.integral_mono_on (by norm_num)
      (hInt (mem_Ioi.mp ht₁).le) (hInt (mem_Ioi.mp ht₂).le)
      fun u hu ↦ hm_mono (mul_le_mul_of_nonneg_right ht₁₂ (by linarith [hu.1])), ?_⟩,
    fun t ht ↦ (by simp only [m, ht, ↓reduceIte]; linarith [hmem ht, lt_min ht zero_lt_one] :
      b t ≤ m t).trans (hm_le_φ ht)⟩
  · let P : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, m s
    have hP : Continuous P :=
      intervalIntegral.continuous_primitive (fun a c ↦ hm_mono.intervalIntegrable) 0
    refine ((continuousOn_id.inv₀ fun _ ht ↦ (mem_Ioi.mp ht).ne').mul
      ((hP.comp h2_cont).sub hP).continuousOn).congr fun t (ht : 0 < t) ↦ ?_
    simp only [φ, P, Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.inv_apply, id_eq]
    rw [intervalIntegral.integral_comp_mul_left (f := m) ht.ne', smul_eq_mul, mul_one, mul_comm t 2]
    congr 1; linarith [intervalIntegral.integral_add_adjacent_intervals
      (hm_mono.intervalIntegrable (μ := volume) (a := 0) (b := t))
      (hm_mono.intervalIntegrable (μ := volume) (a := t) (b := 2 * t))]
  · have h2_tendsto : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using
        (h2_cont.tendsto 0).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_iff.mpr
          (Eventually.of_forall fun t (ht : 0 < t) ↦ mul_pos two_pos ht)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hm_lim.comp h2_tendsto)
      ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (hm_pos ht).le.trans (hm_le_φ ht)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]; rw [← hconst (m (2 * t))]
      exact intervalIntegral.integral_mono_on (by norm_num) (hInt ht.le)
        intervalIntegrable_const fun u hu ↦ hm_mono (by nlinarith [hu.2])

/-- Source-free oversmoothing error decomposition: without any smoothness condition on `x†`, there
exists an index function `φ` with `‖xad - x†‖ ≤ φ(α) + δ / oversmoothingLambda c_a a α`. -/
theorem exists_tikhonov_oversmoothing_index_bound (hB : IsHilbertScaleGenerator B)
    {a c_a C_a : ℝ} (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF)
    (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a) :
    ∃ φ : ℝ → ℝ, IsIndexFunction φ ∧ ∀ {α δ : ℝ} {yd : Y} {xad : X},
      0 < α → 0 ≤ δ → ‖F xdag - yd‖ ≤ δ → IsTikhonovMinimizer B DF F xbar yd α xad →
        ‖xad - xdag‖ ≤ φ α + δ / oversmoothingLambda c_a a α := by
  obtain ⟨α₁, hα₁_pos, M_large, hM_nonneg, hdet⟩ :=
    exists_tikhonov_deterministic_bias_bound hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
  have h2a2 : 0 < 2 * a + 2 := by positivity
  set z := xdag - xbar; have hKa := biasK1_pos hc_a hC_a; have hLa := biasL1_pos c_a
  let b (α : ℝ) := if α ≤ α₁ then smallAlphaBias hB a c_a C_a z α else M_large
  have hκ1 : a / (2 * a + 2) < 1 := (div_lt_one h2a2).mpr (by linarith)
  have hθ₂1 : (2 * a + 1) / (2 * a + 2) < 1 := (div_lt_one h2a2).mpr (by linarith)
  have hb_nonneg : ∀ α > 0, 0 ≤ b α := fun α hα ↦ by
    by_cases hle : α ≤ α₁
    · simp only [b, hle, ↓reduceIte, smallAlphaBias, qualTerm]; positivity
    · simp only [b, hle, ↓reduceIte]; exact hM_nonneg
  have hb_le : ∀ α > 0, b α ≤ max ((1 + biasK1 c_a C_a + biasL1 c_a) * ‖z‖) M_large := fun α hα ↦ by
    by_cases hle : α ≤ α₁
    · simp only [b, hle, ↓reduceIte]
      have h0 := hB.rpow_auxOperatorG_auxResolvent_le_norm a le_rfl zero_le_one hα z
      have h1 := hB.rpow_auxOperatorG_auxResolvent_le_norm a (by positivity) hκ1.le hα z
      have h2 := hB.rpow_auxOperatorG_auxResolvent_le_norm a (by positivity) hθ₂1.le hα z
      exact ((add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hKa.le))
        (mul_le_mul_of_nonneg_left h2 hLa.le)).trans_eq (by ring)).trans (le_max_left _ _)
    · simp only [b, hle, ↓reduceIte]; exact le_max_right _ _
  have hb_lim : Tendsto b (𝓝[>] 0) (𝓝 0) := by
    have hlim0 := hB.tendsto_rpow_auxOperatorG_auxResolvent_zero ha.le le_rfl zero_lt_one z
    have hlim1 := hB.tendsto_rpow_auxOperatorG_auxResolvent_zero ha.le (by positivity) hκ1 z
    have hlim2 := hB.tendsto_rpow_auxOperatorG_auxResolvent_zero ha.le (by positivity) hθ₂1 z
    have hlim_s : Tendsto (smallAlphaBias hB a c_a C_a z) (𝓝[>] 0) (𝓝 0) := by
      change Tendsto (fun x ↦ qualTerm hB a 0 x z +
        biasK1 c_a C_a * qualTerm hB a (a / (2 * a + 2)) x z +
        biasL1 c_a * qualTerm hB a ((2 * a + 1) / (2 * a + 2)) x z) (𝓝[>] 0) (𝓝 0)
      simpa only [qualTerm, qualOp, ContinuousLinearMap.comp_apply, mul_zero, add_zero] using
        (hlim0.add (hlim1.const_mul (biasK1 c_a C_a))).add (hlim2.const_mul (biasL1 c_a))
    refine hlim_s.congr' ?_; filter_upwards [Ioc_mem_nhdsGT hα₁_pos] with α hα; simp [b, hα.2]
  obtain ⟨φ₀, hφ_idx, hφ_ge⟩ := exists_indexFunction_ge hb_nonneg hb_le hb_lim
  exact ⟨φ₀, hφ_idx, fun {α δ yd xad} hα hδ hyd hmin ↦ by
    have hd := hdet hα hδ hyd hmin; have hg := hφ_ge α hα; dsimp only [b] at hg; linarith⟩

/-- Worst-case norm convergence (`IsConvergentParameterChoice`) without any source condition on
`x†` whenever `αRule(yd, δ) → 0` and `δ / αRule(yd, δ) ^ (a / (2a + 2)) → 0` uniformly. -/
theorem isConvergentParameterChoice_tikhonov_oversmoothing_of_no_smoothness
    (hB : IsHilbertScaleGenerator B) {a c_a C_a : ℝ} {R : ℝ → Y → X} {αRule : Y → ℝ → ℝ}
    (ha : 0 < a) (hc_a : 0 < c_a) (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF)
    (hxbar_DF : xbar ∈ DF) (hxbar_B : xbar ∈ B.domain)
    (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hα_pos : ∀ᶠ δ in 𝓝[>] 0, ∀ yd, ‖F xdag - yd‖ ≤ δ → 0 < αRule yd δ)
    (hmin : ∀ᶠ δ in 𝓝[>] 0, ∀ yd, ‖F xdag - yd‖ ≤ δ →
      IsTikhonovMinimizer B DF F xbar yd (αRule yd δ) (R (αRule yd δ) yd))
    (hα_zero : ∀ r > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ yd, ‖F xdag - yd‖ ≤ δ → αRule yd δ ≤ r)
    (hquot_zero : ∀ r > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ yd, ‖F xdag - yd‖ ≤ δ →
      δ / (αRule yd δ) ^ (a / (2 * a + 2)) ≤ r) :
    IsConvergentParameterChoice F xdag R αRule := by
  obtain ⟨φ₀, hφ, hbound⟩ :=
    exists_tikhonov_oversmoothing_index_bound hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
  rw [isConvergentParameterChoice_iff_forall_pos]; intro ε hε
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hφ.tendsto_zero (ε / 2) (half_pos hε)
  have hK2_pos := oversmoothingK2_pos c_a
  filter_upwards [self_mem_nhdsWithin, hα_pos, hmin, hα_zero (r₁ / 2) (half_pos hr₁_pos),
    hquot_zero ((ε / 2) / oversmoothingK2 c_a) (div_pos (half_pos hε) hK2_pos)]
    with δ (hδ_pos : 0 < δ) hα_δ hmin_δ hα_le hquot_le yd hyd
  have hα_yd : 0 < αRule yd δ := hα_δ yd hyd
  have hφ_lt : φ₀ (αRule yd δ) < ε / 2 := by
    have hd := hr₁ hα_yd (by rw [Real.dist_eq, sub_zero, abs_of_pos hα_yd]; linarith [hα_le yd hyd])
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hφ.pos hα_yd)] at hd
  have hnoise_le : δ / oversmoothingLambda c_a a (αRule yd δ) ≤ ε / 2 := by
    rw [oversmoothingLambda_def, noiseLambda_def, div_div_eq_mul_div, mul_comm δ _, mul_div_assoc]
    have hmul := mul_le_mul_of_nonneg_left (hquot_le yd hyd) hK2_pos.le
    rwa [mul_div_cancel₀ _ hK2_pos.ne'] at hmul
  linarith [hbound hα_yd hδ_pos.le hyd (hmin_δ yd hyd)]

/-- Norm convergence `‖x_{α_*(δ)}^δ - x†‖ → 0` as `δ → 0⁺` without any smoothness assumption on
`x†`, whenever `α_*(δ) → 0` and `δ / α_*(δ) ^ (a / (2a + 2)) → 0` as `δ → 0⁺`. -/
theorem tendsto_tikhonov_oversmoothing_zero_of_no_smoothness (hB : IsHilbertScaleGenerator B)
    {a c_a C_a : ℝ} {αStar : ℝ → ℝ} {yd : ℝ → Y} {xad : ℝ → X} (ha : 0 < a) (hc_a : 0 < c_a)
    (hC_a : c_a ≤ C_a) (hxdag : xdag ∈ interior DF) (hxbar_DF : xbar ∈ DF)
    (hxbar_B : xbar ∈ B.domain) (hF : ObeysTwoSidedCondition hB DF F xdag a c_a C_a)
    (hα_pos : ∀ᶠ δ in 𝓝[>] 0, 0 < αStar δ) (hyd : ∀ᶠ δ in 𝓝[>] 0, ‖F xdag - yd δ‖ ≤ δ)
    (hmin : ∀ᶠ δ in 𝓝[>] 0, IsTikhonovMinimizer B DF F xbar (yd δ) (αStar δ) (xad δ))
    (hα_lim : Tendsto αStar (𝓝[>] 0) (𝓝 0))
    (hquot_lim : Tendsto (fun δ ↦ δ / (αStar δ) ^ (a / (2 * a + 2))) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun δ ↦ ‖xad δ - xdag‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨φ₀, hφ, hbound⟩ :=
    exists_tikhonov_oversmoothing_index_bound hB ha hc_a hC_a hxdag hxbar_DF hxbar_B hF
  have hφ_lim : Tendsto (fun δ ↦ φ₀ (αStar δ)) (𝓝[>] 0) (𝓝 0) :=
    hφ.tendsto_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hα_lim, hα_pos⟩)
  have hsum_lim :
      Tendsto (fun δ ↦ φ₀ (αStar δ) + oversmoothingK2 c_a * (δ / (αStar δ) ^ (a / (2 * a + 2))))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hφ_lim.add (hquot_lim.const_mul (oversmoothingK2 c_a))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, hα_pos, hyd, hmin] with δ (hδ_pos : 0 < δ) hα_δ hyd_δ hmin_δ
  have herr := hbound hα_δ hδ_pos.le hyd_δ hmin_δ
  rwa [oversmoothingLambda_def, noiseLambda_def, div_div_eq_mul_div, mul_comm δ _,
    mul_div_assoc] at herr

end MainResults

end Papers.arxiv_2012_11216
