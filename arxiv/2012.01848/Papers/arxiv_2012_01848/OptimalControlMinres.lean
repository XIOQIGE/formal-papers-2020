/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.MinimalResidual
public import Papers.arxiv_2012_01848.OptimalControlChebyshevCoupling

/-!
# Comparison to MINRES Preconditioners and Joint `lp 2` Witness

Infinite-dimensional Hilbert-space formalization of Section 5.3 (lines 1190–1223) of Schiela,
Stöcklein, and Weiser, *A primal dual projection algorithm for efficient constraint preconditioning*
(`arXiv:2012.01848`), together with a joint `lp 2` witness certifying Sections 5.2, 5.3, and 6.1:

1. **Chebyshev SPD Riesz certification**:
   `Papers.arxiv_2012_01848.chebApproxInv_isRieszPreconditioner` proves that `chebApproxInv` is
   a symmetric positive definite Riesz preconditioner (`ContinuousLinearMap.IsRieszPreconditioner`)
   with explicit constants `((1 - θ) * (max ‖a‖ 1)⁻¹)` and `((1 + θ) * α⁻¹)`.
2. **Block-diagonal MINRES preconditioners (Section 5.3, eq. `\label{eq:minres-preco}`)**:
   - `Papers.arxiv_2012_01848.ocDualL2Y`, `Papers.arxiv_2012_01848.ocDualL2U`,
     `Papers.arxiv_2012_01848.ocDualL2P`, `Papers.arxiv_2012_01848.ocDualL2Mk`, and
     `Papers.arxiv_2012_01848.norm_sq_strongDual_withLp_triple`: dual coordinate extractions and
     Hilbert-product dual norm identity `‖φ‖² = ‖φ_Y‖² + ‖φ_U‖² + ‖φ_P‖²`.
   - `Papers.arxiv_2012_01848.ocBlockDiagPrecond` and
     `Papers.arxiv_2012_01848.ocBlockDiagPrecond_isRieszPreconditioner`: generic SPD
     block-diagonal preconditioner certification.
   - `Papers.arxiv_2012_01848.minresQ1Inv` (`diag(Ã⁻¹, M̃_u⁻¹, Ã⁻¹)`),
     `Papers.arxiv_2012_01848.minresQ1Inv_isRieszPreconditioner`, and
     `Papers.arxiv_2012_01848.minresQ1Inv_cheb_isRieszPreconditioner`.
   - `Papers.arxiv_2012_01848.minresQ2SchurInv`, `Papers.arxiv_2012_01848.minresQ2Inv`
     (`diag(M̃_y⁻¹, M̃_u⁻¹, Ã⁻* M_y Ã⁻¹)`),
     `Papers.arxiv_2012_01848.minresQ2SchurInv_symm_eq`,
     `Papers.arxiv_2012_01848.minresQ2Inv_isRieszPreconditioner`, and
     `Papers.arxiv_2012_01848.minresQ2Inv_not_isRieszPreconditioner_of_degenerate_gForm`
     (obstruction when `gForm` vanishes on a nonzero state direction).
   - `Papers.arxiv_2012_01848.nuRobustApproxOp` (`A + ν^(-1/2) B E`),
     `Papers.arxiv_2012_01848.nuRobustApproxOp_symm_coercive`, and
     `Papers.arxiv_2012_01848.pdp_indefinite_precond_vs_minres_spd`.
3. **Joint infinite-dimensional `lp 2` witness**:
   - `Papers.arxiv_2012_01848.exists_minres_cheb_pdp_lp_two_witness`.

## Main declarations

- `Papers.arxiv_2012_01848.chebApproxInv_isRieszPreconditioner`.
- `Papers.arxiv_2012_01848.ocDualL2Y`, `Papers.arxiv_2012_01848.ocDualL2U`,
  `Papers.arxiv_2012_01848.ocDualL2P`, `Papers.arxiv_2012_01848.ocDualL2Mk` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.ocDualL2_eval_eq`,
  `Papers.arxiv_2012_01848.norm_sq_strongDual_withLp_triple`.
- `Papers.arxiv_2012_01848.isRieszPreconditioner_solutionOfFunctional`,
  `Papers.arxiv_2012_01848.ocBlockDiagPrecond` (`_def`, `_apply`, `apply_ocBlockDiagPrecond`),
  `Papers.arxiv_2012_01848.ocBlockDiagPrecond_isRieszPreconditioner`.
- `Papers.arxiv_2012_01848.minresQ1Inv` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.minresQ1Inv_isRieszPreconditioner`,
  `Papers.arxiv_2012_01848.minresQ1Inv_cheb_isRieszPreconditioner`.
- `Papers.arxiv_2012_01848.minresQ2SchurInv` (`_def`, `apply_minresQ2SchurInv`, `_symm_eq`),
  `Papers.arxiv_2012_01848.minresQ2Inv` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.minresQ2SchurInv_isRieszPreconditioner`,
  `Papers.arxiv_2012_01848.minresQ2Inv_isRieszPreconditioner`,
  `Papers.arxiv_2012_01848.minresQ2Inv_not_isRieszPreconditioner_of_degenerate_gForm`.
- `Papers.arxiv_2012_01848.nuRobustApproxOp` (`_def`, `_apply`),
  `Papers.arxiv_2012_01848.nuRobustApproxOp_symm_coercive`,
  `Papers.arxiv_2012_01848.pdp_indefinite_precond_vs_minres_spd`,
  `Papers.arxiv_2012_01848.exists_minres_cheb_pdp_lp_two_witness`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 5.3 (lines 1190–1223):
- `\label{eq:minres-preco}` (`Q₁⁻¹`, `Q₂⁻¹`), complete vs. incomplete observation, `ν`-robust
  surrogate `A + ν^(-1/2) B E`, and indefinite `ocPrecondQ` vs. SPD MINRES:
  `Papers.arxiv_2012_01848.minresQ1Inv*`, `Papers.arxiv_2012_01848.minresQ2Inv*`,
  `Papers.arxiv_2012_01848.nuRobustApproxOp*`,
  `Papers.arxiv_2012_01848.pdp_indefinite_precond_vs_minres_spd`,
  `Papers.arxiv_2012_01848.exists_minres_cheb_pdp_lp_two_witness`.

## Formalization Notes

None (line 1204 writes `Ã⁻¹ M_y Ã⁻*` in matrix notation; for general
`At : Y ≃L[ℝ] StrongDual ℝ P`, the Schur-complement inverse block is
`(Ã^*)⁻¹ ∘ M_y ∘ Ã⁻¹ : StrongDual ℝ P →L[ℝ] P`, which agrees with `Ã⁻¹ ∘ M_y ∘ Ã⁻¹` when
`P = Y` and `At` is symmetric by `Papers.arxiv_2012_01848.minresQ2SchurInv_symm_eq`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization
open ContinuousLinearMap (fst snd inl inr)

/-! ### Section 1: Chebyshev Riesz Certification and `WithLp` Dual Decomposition -/

section ChebyshevRiesz

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **SPD Riesz preconditioner certification for Chebyshev `chebApproxInv`**: when `1 ≤ k`,
`0 < ςmin < ςmax`, and `ςmin * qA ≤ a ≤ ςmax * qA`, `chebApproxInv` satisfies
`ContinuousLinearMap.IsRieszPreconditioner` with explicit constants
`((1 - θ) * M⁻¹)` and `((1 + θ) * α⁻¹)`. -/
theorem chebApproxInv_isRieszPreconditioner {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    {α : ℝ} (hα : 0 < α) (ha_coerc : ∀ y : Y, α * ‖y‖ * ‖y‖ ≤ a y y)
    (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k) {ςmin ςmax : ℝ}
    (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    let θ := 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹
    let M := max ‖a‖ 1
    (chebApproxInv a qA hqA k ςmin ςmax).IsRieszPreconditioner ((1 - θ) * M⁻¹) ((1 + θ) * α⁻¹) := by
  dsimp only
  have ha : IsCoercive a := ⟨α, hα, ha_coerc⟩
  set κ := ςmax / ςmin
  set ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  set θ := 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹
  set M := max ‖a‖ 1
  obtain ⟨_, _, hθ_pos, hθ_lt⟩ := chebyshev_factor_lt_one hk hmin hminmax
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hc1_pos : 0 < (1 - θ) * M⁻¹ := mul_pos (sub_pos.mpr hθ_lt) (inv_pos.mpr hM_pos)
  have hc2_pos : 0 < (1 + θ) * α⁻¹ := mul_pos (by linarith) (inv_pos.mpr hα)
  rw [ContinuousLinearMap.isRieszPreconditioner_iff]
  refine ⟨hc1_pos, hc2_pos, chebApproxInv_symm ha_symm hqA_symm ha hqA k hmin hminmax, fun f ↦ ?_⟩
  set u := ha.solutionOfFunctional f
  have hau : a u u = f u := ha.apply_solutionOfFunctional_eq f u
  have hupper_u : a u u ≤ α⁻¹ * ‖f‖ ^ 2 := by
    have h1 : α * ‖u‖ ^ 2 ≤ ‖f‖ * ‖u‖ := by
      calc α * ‖u‖ ^ 2 = α * ‖u‖ * ‖u‖ := by ring
        _ ≤ a u u := ha_coerc u
        _ = f u := hau
        _ ≤ |f u| := le_abs_self _
        _ ≤ ‖f‖ * ‖u‖ := by simpa [Real.norm_eq_abs] using f.le_opNorm u
    have hu_le : ‖u‖ ≤ α⁻¹ * ‖f‖ := by
      rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
      · rw [← hu0]; exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg f)
      · rw [inv_mul_eq_div, le_div_iff₀' hα]; nlinarith
    calc a u u = f u := hau
      _ ≤ ‖f‖ * ‖u‖ := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.le_opNorm u)
      _ ≤ ‖f‖ * (α⁻¹ * ‖f‖) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg f)
      _ = α⁻¹ * ‖f‖ ^ 2 := by ring
  have hlower_u : M⁻¹ * ‖f‖ ^ 2 ≤ a u u := by
    have ha_nn := ha.apply_self_nonneg
    have hf_bound : ∀ v : Y, |f v| ≤ Real.sqrt (M * a u u) * ‖v‖ := fun v ↦ by
      rw [← ha.apply_solutionOfFunctional_eq f v]
      have hcs := abs_bilin_le_ellipticEnergyNorm_mul ha_symm ha_nn u v
      have hav : a v v ≤ M * ‖v‖ ^ 2 := by
        have h1 : a v v ≤ ‖a‖ * ‖v‖ ^ 2 := by
          have h := (le_abs_self (a v v)).trans
            (by simpa [Real.norm_eq_abs] using a.le_opNorm₂ v v)
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      have hsq_le : (a u v) ^ 2 ≤ (Real.sqrt (M * a u u) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hM_pos.le (ha_nn u))]
        have hcs_sq : (a u v) ^ 2 ≤ a u u * a v v := by
          have h2 := pow_le_pow_left₀ (abs_nonneg (a u v)) hcs 2
          rwa [sq_abs, mul_pow, ellipticEnergyNorm_sq ha_nn, ellipticEnergyNorm_sq ha_nn] at h2
        calc (a u v) ^ 2 ≤ a u u * a v v := hcs_sq
          _ ≤ a u u * (M * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hav (ha_nn u)
          _ = M * a u u * ‖v‖ ^ 2 := by ring
      exact (abs_le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)))
    have hnorm_f : ‖f‖ ≤ Real.sqrt (M * a u u) :=
      f.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ by
        simpa [Real.norm_eq_abs] using hf_bound v
    have hsq_f : ‖f‖ ^ 2 ≤ M * a u u := by
      have h2 := pow_le_pow_left₀ (norm_nonneg f) hnorm_f 2
      rwa [Real.sq_sqrt (mul_nonneg hM_pos.le (ha_nn u))] at h2
    rw [inv_mul_eq_div, div_le_iff₀' hM_pos]
    exact hsq_f
  set E := Polynomial.aeval (ellipticPrecondOp a qA hqA)
    (Polynomial.chebyshevResidualPoly k ςmin ςmax)
  have hE_abs : |a u (E u)| ≤ θ * a u u := by
    rw [ha_symm u (E u)]
    have hcs := abs_bilin_le_ellipticEnergyNorm_mul ha_symm ha.apply_self_nonneg (E u) u
    have hE := ellipticEnergyNorm_aeval_chebyshevResidualPoly_le ha_symm hqA_symm hqA hmin
      hminmax hspec k u
    calc |a (E u) u| ≤ ellipticEnergyNorm a (E u) * ellipticEnergyNorm a u := hcs
      _ ≤ (θ * ellipticEnergyNorm a u) * ellipticEnergyNorm a u :=
          mul_le_mul_of_nonneg_right hE (ellipticEnergyNorm_nonneg a u)
      _ = θ * (ellipticEnergyNorm a u ^ 2) := by ring
      _ = θ * a u u := by rw [ellipticEnergyNorm_sq ha.apply_self_nonneg u]
  have hval : f (chebApproxInv a qA hqA k ςmin ςmax f) = a u u - a u (E u) := by
    rw [chebApproxInv_eq_one_sub_comp_ellipticInv ha hqA k hmin hminmax,
      ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      ← ha.apply_solutionOfFunctional_eq f, map_sub]
  rw [hval]
  obtain ⟨_, hE2⟩ := abs_le.mp hE_abs
  have hlow_f : (1 - θ) * a u u ≤ a u u - a u (E u) := by linarith
  have hup_f : a u u - a u (E u) ≤ (1 + θ) * a u u := by
    obtain ⟨hE1, _⟩ := abs_le.mp hE_abs
    linarith
  constructor
  · calc (1 - θ) * M⁻¹ * ‖f‖ ^ 2 = (1 - θ) * (M⁻¹ * ‖f‖ ^ 2) := by ring
      _ ≤ (1 - θ) * a u u := mul_le_mul_of_nonneg_left hlower_u (sub_nonneg.mpr hθ_lt.le)
      _ ≤ a u u - a u (E u) := hlow_f
  · calc a u u - a u (E u) ≤ (1 + θ) * a u u := hup_f
      _ ≤ (1 + θ) * (α⁻¹ * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left hupper_u (by linarith)
      _ = (1 + θ) * α⁻¹ * ‖f‖ ^ 2 := by ring

end ChebyshevRiesz

section DualTripleL2

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- State-component extraction `StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) →L[ℝ] Y^*`. -/
noncomputable def ocDualL2Y
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) : StrongDual ℝ Y :=
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).symm.toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm.toContinuousLinearMap
  φ.comp (e1.comp ((inl ℝ (WithLp 2 (Y × U)) P).comp (e2.comp (inl ℝ Y U))))

/-- Control-component extraction `StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) →L[ℝ] U^*`. -/
noncomputable def ocDualL2U
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) : StrongDual ℝ U :=
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).symm.toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm.toContinuousLinearMap
  φ.comp (e1.comp ((inl ℝ (WithLp 2 (Y × U)) P).comp (e2.comp (inr ℝ Y U))))

/-- Adjoint-component extraction `StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) →L[ℝ] P^*`. -/
noncomputable def ocDualL2P
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) : StrongDual ℝ P :=
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).symm.toContinuousLinearMap
  φ.comp (e1.comp (inr ℝ (WithLp 2 (Y × U)) P))

@[simp, grind =] theorem ocDualL2Y_apply
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) (y : Y) :
    ocDualL2Y φ y = φ (WithLp.toLp 2 (WithLp.toLp 2 (y, 0), 0)) := rfl

@[simp, grind =] theorem ocDualL2U_apply
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) (u : U) :
    ocDualL2U φ u = φ (WithLp.toLp 2 (WithLp.toLp 2 (0, u), 0)) := rfl

@[simp, grind =] theorem ocDualL2P_apply
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) (p : P) :
    ocDualL2P φ p = φ (WithLp.toLp 2 (WithLp.toLp 2 (0, 0), p)) := rfl

/-- Coordinate decomposition for `StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))`. -/
theorem ocDualL2_eval_eq (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)))
    (z : WithLp 2 (WithLp 2 (Y × U) × P)) :
    φ z = ocDualL2Y φ z.fst.fst + ocDualL2U φ z.fst.snd + ocDualL2P φ z.snd := by
  have hz : z = WithLp.toLp 2 (WithLp.toLp 2 (z.fst.fst, (0 : U)), (0 : P)) +
      WithLp.toLp 2 (WithLp.toLp 2 ((0 : Y), z.fst.snd), (0 : P)) +
      WithLp.toLp 2 (WithLp.toLp 2 ((0 : Y), (0 : U)), z.snd) :=
    WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp)))
      (by simp))
  conv_lhs => rw [hz, map_add, map_add]
  rfl

/-- Embed a triple of functionals `(φ_Y, φ_U, φ_P)` into
`StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))`. -/
noncomputable def ocDualL2Mk (φY : StrongDual ℝ Y) (φU : StrongDual ℝ U) (φP : StrongDual ℝ P) :
    StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) :=
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap
  let projY := (fst ℝ Y U).comp (e2.comp ((fst ℝ (WithLp 2 (Y × U)) P).comp e1))
  let projU := (snd ℝ Y U).comp (e2.comp ((fst ℝ (WithLp 2 (Y × U)) P).comp e1))
  let projP := (snd ℝ (WithLp 2 (Y × U)) P).comp e1
  φY.comp projY + φU.comp projU + φP.comp projP

/-- Definitional unfolding of `Papers.arxiv_2012_01848.ocDualL2Mk`. -/
theorem ocDualL2Mk_def (φY : StrongDual ℝ Y) (φU : StrongDual ℝ U) (φP : StrongDual ℝ P) :
    ocDualL2Mk φY φU φP =
      let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).toContinuousLinearMap
      let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).toContinuousLinearMap
      let projY := (fst ℝ Y U).comp (e2.comp ((fst ℝ (WithLp 2 (Y × U)) P).comp e1))
      let projU := (snd ℝ Y U).comp (e2.comp ((fst ℝ (WithLp 2 (Y × U)) P).comp e1))
      let projP := (snd ℝ (WithLp 2 (Y × U)) P).comp e1
      φY.comp projY + φU.comp projU + φP.comp projP :=
  rfl

@[simp, grind =] theorem ocDualL2Mk_apply (φY : StrongDual ℝ Y) (φU : StrongDual ℝ U)
    (φP : StrongDual ℝ P) (z : WithLp 2 (WithLp 2 (Y × U) × P)) :
    ocDualL2Mk φY φU φP z = φY z.fst.fst + φU z.fst.snd + φP z.snd := rfl

@[simp, grind =] theorem ocDualL2Y_ocDualL2Mk (φY : StrongDual ℝ Y) (φU : StrongDual ℝ U)
    (φP : StrongDual ℝ P) : ocDualL2Y (ocDualL2Mk φY φU φP) = φY := by
  ext y; simp

@[simp, grind =] theorem ocDualL2U_ocDualL2Mk (φY : StrongDual ℝ Y) (φU : StrongDual ℝ U)
    (φP : StrongDual ℝ P) : ocDualL2U (ocDualL2Mk φY φU φP) = φU := by
  ext u; simp

@[simp, grind =] theorem ocDualL2P_ocDualL2Mk (φY : StrongDual ℝ Y) (φU : StrongDual ℝ U)
    (φP : StrongDual ℝ P) : ocDualL2P (ocDualL2Mk φY φU φP) = φP := by
  ext p; simp

end DualTripleL2

section DualNormSq

variable {Y U P : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Hilbert-product dual norm identity `‖φ‖² = ‖φ_Y‖² + ‖φ_U‖² + ‖φ_P‖²`. -/
theorem norm_sq_strongDual_withLp_triple
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) :
    ‖φ‖ ^ 2 = ‖ocDualL2Y φ‖ ^ 2 + ‖ocDualL2U φ‖ ^ 2 + ‖ocDualL2P φ‖ ^ 2 := by
  set φY := ocDualL2Y φ
  set φU := ocDualL2U φ
  set φP := ocDualL2P φ
  have hupper : ‖φ‖ ^ 2 ≤ ‖φY‖ ^ 2 + ‖φU‖ ^ 2 + ‖φP‖ ^ 2 := by
    set N := Real.sqrt (‖φY‖ ^ 2 + ‖φU‖ ^ 2 + ‖φP‖ ^ 2)
    have hle : ‖φ‖ ≤ N := φ.opNorm_le_bound (Real.sqrt_nonneg _) fun z ↦ by
      have hz_norm : ‖z‖ ^ 2 = ‖z.fst.fst‖ ^ 2 + ‖z.fst.snd‖ ^ 2 + ‖z.snd‖ ^ 2 := by
        have h1 : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 := by
          simpa using WithLp.prod_norm_sq_eq_of_L2 z
        have h2 : ‖z.fst‖ ^ 2 = ‖z.fst.fst‖ ^ 2 + ‖z.fst.snd‖ ^ 2 := by
          simpa using WithLp.prod_norm_sq_eq_of_L2 z.fst
        linarith
      have hcs_sq : (‖φY‖ * ‖z.fst.fst‖ + ‖φU‖ * ‖z.fst.snd‖ + ‖φP‖ * ‖z.snd‖) ^ 2 ≤
          (N * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hz_norm]
        nlinarith [sq_nonneg (‖φY‖ * ‖z.fst.snd‖ - ‖φU‖ * ‖z.fst.fst‖),
          sq_nonneg (‖φY‖ * ‖z.snd‖ - ‖φP‖ * ‖z.fst.fst‖),
          sq_nonneg (‖φU‖ * ‖z.snd‖ - ‖φP‖ * ‖z.fst.snd‖)]
      have hcs := le_of_sq_le_sq hcs_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))
      have hφz : ‖φ z‖ ≤ ‖φY‖ * ‖z.fst.fst‖ + ‖φU‖ * ‖z.fst.snd‖ + ‖φP‖ * ‖z.snd‖ := by
        rw [ocDualL2_eval_eq φ z]
        calc ‖φY z.fst.fst + φU z.fst.snd + φP z.snd‖
            ≤ ‖φY z.fst.fst + φU z.fst.snd‖ + ‖φP z.snd‖ := norm_add_le _ _
          _ ≤ (‖φY z.fst.fst‖ + ‖φU z.fst.snd‖) + ‖φP z.snd‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖φY‖ * ‖z.fst.fst‖ + ‖φU‖ * ‖z.fst.snd‖ + ‖φP‖ * ‖z.snd‖ :=
              add_le_add (add_le_add (φY.le_opNorm _) (φU.le_opNorm _)) (φP.le_opNorm _)
      exact hφz.trans hcs
    have h2 := pow_le_pow_left₀ (norm_nonneg φ) hle 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hlower : ‖φY‖ ^ 2 + ‖φU‖ ^ 2 + ‖φP‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    let y := (InnerProductSpace.toDual ℝ Y).symm φY
    let u := (InnerProductSpace.toDual ℝ U).symm φU
    let p := (InnerProductSpace.toDual ℝ P).symm φP
    let z : WithLp 2 (WithLp 2 (Y × U) × P) := WithLp.toLp 2 (WithLp.toLp 2 (y, u), p)
    have hy : ‖y‖ = ‖φY‖ := (InnerProductSpace.toDual ℝ Y).symm.norm_map φY
    have hu : ‖u‖ = ‖φU‖ := (InnerProductSpace.toDual ℝ U).symm.norm_map φU
    have hp : ‖p‖ = ‖φP‖ := (InnerProductSpace.toDual ℝ P).symm.norm_map φP
    have hφYy : φY y = ‖φY‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, hy]
    have hφUu : φU u = ‖φU‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, hu]
    have hφPp : φP p = ‖φP‖ ^ 2 := by
      rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq, hp]
    have hz_norm : ‖z‖ ^ 2 = ‖φY‖ ^ 2 + ‖φU‖ ^ 2 + ‖φP‖ ^ 2 := by
      have h1 : ‖z‖ ^ 2 = ‖WithLp.toLp 2 (y, u)‖ ^ 2 + ‖p‖ ^ 2 := by
        simpa [z] using WithLp.prod_norm_sq_eq_of_L2 z
      have h2 : ‖WithLp.toLp 2 (y, u)‖ ^ 2 = ‖y‖ ^ 2 + ‖u‖ ^ 2 := by
        simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (y, u))
      rw [h1, h2, hy, hu, hp]
    have hφz : φ z = ‖z‖ ^ 2 := by
      rw [ocDualL2_eval_eq φ z]
      change φY y + φU u + φP p = _
      rw [hφYy, hφUu, hφPp, hz_norm]
    have hbound : ‖z‖ ^ 2 ≤ ‖φ‖ * ‖z‖ := by
      rw [← hφz]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm z)
    rcases eq_or_lt_of_le (norm_nonneg z) with hz0 | hzpos
    · rw [← hz_norm, ← hz0, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hle : ‖z‖ ≤ ‖φ‖ := by nlinarith
      rw [← hz_norm]
      exact pow_le_pow_left₀ (norm_nonneg z) hle 2
  exact le_antisymm hupper hlower

end DualNormSq

/-! ### Section 2: MINRES Preconditioners `Q₁⁻¹`, `Q₂⁻¹`, and `ν`-Robustness (Lines 1190–1223) -/

section MinresComparison

section BlockPreconditioners

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Generic block-diagonal preconditioner `diag(MY, MU, MP)` on
`WithLp 2 (WithLp 2 (Y × U) × P)`. -/
noncomputable def ocBlockDiagPrecond
    (MY : StrongDual ℝ Y →L[ℝ] Y) (MU : StrongDual ℝ U →L[ℝ] U)
    (MP : StrongDual ℝ P →L[ℝ] P) :
    StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) →L[ℝ]
      WithLp 2 (WithLp 2 (Y × U) × P) :=
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).symm.toContinuousLinearMap
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm.toContinuousLinearMap
  let inlY := e1.comp ((inl ℝ (WithLp 2 (Y × U)) P).comp (e2.comp (inl ℝ Y U)))
  let inlU := e1.comp ((inl ℝ (WithLp 2 (Y × U)) P).comp (e2.comp (inr ℝ Y U)))
  let inrP := e1.comp (inr ℝ (WithLp 2 (Y × U)) P)
  let evalY := (ContinuousLinearMap.compL ℝ Y (WithLp 2 (WithLp 2 (Y × U) × P)) ℝ).flip inlY
  let evalU := (ContinuousLinearMap.compL ℝ U (WithLp 2 (WithLp 2 (Y × U) × P)) ℝ).flip inlU
  let evalP := (ContinuousLinearMap.compL ℝ P (WithLp 2 (WithLp 2 (Y × U) × P)) ℝ).flip inrP
  e1.comp ((e2.comp ((MY.comp evalY).prod (MU.comp evalU))).prod (MP.comp evalP))

/-- Definitional unfolding of `Papers.arxiv_2012_01848.ocBlockDiagPrecond`. -/
theorem ocBlockDiagPrecond_def
    (MY : StrongDual ℝ Y →L[ℝ] Y) (MU : StrongDual ℝ U →L[ℝ] U)
    (MP : StrongDual ℝ P →L[ℝ] P) :
    ocBlockDiagPrecond MY MU MP =
      let e1 :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (Y × U)) P).symm.toContinuousLinearMap
      let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ Y U).symm.toContinuousLinearMap
      let inlY := e1.comp ((inl ℝ (WithLp 2 (Y × U)) P).comp (e2.comp (inl ℝ Y U)))
      let inlU := e1.comp ((inl ℝ (WithLp 2 (Y × U)) P).comp (e2.comp (inr ℝ Y U)))
      let inrP := e1.comp (inr ℝ (WithLp 2 (Y × U)) P)
      let evalY := (ContinuousLinearMap.compL ℝ Y (WithLp 2 (WithLp 2 (Y × U) × P)) ℝ).flip inlY
      let evalU := (ContinuousLinearMap.compL ℝ U (WithLp 2 (WithLp 2 (Y × U) × P)) ℝ).flip inlU
      let evalP := (ContinuousLinearMap.compL ℝ P (WithLp 2 (WithLp 2 (Y × U) × P)) ℝ).flip inrP
      e1.comp ((e2.comp ((MY.comp evalY).prod (MU.comp evalU))).prod (MP.comp evalP)) :=
  rfl

@[simp, grind =] theorem ocBlockDiagPrecond_apply
    (MY : StrongDual ℝ Y →L[ℝ] Y) (MU : StrongDual ℝ U →L[ℝ] U)
    (MP : StrongDual ℝ P →L[ℝ] P)
    (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) :
    ocBlockDiagPrecond MY MU MP φ =
      WithLp.toLp 2 (WithLp.toLp 2 (MY (ocDualL2Y φ), MU (ocDualL2U φ)), MP (ocDualL2P φ)) :=
  rfl

/-- Bilinear pairing formula for `ocBlockDiagPrecond`. -/
theorem apply_ocBlockDiagPrecond
    (MY : StrongDual ℝ Y →L[ℝ] Y) (MU : StrongDual ℝ U →L[ℝ] U)
    (MP : StrongDual ℝ P →L[ℝ] P)
    (ψ φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) :
    ψ (ocBlockDiagPrecond MY MU MP φ) =
      ocDualL2Y ψ (MY (ocDualL2Y φ)) + ocDualL2U ψ (MU (ocDualL2U φ)) +
        ocDualL2P ψ (MP (ocDualL2P φ)) := by
  rw [ocBlockDiagPrecond_apply, ocDualL2_eval_eq ψ]
  rfl

/-- Any symmetric coercive continuous bilinear form `b : H →L[ℝ] H →L[ℝ] ℝ` yields an SPD Riesz
preconditioner `hb.solutionOfFunctional` with explicit spectral constants `(max ‖b‖ 1)⁻¹` and
`α⁻¹`. -/
theorem isRieszPreconditioner_solutionOfFunctional {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {b : H →L[ℝ] H →L[ℝ] ℝ}
    (hb_symm : ∀ u v : H, b u v = b v u) {α : ℝ} (hα : 0 < α)
    (hb_coerc : ∀ u : H, α * ‖u‖ * ‖u‖ ≤ b u u) :
    let hb : IsCoercive b := ⟨α, hα, hb_coerc⟩
    hb.solutionOfFunctional.IsRieszPreconditioner (max ‖b‖ 1)⁻¹ α⁻¹ := by
  dsimp only
  have hb : IsCoercive b := ⟨α, hα, hb_coerc⟩
  set M := max ‖b‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [ContinuousLinearMap.isRieszPreconditioner_iff]
  refine ⟨inv_pos.mpr hM_pos, inv_pos.mpr hα, fun φ ψ ↦ ?_, fun φ ↦ ?_⟩
  · have h1 := hb.apply_solutionOfFunctional_eq φ (hb.solutionOfFunctional ψ)
    have h2 := hb.apply_solutionOfFunctional_eq ψ (hb.solutionOfFunctional φ)
    rw [← h1, ← h2, hb_symm]
  · set u := hb.solutionOfFunctional φ
    have hau : b u u = φ u := hb.apply_solutionOfFunctional_eq φ u
    have hupper : φ u ≤ α⁻¹ * ‖φ‖ ^ 2 := by
      have h1 : α * ‖u‖ ^ 2 ≤ ‖φ‖ * ‖u‖ := by
        calc α * ‖u‖ ^ 2 = α * ‖u‖ * ‖u‖ := by ring
          _ ≤ b u u := hb_coerc u
          _ = φ u := hau
          _ ≤ |φ u| := le_abs_self _
          _ ≤ ‖φ‖ * ‖u‖ := by simpa [Real.norm_eq_abs] using φ.le_opNorm u
      have hu_le : ‖u‖ ≤ α⁻¹ * ‖φ‖ := by
        rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
        · rw [← hu0]; exact mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg φ)
        · rw [inv_mul_eq_div, le_div_iff₀' hα]; nlinarith
      calc φ u ≤ ‖φ‖ * ‖u‖ :=
            (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using φ.le_opNorm u)
        _ ≤ ‖φ‖ * (α⁻¹ * ‖φ‖) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg φ)
        _ = α⁻¹ * ‖φ‖ ^ 2 := by ring
    have hlower : M⁻¹ * ‖φ‖ ^ 2 ≤ φ u := by
      have hnn := hb.apply_self_nonneg
      have hf_bound : ∀ v : H, |φ v| ≤ Real.sqrt (M * φ u) * ‖v‖ := fun v ↦ by
        rw [← hb.apply_solutionOfFunctional_eq φ v]
        have hcs := abs_bilin_le_ellipticEnergyNorm_mul hb_symm hnn u v
        have hav : b v v ≤ M * ‖v‖ ^ 2 := by
          have h1 : b v v ≤ ‖b‖ * ‖v‖ ^ 2 := by
            have h := (le_abs_self (b v v)).trans
              (by simpa [Real.norm_eq_abs] using b.le_opNorm₂ v v)
            nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        have hsq_le : (b u v) ^ 2 ≤ (Real.sqrt (M * φ u) * ‖v‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg hM_pos.le (hau ▸ hnn u))]
          have hcs_sq : (b u v) ^ 2 ≤ b u u * b v v := by
            have h2 := pow_le_pow_left₀ (abs_nonneg (b u v)) hcs 2
            rwa [sq_abs, mul_pow, ellipticEnergyNorm_sq hnn, ellipticEnergyNorm_sq hnn] at h2
          calc (b u v) ^ 2 ≤ b u u * b v v := hcs_sq
            _ ≤ φ u * (M * ‖v‖ ^ 2) := by
                rw [hau]; exact mul_le_mul_of_nonneg_left hav (hau ▸ hnn u)
            _ = M * φ u * ‖v‖ ^ 2 := by ring
        exact abs_le_of_sq_le_sq hsq_le (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v))
      have hnorm_φ : ‖φ‖ ≤ Real.sqrt (M * φ u) :=
        φ.opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ by
          simpa [Real.norm_eq_abs] using hf_bound v
      have hsq_φ : ‖φ‖ ^ 2 ≤ M * φ u := by
        have h2 := pow_le_pow_left₀ (norm_nonneg φ) hnorm_φ 2
        rwa [Real.sq_sqrt (mul_nonneg hM_pos.le (hau ▸ hb.apply_self_nonneg u))] at h2
      rw [inv_mul_eq_div, div_le_iff₀' hM_pos]
      exact hsq_φ
    exact ⟨hlower, hupper⟩

end BlockPreconditioners

section MinresQ1Defs

variable {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- First MINRES block-diagonal preconditioner `Q_1⁻¹ = diag(Ã⁻¹, M̃_u⁻¹, Ã⁻¹)` of eq.
`\label{eq:minres-preco}` (`P = Y`, line 1196). -/
noncomputable def minresQ1Inv (AtInv : StrongDual ℝ Y →L[ℝ] Y) (MtuInv : StrongDual ℝ U →L[ℝ] U) :
    StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × Y)) →L[ℝ]
      WithLp 2 (WithLp 2 (Y × U) × Y) :=
  ocBlockDiagPrecond AtInv MtuInv AtInv

/-- Definitional unfolding of `Papers.arxiv_2012_01848.minresQ1Inv`. -/
theorem minresQ1Inv_def (AtInv : StrongDual ℝ Y →L[ℝ] Y) (MtuInv : StrongDual ℝ U →L[ℝ] U) :
    minresQ1Inv AtInv MtuInv = ocBlockDiagPrecond AtInv MtuInv AtInv :=
  rfl

@[simp, grind =] theorem minresQ1Inv_apply (AtInv : StrongDual ℝ Y →L[ℝ] Y)
    (MtuInv : StrongDual ℝ U →L[ℝ] U) (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × Y))) :
    minresQ1Inv AtInv MtuInv φ =
      WithLp.toLp 2
        (WithLp.toLp 2 (AtInv (ocDualL2Y φ), MtuInv (ocDualL2U φ)), AtInv (ocDualL2P φ)) :=
  rfl

end MinresQ1Defs

section MinresQ2SchurDefs

variable {Y P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Adjoint-consistent Schur-complement inverse block `(Ã^*)⁻¹ M_y Ã⁻¹ : StrongDual ℝ P →L[ℝ] P`
for the second MINRES preconditioner `Q_2⁻¹`. -/
noncomputable def minresQ2SchurInv (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) : StrongDual ℝ P →L[ℝ] P :=
  (dualEvalAdjointEquiv At hPRefl).symm.toContinuousLinearMap.comp
    ((ocMy gForm).comp At.symm.toContinuousLinearMap)

/-- Definitional unfolding of `Papers.arxiv_2012_01848.minresQ2SchurInv`. -/
theorem minresQ2SchurInv_def (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) :
    minresQ2SchurInv At hPRefl gForm =
      (dualEvalAdjointEquiv At hPRefl).symm.toContinuousLinearMap.comp
        ((ocMy gForm).comp At.symm.toContinuousLinearMap) :=
  rfl

@[simp, grind =] theorem apply_minresQ2SchurInv (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (φ₁ φ₂ : StrongDual ℝ P) :
    φ₁ (minresQ2SchurInv At hPRefl gForm φ₂) = gForm (At.symm φ₂) (At.symm φ₁) := by
  have h1 : At (At.symm φ₁) = φ₁ := At.apply_symm_apply φ₁
  conv_lhs => rw [← h1]
  exact apply_dualEvalAdjointEquiv_symm At hPRefl (ocMy gForm (At.symm φ₂)) (At.symm φ₁)

/-- When `P = Y` and `At` is symmetric, `minresQ2SchurInv` equals `At⁻¹ ∘ M_y ∘ At⁻¹`. -/
theorem minresQ2SchurInv_symm_eq (At : Y ≃L[ℝ] StrongDual ℝ Y)
    (hYRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    (hAt_symm : ∀ y₁ y₂ : Y, At y₁ y₂ = At y₂ y₁) (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) :
    minresQ2SchurInv At hYRefl gForm =
      At.symm.toContinuousLinearMap.comp ((ocMy gForm).comp At.symm.toContinuousLinearMap) := by
  ext ψ
  apply At.injective
  ext y
  rw [hAt_symm, apply_minresQ2SchurInv, At.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, At.apply_symm_apply]
  rfl

/-- Under complete observation (symmetric coercive `gForm`), `minresQ2SchurInv` is an SPD Riesz
preconditioner on `StrongDual ℝ P`. -/
theorem minresQ2SchurInv_isRieszPreconditioner (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    {α_g : ℝ} (hαg : 0 < α_g) (hg_coerc : ∀ y : Y, α_g * ‖y‖ * ‖y‖ ≤ gForm y y) :
    let MA := max ‖At.toContinuousLinearMap‖ 1
    let MAinv := max ‖At.symm.toContinuousLinearMap‖ 1
    let MG := max ‖gForm‖ 1
    (minresQ2SchurInv At hPRefl gForm).IsRieszPreconditioner
      (α_g / MA ^ 2) (MG * MAinv ^ 2) := by
  dsimp only
  set MA := max ‖At.toContinuousLinearMap‖ 1
  set MAinv := max ‖At.symm.toContinuousLinearMap‖ 1
  set MG := max ‖gForm‖ 1
  have hMA : 0 < MA := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMAinv : 0 < MAinv := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMG : 0 < MG := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [ContinuousLinearMap.isRieszPreconditioner_iff]
  refine ⟨div_pos hαg (sq_pos_of_pos hMA), mul_pos hMG (sq_pos_of_pos hMAinv),
    fun φ₁ φ₂ ↦ by rw [apply_minresQ2SchurInv, apply_minresQ2SchurInv, hg_symm], fun φ ↦ ?_⟩
  rw [apply_minresQ2SchurInv]
  have hnorm_φ : ‖φ‖ ≤ MA * ‖At.symm φ‖ := by
    calc ‖φ‖ = ‖At (At.symm φ)‖ := by rw [At.apply_symm_apply]
      _ ≤ ‖At.toContinuousLinearMap‖ * ‖At.symm φ‖ := At.toContinuousLinearMap.le_opNorm _
      _ ≤ MA * ‖At.symm φ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hnorm_symm : ‖At.symm φ‖ ≤ MAinv * ‖φ‖ := by
    calc ‖At.symm φ‖ ≤ ‖At.symm.toContinuousLinearMap‖ * ‖φ‖ :=
          At.symm.toContinuousLinearMap.le_opNorm φ
      _ ≤ MAinv * ‖φ‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  constructor
  · have h1 : (α_g / MA ^ 2) * ‖φ‖ ^ 2 ≤ α_g * ‖At.symm φ‖ ^ 2 := by
      have hsq : ‖φ‖ ^ 2 ≤ MA ^ 2 * ‖At.symm φ‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg φ) hnorm_φ 2
        rwa [mul_pow] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hMA)]
      nlinarith [hαg]
    exact h1.trans (by have hc := hg_coerc (At.symm φ); nlinarith)
  · have h2 : gForm (At.symm φ) (At.symm φ) ≤ MG * ‖At.symm φ‖ ^ 2 := by
      have h := (le_abs_self (gForm (At.symm φ) (At.symm φ))).trans
        (by simpa [Real.norm_eq_abs] using gForm.le_opNorm₂ (At.symm φ) (At.symm φ))
      have hle : ‖gForm‖ * ‖At.symm φ‖ ^ 2 ≤ MG * ‖At.symm φ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      nlinarith
    have hsq : ‖At.symm φ‖ ^ 2 ≤ MAinv ^ 2 * ‖φ‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hnorm_symm 2
      rwa [mul_pow] at h
    exact h2.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hMG.le)

end MinresQ2SchurDefs

section MinresQ2Defs

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Second MINRES block-diagonal preconditioner `Q_2⁻¹ = diag(M̃_y⁻¹, M̃_u⁻¹, Ã⁻* M_y Ã⁻¹)` of
eq. `\label{eq:minres-preco}` (line 1201). -/
noncomputable def minresQ2Inv (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (MtyInv : StrongDual ℝ Y →L[ℝ] Y) (MtuInv : StrongDual ℝ U →L[ℝ] U)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) :
    StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) →L[ℝ]
      WithLp 2 (WithLp 2 (Y × U) × P) :=
  ocBlockDiagPrecond MtyInv MtuInv (minresQ2SchurInv At hPRefl gForm)

/-- Definitional unfolding of `Papers.arxiv_2012_01848.minresQ2Inv`. -/
theorem minresQ2Inv_def (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (MtyInv : StrongDual ℝ Y →L[ℝ] Y) (MtuInv : StrongDual ℝ U →L[ℝ] U)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) :
    minresQ2Inv At hPRefl MtyInv MtuInv gForm =
      ocBlockDiagPrecond MtyInv MtuInv (minresQ2SchurInv At hPRefl gForm) :=
  rfl

@[simp, grind =] theorem minresQ2Inv_apply (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (MtyInv : StrongDual ℝ Y →L[ℝ] Y) (MtuInv : StrongDual ℝ U →L[ℝ] U)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P))) :
    minresQ2Inv At hPRefl MtyInv MtuInv gForm φ =
      WithLp.toLp 2 (WithLp.toLp 2 (MtyInv (ocDualL2Y φ), MtuInv (ocDualL2U φ)),
        minresQ2SchurInv At hPRefl gForm (ocDualL2P φ)) :=
  rfl

end MinresQ2Defs

section MinresQ1AndQ2Riesz

variable {Y U P : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Block-diagonal Riesz preconditioner preserves `ContinuousLinearMap.IsRieszPreconditioner` on
`WithLp 2 (WithLp 2 (Y × U) × P)`. -/
theorem ocBlockDiagPrecond_isRieszPreconditioner
    {MY : StrongDual ℝ Y →L[ℝ] Y} {c1Y c2Y : ℝ} (hMY : MY.IsRieszPreconditioner c1Y c2Y)
    {MU : StrongDual ℝ U →L[ℝ] U} {c1U c2U : ℝ} (hMU : MU.IsRieszPreconditioner c1U c2U)
    {MP : StrongDual ℝ P →L[ℝ] P} {c1P c2P : ℝ} (hMP : MP.IsRieszPreconditioner c1P c2P) :
    (ocBlockDiagPrecond MY MU MP).IsRieszPreconditioner
      (min c1Y (min c1U c1P)) (max c2Y (max c2U c2P)) := by
  rw [ContinuousLinearMap.isRieszPreconditioner_iff]
  refine ⟨lt_min hMY.pos_left (lt_min hMU.pos_left hMP.pos_left),
    lt_max_of_lt_left hMY.pos_right, fun ψ φ ↦ ?_, fun φ ↦ ?_⟩
  · simp only [apply_ocBlockDiagPrecond, hMY.symm, hMU.symm, hMP.symm]
  · rw [apply_ocBlockDiagPrecond, norm_sq_strongDual_withLp_triple φ]
    set c1 := min c1Y (min c1U c1P)
    set c2 := max c2Y (max c2U c2P)
    have hY1 := hMY.le_apply_self (ocDualL2Y φ)
    have hY2 := hMY.apply_self_le (ocDualL2Y φ)
    have hU1 := hMU.le_apply_self (ocDualL2U φ)
    have hU2 := hMU.apply_self_le (ocDualL2U φ)
    have hP1 := hMP.le_apply_self (ocDualL2P φ)
    have hP2 := hMP.apply_self_le (ocDualL2P φ)
    have h1Y : c1 ≤ c1Y := min_le_left _ _
    have h1U : c1 ≤ c1U := (min_le_right _ _).trans (min_le_left _ _)
    have h1P : c1 ≤ c1P := (min_le_right _ _).trans (min_le_right _ _)
    have h2Y : c2Y ≤ c2 := le_max_left _ _
    have h2U : c2U ≤ c2 := (le_max_left _ _).trans (le_max_right _ _)
    have h2P : c2P ≤ c2 := (le_max_right _ _).trans (le_max_right _ _)
    constructor
    · calc c1 * (‖ocDualL2Y φ‖ ^ 2 + ‖ocDualL2U φ‖ ^ 2 + ‖ocDualL2P φ‖ ^ 2)
          = c1 * ‖ocDualL2Y φ‖ ^ 2 + c1 * ‖ocDualL2U φ‖ ^ 2 + c1 * ‖ocDualL2P φ‖ ^ 2 := by ring
        _ ≤ c1Y * ‖ocDualL2Y φ‖ ^ 2 + c1U * ‖ocDualL2U φ‖ ^ 2 + c1P * ‖ocDualL2P φ‖ ^ 2 := by
            gcongr
        _ ≤ ocDualL2Y φ (MY (ocDualL2Y φ)) + ocDualL2U φ (MU (ocDualL2U φ)) +
              ocDualL2P φ (MP (ocDualL2P φ)) := add_le_add (add_le_add hY1 hU1) hP1
    · calc ocDualL2Y φ (MY (ocDualL2Y φ)) + ocDualL2U φ (MU (ocDualL2U φ)) +
              ocDualL2P φ (MP (ocDualL2P φ))
          ≤ c2Y * ‖ocDualL2Y φ‖ ^ 2 + c2U * ‖ocDualL2U φ‖ ^ 2 + c2P * ‖ocDualL2P φ‖ ^ 2 :=
              add_le_add (add_le_add hY2 hU2) hP2
        _ ≤ c2 * ‖ocDualL2Y φ‖ ^ 2 + c2 * ‖ocDualL2U φ‖ ^ 2 + c2 * ‖ocDualL2P φ‖ ^ 2 := by
            gcongr
        _ = c2 * (‖ocDualL2Y φ‖ ^ 2 + ‖ocDualL2U φ‖ ^ 2 + ‖ocDualL2P φ‖ ^ 2) := by ring

/-- `minresQ1Inv` satisfies `ContinuousLinearMap.IsRieszPreconditioner` whenever `AtInv` and
`MtuInv` are SPD Riesz preconditioners. -/
theorem minresQ1Inv_isRieszPreconditioner
    {AtInv : StrongDual ℝ Y →L[ℝ] Y} {c1A c2A : ℝ} (hAt : AtInv.IsRieszPreconditioner c1A c2A)
    {MtuInv : StrongDual ℝ U →L[ℝ] U} {c1U c2U : ℝ} (hMtu : MtuInv.IsRieszPreconditioner c1U c2U) :
    (minresQ1Inv AtInv MtuInv).IsRieszPreconditioner (min c1A c1U) (max c2A c2U) := by
  rw [minresQ1Inv_def]
  have h := ocBlockDiagPrecond_isRieszPreconditioner hAt hMtu hAt
  rwa [min_comm c1U c1A, ← min_assoc, min_self, max_comm c2U c2A, ← max_assoc, max_self] at h

/-- Chebyshev-based MINRES preconditioner `minresQ1Inv (chebApproxInv ...) Mtu⁻¹` is a valid
SPD Riesz preconditioner on `WithLp 2 (WithLp 2 (Y × U) × Y)`. -/
theorem minresQ1Inv_cheb_isRieszPreconditioner
    {a qA : Y →L[ℝ] Y →L[ℝ] ℝ} (ha_symm : ∀ u v : Y, a u v = a v u)
    (hqA_symm : ∀ u v : Y, qA u v = qA v u) {α : ℝ} (hα : 0 < α)
    (ha_coerc : ∀ y : Y, α * ‖y‖ * ‖y‖ ≤ a y y) (hqA : IsCoercive qA)
    {k : ℕ} (hk : 1 ≤ k) {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y)
    {MtuInv : StrongDual ℝ U →L[ℝ] U} {c1U c2U : ℝ} (hMtu : MtuInv.IsRieszPreconditioner c1U c2U) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    let θ := 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹
    let M := max ‖a‖ 1
    (minresQ1Inv (chebApproxInv a qA hqA k ςmin ςmax) MtuInv).IsRieszPreconditioner
      (min ((1 - θ) * M⁻¹) c1U) (max ((1 + θ) * α⁻¹) c2U) :=
  minresQ1Inv_isRieszPreconditioner
    (chebApproxInv_isRieszPreconditioner ha_symm hqA_symm hα ha_coerc hqA hk hmin hminmax hspec)
    hMtu

/-- `minresQ2Inv` is an SPD Riesz preconditioner whenever `MtyInv`, `MtuInv` are SPD Riesz
preconditioners and `gForm` is symmetric and coercive (complete observation). -/
theorem minresQ2Inv_isRieszPreconditioner (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    {MtyInv : StrongDual ℝ Y →L[ℝ] Y} {c1Y c2Y : ℝ} (hMty : MtyInv.IsRieszPreconditioner c1Y c2Y)
    {MtuInv : StrongDual ℝ U →L[ℝ] U} {c1U c2U : ℝ} (hMtu : MtuInv.IsRieszPreconditioner c1U c2U)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    {α_g : ℝ} (hαg : 0 < α_g) (hg_coerc : ∀ y : Y, α_g * ‖y‖ * ‖y‖ ≤ gForm y y) :
    let MA := max ‖At.toContinuousLinearMap‖ 1
    let MAinv := max ‖At.symm.toContinuousLinearMap‖ 1
    let MG := max ‖gForm‖ 1
    (minresQ2Inv At hPRefl MtyInv MtuInv gForm).IsRieszPreconditioner
      (min c1Y (min c1U (α_g / MA ^ 2))) (max c2Y (max c2U (MG * MAinv ^ 2))) :=
  ocBlockDiagPrecond_isRieszPreconditioner hMty hMtu
    (minresQ2SchurInv_isRieszPreconditioner At hPRefl hg_symm hαg hg_coerc)

/-- **Incomplete-observation obstruction (lines 1209–1210)**: when `gForm` vanishes along a
nonzero direction `y₀ ≠ 0` (e.g. boundary/partial observation), `minresQ2Inv` fails to be an SPD
Riesz preconditioner for any `c₁, c₂ : ℝ`. -/
theorem minresQ2Inv_not_isRieszPreconditioner_of_degenerate_gForm
    (At : Y ≃L[ℝ] StrongDual ℝ P)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (MtyInv : StrongDual ℝ Y →L[ℝ] Y) (MtuInv : StrongDual ℝ U →L[ℝ] U)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} {y₀ : Y} (hy₀ : y₀ ≠ 0) (hg₀ : gForm y₀ y₀ = 0) :
    ∀ c₁ c₂ : ℝ, ¬ (minresQ2Inv At hPRefl MtyInv MtuInv gForm).IsRieszPreconditioner c₁ c₂ := by
  intro c₁ c₂ hRiesz
  let φP : StrongDual ℝ P := At y₀
  have hφP_ne : φP ≠ 0 := fun h0 ↦ hy₀ (At.injective (h0.trans (map_zero At).symm))
  let φ : StrongDual ℝ (WithLp 2 (WithLp 2 (Y × U) × P)) := ocDualL2Mk 0 0 φP
  have hnorm : ‖φ‖ ^ 2 = ‖φP‖ ^ 2 := by
    rw [norm_sq_strongDual_withLp_triple φ]
    simp [φ]
  have hφ_pos : 0 < ‖φ‖ ^ 2 := by
    rw [hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hφP_ne)
  have hlow := hRiesz.le_apply_self φ
  rw [minresQ2Inv_def, apply_ocBlockDiagPrecond] at hlow
  simp only [φ, ocDualL2Y_ocDualL2Mk, ocDualL2U_ocDualL2Mk, ocDualL2P_ocDualL2Mk,
    map_zero, add_zero, zero_add, apply_minresQ2SchurInv] at hlow
  have hsymm : At.symm φP = y₀ := At.symm_apply_apply y₀
  rw [hsymm, hg₀] at hlow
  nlinarith [hRiesz.pos_left]

end MinresQ1AndQ2Riesz

section NuRobustAndContrast

/-- **`ν`-robust Schur-complement surrogate operator (line 1215)**:
`Ã := A + ν^(-1/2) • (B ∘ E)` for embedding `E : Y →L[ℝ] U` and Tikhonov parameter `ν > 0`. -/
noncomputable def nuRobustApproxOp {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : Y →L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) (ν : ℝ) (E : Y →L[ℝ] U) :
    Y →L[ℝ] StrongDual ℝ P :=
  A + (ν ^ (-1 / 2 : ℝ)) • (B.comp E)

/-- Definitional unfolding of `Papers.arxiv_2012_01848.nuRobustApproxOp`. -/
theorem nuRobustApproxOp_def {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : Y →L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) (ν : ℝ) (E : Y →L[ℝ] U) :
    nuRobustApproxOp A B ν E = A + (ν ^ (-1 / 2 : ℝ)) • (B.comp E) := rfl

@[simp, grind =] theorem nuRobustApproxOp_apply {Y U P : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : Y →L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) (ν : ℝ) (E : Y →L[ℝ] U)
    (y : Y) (p : P) :
    nuRobustApproxOp A B ν E y p = A y p + ν ^ (-1 / 2 : ℝ) * B (E y) p := by
  simp [nuRobustApproxOp_def]

/-- When `P = Y`, `a : Y →L[ℝ] Y →L[ℝ] ℝ` is symmetric coercive (`α > 0`), `ν > 0`, and `B = E^*`
(`∀ u y, B u y = ⟪u, E y⟫_ℝ`), `nuRobustApproxOp a B ν E` is symmetric, strictly improves
quadratics by `ν^(-1/2) ‖E y‖²`, and is coercive on `Y`. -/
theorem nuRobustApproxOp_symm_coercive {Y U : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {a : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ y₁ y₂ : Y, a y₁ y₂ = a y₂ y₁) {α : ℝ} (hα : 0 < α)
    (ha_coerc : ∀ y : Y, α * ‖y‖ * ‖y‖ ≤ a y y) {ν : ℝ} (hν : 0 < ν)
    (E : Y →L[ℝ] U) (B : U →L[ℝ] StrongDual ℝ Y) (hB : ∀ u : U, ∀ y : Y, B u y = ⟪u, E y⟫_ℝ) :
    let At := nuRobustApproxOp a B ν E
    (∀ y₁ y₂ : Y, At y₁ y₂ = At y₂ y₁) ∧
      (∀ y : Y, At y y = a y y + ν ^ (-1 / 2 : ℝ) * ‖E y‖ ^ 2) ∧
      IsCoercive At := by
  dsimp only
  have hnu_nn : 0 ≤ ν ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hν.le _
  refine ⟨fun y₁ y₂ ↦ ?_, fun y ↦ ?_, ⟨α, hα, fun y ↦ ?_⟩⟩
  · change a y₁ y₂ + ν ^ (-1 / 2 : ℝ) * B (E y₁) y₂ =
      a y₂ y₁ + ν ^ (-1 / 2 : ℝ) * B (E y₂) y₁
    rw [ha_symm y₁ y₂, hB, hB, real_inner_comm]
  · change a y y + ν ^ (-1 / 2 : ℝ) * B (E y) y = _
    rw [hB, real_inner_self_eq_norm_sq]
  · have hquad : nuRobustApproxOp a B ν E y y = a y y + ν ^ (-1 / 2 : ℝ) * ‖E y‖ ^ 2 := by
      change a y y + ν ^ (-1 / 2 : ℝ) * B (E y) y = _
      rw [hB, real_inner_self_eq_norm_sq]
    rw [hquad]
    have h1 : α * ‖y‖ * ‖y‖ ≤ a y y := ha_coerc y
    have h2 : 0 ≤ ν ^ (-1 / 2 : ℝ) * ‖E y‖ ^ 2 := mul_nonneg hnu_nn (sq_nonneg _)
    linarith

/-- **Qualitative contrast between PDP and MINRES preconditioners (lines 1221–1223)**:
the constraint preconditioner `Q = ocPrecondQ At B Mtu` is indefinite on the full space
`(Y × U) × P` yet coercive on `ker (ocConstraint At B)`, whereas any MINRES preconditioner
satisfying `ContinuousLinearMap.IsRieszPreconditioner` is symmetric and strictly positive definite
on every nonzero dual functional. -/
theorem pdp_indefinite_precond_vs_minres_spd {Y U P : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Nontrivial P]
    (At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {Mtu : U →L[ℝ] U →L[ℝ] ℝ} (hMtu : IsCoercive Mtu)
    {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {M_minres : StrongDual ℝ W →L[ℝ] W} {c₁ c₂ : ℝ}
    (hMinres : M_minres.IsRieszPreconditioner c₁ c₂) :
    (∃ z₁ z₂ : (Y × U) × P, 0 < ocPrecondQ At B Mtu z₁ z₁ ∧ ocPrecondQ At B Mtu z₂ z₂ < 0) ∧
      IsCoercive ((ocPrecondMBilin (Y := Y) Mtu).bilinearComp
        (LinearMap.ker (ocConstraint At B).toLinearMap).subtypeL
        (LinearMap.ker (ocConstraint At B).toLinearMap).subtypeL) ∧
      (∀ φ ψ : StrongDual ℝ W, φ (M_minres ψ) = ψ (M_minres φ)) ∧
      (∀ φ : StrongDual ℝ W, φ ≠ 0 → 0 < φ (M_minres φ)) :=
  ⟨ocPrecondQ_indefinite At B Mtu, isCoercive_ocPrecondMBilin_ker At B hMtu, hMinres.symm,
    fun φ hφ ↦ by
      have hφ_ne : ‖φ‖ ≠ 0 := fun h0 ↦ hφ (ContinuousLinearMap.ext fun w ↦ by
        have hw := φ.le_opNorm w
        rw [h0, zero_mul] at hw
        exact norm_eq_zero.mp (le_antisymm hw (norm_nonneg _)))
      have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) hφ_ne.symm
      exact lt_of_lt_of_le (mul_pos hMinres.pos_left (sq_pos_of_pos hφ_pos))
        (hMinres.le_apply_self φ)⟩

end NuRobustAndContrast

end MinresComparison

/-! ### Section 3: Joint Infinite-Dimensional `lp 2` Witness -/

section InfiniteDimWitness

private abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def lpBasisVec (m : ℕ) : LpTwo := lp.single 2 m (1 : ℝ)

private lemma inner_lpBasisVec_left (m : ℕ) (x : LpTwo) : ⟪lpBasisVec m, x⟫_ℝ = x m := by
  rw [lp.inner_eq_tsum]
  refine HasSum.tsum_eq ?_
  have heq : (fun j : ℕ ↦ ⟪(lpBasisVec m j : ℝ), x j⟫_ℝ) =
      fun j : ℕ ↦ if j = m then x m else 0 :=
    funext fun j ↦ by by_cases hj : j = m <;> simp [lpBasisVec, hj]
  rw [heq]
  exact hasSum_ite_eq m (x m)

private lemma inner_lpBasisVec_self (m j : ℕ) :
    ⟪lpBasisVec m, lpBasisVec j⟫_ℝ = if m = j then 1 else 0 := by
  rw [inner_lpBasisVec_left]
  by_cases h : m = j <;> simp [lpBasisVec, h]

/-- **Joint infinite-dimensional `lp 2` witness** simultaneously certifying Sections 5.2, 5.3, and
6.1 (`arXiv:2012.01848`): Chebyshev `chebApproxEquiv`, end-to-end linear convergence of
`pdpOCIterate` to the exact KKT solution, `minresQ1Inv` & `minresQ2Inv` SPD Riesz bounds under
complete observation vs. failure under rank-1 incomplete observation, `nuRobustApproxOp`
coercivity, and indefiniteness of `ocPrecondQ` on the full space vs. MINRES SPD. -/
theorem exists_minres_cheb_pdp_lp_two_witness :
    let Y := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (a qA : Y →L[ℝ] Y →L[ℝ] ℝ) (ha_symm : ∀ y₁ y₂, a y₁ y₂ = a y₂ y₁)
      (hqA_symm : ∀ y₁ y₂, qA y₁ y₂ = qA y₂ y₁) (ha : IsCoercive a) (hqA : IsCoercive qA)
      (hspec : ∀ y : Y, 1 * qA y y ≤ a y y ∧ a y y ≤ 3 * qA y y)
      (A : Y ≃L[ℝ] StrongDual ℝ Y) (B : Y →L[ℝ] StrongDual ℝ Y)
      (gRank1 gFull : Y →L[ℝ] Y →L[ℝ] ℝ) (hgFull_symm : ∀ y₁ y₂, gFull y₁ y₂ = gFull y₂ y₁)
      (hgFull_psd : ∀ y : Y, 0 ≤ gFull y y) (kCheb : ℕ) (hk : 1 ≤ kCheb),
      ¬ FiniteDimensional ℝ Y ∧
      (∀ c₁ c₂ : ℝ, ¬ (minresQ2Inv A (surjective_inclusionInDoubleDual_of_innerProductSpace Y)
        ((InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        ((InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        gRank1).IsRieszPreconditioner c₁ c₂) ∧
      (∃ c1Q1 c2Q1 c1Q2 c2Q2 : ℝ,
        (minresQ1Inv (chebApproxInv a qA hqA kCheb 1 3)
          ((InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
        ).IsRieszPreconditioner c1Q1 c2Q1 ∧
        (minresQ2Inv A (surjective_inclusionInDoubleDual_of_innerProductSpace Y)
          ((InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
          ((InnerProductSpace.toDual ℝ Y).symm.toContinuousLinearEquiv.toContinuousLinearMap)
          gFull).IsRieszPreconditioner c1Q2 c2Q2) ∧
      IsCoercive (nuRobustApproxOp a B (1 / 2 : ℝ) (ContinuousLinearMap.id ℝ Y)) ∧
      (∃ z₁ z₂ : (Y × Y) × Y,
        0 < ocPrecondQ A B (innerSL ℝ) z₁ z₁ ∧ ocPrecondQ A B (innerSL ℝ) z₂ z₂ < 0) ∧
      (∀ (s_x : StrongDual ℝ (Y × Y)) (j : ℕ),
        let At := chebApproxEquiv ha_symm hqA_symm ha hqA hk one_pos (by norm_num : (1 : ℝ) < 3)
          hspec
        let hYRefl := surjective_inclusionInDoubleDual_of_innerProductSpace Y
        let xStar := ((ocSaddleEquiv A B hgFull_psd one_pos hYRefl).symm (s_x.coprod 0)).1
        let x := pdpOCIterate A At B gFull hgFull_psd one_pos hYRefl s_x 0 0
        let ε : ℝ := 1 * 1 * (1 / 5)
        let κ := (1 + ε / Real.sqrt 1 + ε ^ 2 / 1) ^ 2
        ((κ - 1) / (κ + 1) < 1) ∧
          Real.sqrt (ocMBilin gFull 1 (x j - xStar) (x j - xStar)) ≤
            ((κ - 1) / (κ + 1)) ^ j *
              Real.sqrt (ocMBilin gFull 1 (0 - xStar) (0 - xStar))) := by
  dsimp only
  let Y := lp (fun _ : ℕ ↦ ℝ) 2
  let e₀ : Y := lpBasisVec 0
  let e₁ : Y := lpBasisVec 1
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := inner_lpBasisVec_self 0 0
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasisVec_self 1 1
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := inner_lpBasisVec_self 0 1
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := inner_lpBasisVec_self 1 0
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hv := h0 ▸ h11
    rw [inner_zero_left] at hv
    exact zero_ne_one hv
  have hinf : ¬ FiniteDimensional ℝ Y := fun _ ↦ by
    have ho : Orthonormal ℝ lpBasisVec := orthonormal_iff_ite.mpr inner_lpBasisVec_self
    exact not_lt_of_ge (by simpa using ho.linearIndependent.cardinal_le_rank)
      (Module.rank_lt_aleph0 ℝ Y)
  let qA : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  let a : Y →L[ℝ] Y →L[ℝ] ℝ :=
    qA + (innerSL ℝ e₁).smulRight (innerSL ℝ e₁) +
      (2 : ℝ) • ((innerSL ℝ e₀).smulRight (innerSL ℝ e₀))
  have ha_apply : ∀ u v : Y,
      a u v = ⟪u, v⟫_ℝ + ⟪e₁, u⟫_ℝ * ⟪e₁, v⟫_ℝ + 2 * (⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ) := fun u v ↦ by
    dsimp only [a, qA]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [innerSL_apply_apply]
  have ha_symm : ∀ y₁ y₂ : Y, a y₁ y₂ = a y₂ y₁ := fun y₁ y₂ ↦ by
    rw [ha_apply, ha_apply, real_inner_comm y₂ y₁]; ring
  have hqA_symm : ∀ y₁ y₂ : Y, qA y₁ y₂ = qA y₂ y₁ := fun y₁ y₂ ↦ real_inner_comm y₂ y₁
  have ha_coerc : ∀ y : Y, 1 * ‖y‖ * ‖y‖ ≤ a y y := fun y ↦ by
    rw [ha_apply, one_mul, ← sq, ← real_inner_self_eq_norm_sq]
    nlinarith [mul_self_nonneg ⟪e₁, y⟫_ℝ, mul_self_nonneg ⟪e₀, y⟫_ℝ]
  have ha : IsCoercive a := ⟨1, one_pos, ha_coerc⟩
  have hqA : IsCoercive qA := ⟨1, one_pos, fun y ↦ by
    dsimp only [qA]
    rw [one_mul, ← sq, innerSL_apply_apply, real_inner_self_eq_norm_sq]⟩
  have hspec : ∀ y : Y, 1 * qA y y ≤ a y y ∧ a y y ≤ 3 * qA y y := fun y ↦ by
    rw [ha_apply, show qA = innerSL ℝ from rfl, innerSL_apply_apply]
    have hbessel : ⟪e₀, y⟫_ℝ ^ 2 + ⟪e₁, y⟫_ℝ ^ 2 ≤ ⟪y, y⟫_ℝ := by
      let r : Y := y - ⟪e₀, y⟫_ℝ • e₀ - ⟪e₁, y⟫_ℝ • e₁
      have hr_nn : 0 ≤ ⟪r, r⟫_ℝ := real_inner_self_nonneg
      have hr_exp : ⟪r, r⟫_ℝ = ⟪y, y⟫_ℝ - ⟪e₀, y⟫_ℝ ^ 2 - ⟪e₁, y⟫_ℝ ^ 2 := by
        dsimp only [r]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, h00, h11, h01, h10, real_inner_comm y e₀, real_inner_comm y e₁]
        ring
      linarith
    constructor <;> nlinarith [mul_self_nonneg ⟪e₁, y⟫_ℝ, mul_self_nonneg ⟪e₀, y⟫_ℝ]
  let A : Y ≃L[ℝ] StrongDual ℝ Y :=
    ha.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
  have hA : ∀ y v : Y, A y v = a y v := fun y v ↦ by
    change ((InnerProductSpace.toDual ℝ Y) (ha.continuousLinearEquivOfBilin y)) v = a y v
    rw [InnerProductSpace.toDual_apply_apply, ha.continuousLinearEquivOfBilin_apply]
  let B : Y →L[ℝ] StrongDual ℝ Y := innerSL ℝ
  let gRank1 : Y →L[ℝ] Y →L[ℝ] ℝ := (innerSL ℝ e₀).smulRight (innerSL ℝ e₀)
  let gFull : Y →L[ℝ] Y →L[ℝ] ℝ := innerSL ℝ
  have hgFull_symm : ∀ y₁ y₂ : Y, gFull y₁ y₂ = gFull y₂ y₁ := fun y₁ y₂ ↦ real_inner_comm y₂ y₁
  have hgFull_psd : ∀ y : Y, 0 ≤ gFull y y := fun y ↦ by
    change 0 ≤ ⟪y, y⟫_ℝ; exact real_inner_self_nonneg
  have hgFull_coerc : ∀ y : Y, 1 * ‖y‖ * ‖y‖ ≤ gFull y y := fun y ↦ by
    change 1 * ‖y‖ * ‖y‖ ≤ ⟪y, y⟫_ℝ
    rw [one_mul, ← sq, real_inner_self_eq_norm_sq]
  have hAG : ∀ y : Y, gSeminorm gFull y ≤ 1 * ellipticEnergyNorm a y := fun y ↦ by
    rw [one_mul, gSeminorm_def, ellipticEnergyNorm_def]
    refine Real.sqrt_le_sqrt ?_
    simpa [qA] using (hspec y).1
  have hSA : ∀ u : Y, ellipticEnergyNorm a (controlToState A B u) ≤ 1 * ‖u‖ := fun u ↦ by
    set s := controlToState A B u
    have has : a s s = ⟪u, s⟫_ℝ := by
      have hAs : A s = B u := A.apply_symm_apply (B u)
      have hAss := DFunLike.congr_fun hAs s
      rw [hA s s] at hAss
      dsimp only [B] at hAss
      rw [innerSL_apply_apply] at hAss
      exact hAss
    have hnorm_sq : ‖s‖ ^ 2 ≤ ‖u‖ * ‖s‖ := by
      calc ‖s‖ ^ 2 = 1 * ‖s‖ * ‖s‖ := by ring
        _ ≤ a s s := ha_coerc s
        _ = ⟪u, s⟫_ℝ := has
        _ ≤ |⟪u, s⟫_ℝ| := le_abs_self _
        _ ≤ ‖u‖ * ‖s‖ := abs_real_inner_le_norm u s
    have hs_le : ‖s‖ ≤ ‖u‖ := by
      rcases eq_or_lt_of_le (norm_nonneg s) with hs0 | hspos
      · rw [← hs0]; exact norm_nonneg u
      · nlinarith
    have ha_le : a s s ≤ ‖u‖ ^ 2 := by
      calc a s s = ⟪u, s⟫_ℝ := has
        _ ≤ ‖u‖ * ‖s‖ := (le_abs_self _).trans (abs_real_inner_le_norm u s)
        _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left hs_le (norm_nonneg u)
        _ = ‖u‖ ^ 2 := by ring
    rw [one_mul, ellipticEnergyNorm_def, ← Real.sqrt_sq (norm_nonneg u)]
    exact Real.sqrt_le_sqrt ha_le
  have hRank1_zero : gRank1 e₁ e₁ = 0 := by
    simp [gRank1, h01]
  have hNontriv : Nontrivial Y := ⟨⟨e₁, 0, he₁_ne⟩⟩
  have hR_nu := nuRobustApproxOp_symm_coercive ha_symm one_pos ha_coerc
    (by norm_num : (0 : ℝ) < 1 / 2) (ContinuousLinearMap.id ℝ Y) B (fun _ _ ↦ rfl)
  have hC0 : ocConstraint A B (0 : Y × Y) = 0 := map_zero _
  obtain ⟨kCheb, hk, hkLeast, _⟩ := pdpOC_cheb_end_to_end_convergence A B ha_symm hqA_symm ha hqA
    hA one_pos (by norm_num : (1 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1 / 5) hspec
    hgFull_symm hgFull_psd one_pos zero_le_one zero_le_one hAG hSA (0 : StrongDual ℝ (Y × Y)) hC0 0
  have hQ1 := minresQ1Inv_cheb_isRieszPreconditioner ha_symm hqA_symm one_pos ha_coerc hqA hk
    one_pos (by norm_num : (1 : ℝ) < 3) hspec
    (ContinuousLinearMap.isRieszPreconditioner_toDual_symm (W := Y))
  have hQ2 := minresQ2Inv_isRieszPreconditioner A
    (surjective_inclusionInDoubleDual_of_innerProductSpace Y)
    (ContinuousLinearMap.isRieszPreconditioner_toDual_symm (W := Y))
    (ContinuousLinearMap.isRieszPreconditioner_toDual_symm (W := Y)) hgFull_symm one_pos
    hgFull_coerc
  refine ⟨a, qA, ha_symm, hqA_symm, ha, hqA, hspec, A, B, gRank1, gFull, hgFull_symm,
    hgFull_psd, kCheb, hk, hinf, ?_, ⟨_, _, _, _, hQ1, hQ2⟩, hR_nu.2.2, ?_, fun s_x j ↦ ?_⟩
  · exact minresQ2Inv_not_isRieszPreconditioner_of_degenerate_gForm A
      (surjective_inclusionInDoubleDual_of_innerProductSpace Y) _ _ he₁_ne hRank1_zero
  · let _ := hNontriv
    exact ocPrecondQ_indefinite A B (innerSL ℝ)
  · refine ⟨by norm_num, ?_⟩
    set At := chebApproxEquiv ha_symm hqA_symm ha hqA hk one_pos (by norm_num : (1 : ℝ) < 3)
      hspec
    have hrel : ∀ u : Y, ellipticEnergyNorm a (controlToState At B u - controlToState A B u) ≤
        (1 / 5 : ℝ) * ellipticEnergyNorm a (controlToState A B u) := by
      have hle := chebApproxEquiv_controlToState_sub_le ha_symm hqA_symm ha hqA hk one_pos
        (by norm_num : (1 : ℝ) < 3) hspec A hA B
      intro u
      exact (hle u).trans (mul_le_mul_of_nonneg_right hkLeast.1.2 (ellipticEnergyNorm_nonneg a _))
    exact pdpOC_converges_to_ocSaddle A At B a hgFull_symm hgFull_psd one_pos zero_le_one
      zero_le_one (by norm_num) (surjective_inclusionInDoubleDual_of_innerProductSpace Y)
      hAG hSA hrel s_x hC0 0 j

end InfiniteDimWitness

end Papers.arxiv_2012_01848
