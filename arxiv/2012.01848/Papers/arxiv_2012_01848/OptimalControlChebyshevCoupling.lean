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

public import Papers.arxiv_2012_01848.EllipticChebyshev
public import Papers.arxiv_2012_01848.LanczosSpectrum
public import Papers.arxiv_2012_01848.OptimalControlPDP

/-!
# Accuracy Matching and End-to-End Chebyshev–PDP Coupling

Infinite-dimensional Banach/Hilbert-space formalization of Sections 5.2 (accuracy matching) and
6.1 (Chebyshev–PDP and Lanczos–Chebyshev coupling) of Schiela, Stöcklein, and Weiser, *A primal
dual projection algorithm for efficient constraint preconditioning* (`arXiv:2012.01848`):

1. **Accuracy matching & KKT–PDP solution identification (Section 5.2, lines 1169–1188)**:
   - `Papers.arxiv_2012_01848.gSeminorm_controlToState_sub_le` and
     `Papers.arxiv_2012_01848.exists_energy_continuity_constants`: relative-error transfer
     `‖(S̃ - S) u‖_G ≤ C_{A,G} C_{S,A} Λ_{Ã} ‖u‖` from elliptic energy accuracy `Λ_{Ã}`.
   - `Papers.arxiv_2012_01848.pdpOC_linear_convergence_of_energy_rel`: direct Algorithm 5
     (`alg:PDPOC`) convergence bound driven by relative energy tolerance `Λ_{Ã}`.
   - `Papers.arxiv_2012_01848.pdpOpt_oc_eq_ocSaddleEquiv_symm_fst` and
     `Papers.arxiv_2012_01848.pdpOC_converges_to_ocSaddle`: identifying the PDP limit `x_*`
     with the exact primal component of `(ocSaddleEquiv ...).symm (s_x.coprod 0)`.
2. **End-to-end Chebyshev–PDP and Lanczos–Chebyshev coupling (Section 6.1, lines 1225–1267)**:
   - `Papers.arxiv_2012_01848.chebApproxEquiv`: topological linear isomorphism
     `Y ≃L[ℝ] StrongDual ℝ Y` inverting `chebApproxInv a qA hqA k ςmin ςmax` for all `1 ≤ k` and
     `0 < ςmin < ςmax`.
   - `Papers.arxiv_2012_01848.pdpOC_cheb_end_to_end_convergence` and
     `Papers.arxiv_2012_01848.pdpOC_cheb_lanczos_matrix_convergence`: minimal Chebyshev step
     count `k ≥ 1` guaranteeing Algorithm 5 convergence on Hilbert spaces and `EuclideanSpace ℝ n`.

## Main declarations

- `Papers.arxiv_2012_01848.gSeminorm_controlToState_sub_le`,
  `Papers.arxiv_2012_01848.exists_energy_continuity_constants`,
  `Papers.arxiv_2012_01848.pdpOC_linear_convergence_of_energy_rel`,
  `Papers.arxiv_2012_01848.pdpOpt_oc_eq_ocSaddleEquiv_symm_fst`,
  `Papers.arxiv_2012_01848.pdpOC_converges_to_ocSaddle`.
- `Papers.arxiv_2012_01848.abs_bilin_le_ellipticEnergyNorm_mul`,
  `Papers.arxiv_2012_01848.chebyshev_factor_lt_one`,
  `Papers.arxiv_2012_01848.isCoercive_bilinComp_one_sub_cheb`,
  `Papers.arxiv_2012_01848.chebApproxEquiv`,
  `Papers.arxiv_2012_01848.chebApproxEquiv_def`,
  `Papers.arxiv_2012_01848.chebApproxEquiv_symm_eq`,
  `Papers.arxiv_2012_01848.chebApproxEquiv_symm_apply`,
  `Papers.arxiv_2012_01848.chebApproxEquiv_controlToState_sub_le`,
  `Papers.arxiv_2012_01848.pdpOC_cheb_end_to_end_convergence`,
  `Papers.arxiv_2012_01848.pdpOC_cheb_lanczos_matrix_convergence`.

## Source correspondence

Read against `paper_arxiv.tex`, Sections 5.2 and 6.1:
- Section 5.2 accuracy matching (lines 1169–1188):
  `Papers.arxiv_2012_01848.gSeminorm_controlToState_sub_le`,
  `Papers.arxiv_2012_01848.exists_energy_continuity_constants`,
  `Papers.arxiv_2012_01848.pdpOC_linear_convergence_of_energy_rel`,
  `Papers.arxiv_2012_01848.pdpOpt_oc_eq_ocSaddleEquiv_symm_fst`,
  `Papers.arxiv_2012_01848.pdpOC_converges_to_ocSaddle`.
- Section 6.1 Chebyshev–PDP and Lanczos–Chebyshev coupling (lines 1225–1267):
  `Papers.arxiv_2012_01848.chebApproxEquiv*`,
  `Papers.arxiv_2012_01848.pdpOC_cheb_end_to_end_convergence`,
  `Papers.arxiv_2012_01848.pdpOC_cheb_lanczos_matrix_convergence`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization

/-! ### Section 1: Accuracy Matching and KKT–PDP Solution Equivalence (Lines 1169–1188) -/

section AccuracyMatchingAndSolutionEquivalence

section AccuracyMatching

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Accuracy matching (line 1185)**: from continuity `‖y‖_G ≤ C_{A,G} ‖y‖_a`,
`‖S u‖_a ≤ C_{S,A} ‖u‖`, and relative energy accuracy `‖(S̃ - S) u‖_a ≤ Λ_{Ã} ‖S u‖_a`, the
control-to-state error in `G`-seminorm satisfies `‖(S̃ - S) u‖_G ≤ (C_{A,G} C_{S,A} Λ_{Ã}) ‖u‖`. -/
theorem gSeminorm_controlToState_sub_le
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (a gForm : Y →L[ℝ] Y →L[ℝ] ℝ) {C_AG C_SA Λ_At : ℝ}
    (hCAG : 0 ≤ C_AG) (hΛ : 0 ≤ Λ_At)
    (hAG : ∀ y : Y, gSeminorm gForm y ≤ C_AG * ellipticEnergyNorm a y)
    (hSA : ∀ u : U, ellipticEnergyNorm a (controlToState A B u) ≤ C_SA * ‖u‖)
    (hrel : ∀ u : U,
      ellipticEnergyNorm a (controlToState At B u - controlToState A B u) ≤
        Λ_At * ellipticEnergyNorm a (controlToState A B u))
    (u : U) :
    gSeminorm gForm (controlToState At B u - controlToState A B u) ≤
      (C_AG * C_SA * Λ_At) * ‖u‖ := by
  calc gSeminorm gForm (controlToState At B u - controlToState A B u)
      ≤ C_AG * ellipticEnergyNorm a (controlToState At B u - controlToState A B u) := hAG _
    _ ≤ C_AG * (Λ_At * ellipticEnergyNorm a (controlToState A B u)) :=
        mul_le_mul_of_nonneg_left (hrel u) hCAG
    _ = (C_AG * Λ_At) * ellipticEnergyNorm a (controlToState A B u) := by ring
    _ ≤ (C_AG * Λ_At) * (C_SA * ‖u‖) :=
        mul_le_mul_of_nonneg_left (hSA u) (mul_nonneg hCAG hΛ)
    _ = (C_AG * C_SA * Λ_At) * ‖u‖ := by ring

/-- When `a` is coercive on `Y`, explicit continuity constants `C_{A,G}` and `C_{S,A}` exist
canonically from `‖gForm‖`, the coercivity constant of `a`, `‖a‖`, and `‖controlToState A B‖`. -/
theorem exists_energy_continuity_constants
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {a : Y →L[ℝ] Y →L[ℝ] ℝ} (ha : IsCoercive a) (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) :
    ∃ C_AG C_SA : ℝ, 0 ≤ C_AG ∧ 0 ≤ C_SA ∧
      (∀ y : Y, gSeminorm gForm y ≤ C_AG * ellipticEnergyNorm a y) ∧
      (∀ u : U, ellipticEnergyNorm a (controlToState A B u) ≤ C_SA * ‖u‖) := by
  rcases ha with ⟨α, hα, hcoerc⟩
  refine ⟨Real.sqrt ‖gForm‖ / Real.sqrt α, Real.sqrt ‖a‖ * ‖controlToState A B‖,
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), fun y ↦ ?_, fun u ↦ ?_⟩
  · have hg : gForm y y ≤ ‖gForm‖ * ‖y‖ ^ 2 := by
      have h := (le_abs_self (gForm y y)).trans
        (by simpa [Real.norm_eq_abs] using gForm.le_opNorm₂ y y)
      nlinarith
    have ha_y : α * ‖y‖ ^ 2 ≤ a y y := by
      have h := hcoerc y; nlinarith
    have hg_sqrt : gSeminorm gForm y ≤ Real.sqrt ‖gForm‖ * ‖y‖ := by
      rw [gSeminorm_def, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
      exact hg
    have ha_sqrt : Real.sqrt α * ‖y‖ ≤ ellipticEnergyNorm a y := by
      rw [ellipticEnergyNorm_def,
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg y))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hα.le]
      exact ha_y
    have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    calc gSeminorm gForm y ≤ Real.sqrt ‖gForm‖ * ‖y‖ := hg_sqrt
      _ = (Real.sqrt ‖gForm‖ / Real.sqrt α) * (Real.sqrt α * ‖y‖) := by
          field_simp [hsqrtα.ne']
      _ ≤ (Real.sqrt ‖gForm‖ / Real.sqrt α) * ellipticEnergyNorm a y :=
          mul_le_mul_of_nonneg_left ha_sqrt (div_nonneg (Real.sqrt_nonneg _) hsqrtα.le)
  · set S := controlToState A B
    have ha_Su : a (S u) (S u) ≤ ‖a‖ * (‖S‖ * ‖u‖) ^ 2 := by
      have h := (le_abs_self (a (S u) (S u))).trans
        (by simpa [Real.norm_eq_abs] using a.le_opNorm₂ (S u) (S u))
      have hSu : ‖S u‖ ^ 2 ≤ (‖S‖ * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm u) 2
      nlinarith [norm_nonneg a]
    rw [ellipticEnergyNorm_def,
      ← Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg S))
        (norm_nonneg u))]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc, mul_pow, Real.sq_sqrt (norm_nonneg _)]
    exact ha_Su

end AccuracyMatching

section PDPSaddleSolutionEquivalence

variable {Y U P : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Accuracy-matched linear convergence of Algorithm 5 (`alg:PDPOC`)**: combining
`gSeminorm_controlToState_sub_le` and `pdpOC_linear_convergence` yields geometric decay with
`ε = C_{A,G} C_{S,A} Λ_{Ã}`. -/
theorem pdpOC_linear_convergence_of_energy_rel
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (a : Y →L[ℝ] Y →L[ℝ] ℝ) {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν C_AG C_SA Λ_At : ℝ}
    (hν : 0 < ν) (hCAG : 0 ≤ C_AG) (hCSA : 0 ≤ C_SA) (hΛ : 0 ≤ Λ_At)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (hAG : ∀ y : Y, gSeminorm gForm y ≤ C_AG * ellipticEnergyNorm a y)
    (hSA : ∀ u : U, ellipticEnergyNorm a (controlToState A B u) ≤ C_SA * ‖u‖)
    (hrel : ∀ u : U,
      ellipticEnergyNorm a (controlToState At B u - controlToState A B u) ≤
        Λ_At * ellipticEnergyNorm a (controlToState A B u))
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : P) (k : ℕ) :
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
    let P_op := ocPrimalProjL2 A B
    let xStar := e (pdpOpt (LinearMap.range P_op.toLinearMap) (-s_x.comp e.toContinuousLinearMap)
      (ocMBilinL2 gForm ν) (isClosed_range_of_proj (ocPrimalProjL2_idem A B))
      (range_ocPrimalProjL2_eq_ker A B ▸ isCoercive_ocMBilinL2_ker A B hg_psd hν)
      (WithLp.toLp 2 x₀))
    let x := pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀
    let ε := C_AG * C_SA * Λ_At
    let κ := (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2
    Real.sqrt (ocMBilin gForm ν (x k - xStar) (x k - xStar)) ≤
      ((κ - 1) / (κ + 1)) ^ k * Real.sqrt (ocMBilin gForm ν (x₀ - xStar) (x₀ - xStar)) :=
  pdpOC_linear_convergence A At B hg_symm hg_psd hν
    (mul_nonneg (mul_nonneg hCAG hCSA) hΛ) hPRefl
    (gSeminorm_controlToState_sub_le A At B a gForm hCAG hΛ hAG hSA hrel) s_x hx₀ p₀ k

/-- **KKT–PDP Primal Solution Identification**: for any feasible `x₀` (`ocConstraint A B x₀ = 0`),
the PDP optimal target `xStar = pdpOpt ... (WithLp.toLp 2 x₀)` equals the primal component of the
unique KKT saddle-point solution `(ocSaddleEquiv A B hg_psd hν hPRefl).symm (s_x.coprod 0)`. -/
theorem pdpOpt_oc_eq_ocSaddleEquiv_symm_fst
    (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0) :
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
    let P_op := ocPrimalProjL2 A B
    e (pdpOpt (LinearMap.range P_op.toLinearMap) (-s_x.comp e.toContinuousLinearMap)
      (ocMBilinL2 gForm ν) (isClosed_range_of_proj (ocPrimalProjL2_idem A B))
      (range_ocPrimalProjL2_eq_ker A B ▸ isCoercive_ocMBilinL2_ker A B hg_psd hν)
      (WithLp.toLp 2 x₀)) =
      ((ocSaddleEquiv A B hg_psd hν hPRefl).symm (s_x.coprod 0)).1 := by
  dsimp only
  set e := WithLp.prodContinuousLinearEquiv 2 ℝ Y U
  set b : WithLp 2 (Y × U) →L[ℝ] WithLp 2 (Y × U) →L[ℝ] ℝ := ocMBilinL2 gForm ν
  set ℓ₀ := -s_x.comp e.toContinuousLinearMap
  have hV : IsClosed ((LinearMap.range (ocPrimalProjL2 A B).toLinearMap) :
      Set (WithLp 2 (Y × U))) :=
    isClosed_range_of_proj (ocPrimalProjL2_idem A B)
  have hbV : IsCoercive (b.bilinearComp
      (LinearMap.range (ocPrimalProjL2 A B).toLinearMap).subtypeL
      (LinearMap.range (ocPrimalProjL2 A B).toLinearMap).subtypeL) :=
    range_ocPrimalProjL2_eq_ker A B ▸ isCoercive_ocMBilinL2_ker A B hg_psd hν
  have hb_symm : ∀ u v : WithLp 2 (Y × U), b u v = b v u := fun u v ↦ by
    simp only [b, ocMBilinL2_apply, hg_symm u.fst v.fst, real_inner_comm u.snd v.snd]
  have hpsd : ∀ v ∈ LinearMap.range (ocPrimalProjL2 A B).toLinearMap, 0 ≤ b v v := fun v hv ↦ by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨v, hv⟩
  set zStar := (ocSaddleEquiv A B hg_psd hν hPRefl).symm (s_x.coprod (0 : StrongDual ℝ P))
  have hz : ocSaddleOp A B gForm ν zStar = s_x.coprod (0 : StrongDual ℝ P) :=
    (ocSaddleEquiv A B hg_psd hν hPRefl).apply_symm_apply _
  have hCz : ocConstraint A B zStar.1 = 0 := ContinuousLinearMap.ext fun p ↦ by
    have hp := DFunLike.congr_fun hz ((0, 0), p)
    have h0 : ((0 : Y), (0 : U)) = 0 := rfl
    simp only [ocSaddleOp_apply, ContinuousLinearMap.coprod_apply, h0, map_zero,
      zero_apply, zero_add] at hp
    exact hp
  have hx₀_V : WithLp.toLp 2 x₀ ∈ LinearMap.range (ocPrimalProjL2 A B).toLinearMap := by
    rw [range_ocPrimalProjL2_eq_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hx₀
  have hz_V : WithLp.toLp 2 zStar.1 ∈ LinearMap.range (ocPrimalProjL2 A B).toLinearMap := by
    rw [range_ocPrimalProjL2_eq_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact hCz
  have hmin : IsMinOn (bilinQuadratic 0 ℓ₀ b)
      {x : WithLp 2 (Y × U) |
        x - WithLp.toLp 2 x₀ ∈ LinearMap.range (ocPrimalProjL2 A B).toLinearMap}
      (WithLp.toLp 2 zStar.1) := by
    rw [isMinOn_bilinQuadratic_affine_iff 0 ℓ₀ hb_symm hpsd (Submodule.sub_mem _ hz_V hx₀_V)]
    intro v hv
    have hv_ker : ocConstraint A B (e v) = 0 := by
      rw [range_ocPrimalProjL2_eq_ker] at hv
      exact hv
    have hvev := DFunLike.congr_fun hz (e v, 0)
    rw [ocSaddleOp_apply, ContinuousLinearMap.coprod_apply] at hvev
    simp only [hv_ker, map_zero, zero_apply, add_zero] at hvev
    change -s_x (e v) + ocMBilin gForm ν zStar.1 (e v) = 0
    linarith
  have heq : WithLp.toLp 2 zStar.1 =
      pdpOpt (LinearMap.range (ocPrimalProjL2 A B).toLinearMap) ℓ₀ b hV hbV
        (WithLp.toLp 2 x₀) :=
    (eq_pdpOpt_iff 0 ℓ₀ hb_symm hV hbV (WithLp.toLp 2 x₀) (WithLp.toLp 2 zStar.1)).mp
      ⟨Submodule.sub_mem _ hz_V hx₀_V, hmin⟩
  exact congrArg e heq.symm

/-- **Convergence of Algorithm 5 to the exact KKT optimal control solution**: directly combines
`pdpOC_linear_convergence_of_energy_rel` with `pdpOpt_oc_eq_ocSaddleEquiv_symm_fst`. -/
theorem pdpOC_converges_to_ocSaddle
    (A At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (a : Y →L[ℝ] Y →L[ℝ] ℝ) {gForm : Y →L[ℝ] Y →L[ℝ] ℝ}
    (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν C_AG C_SA Λ_At : ℝ}
    (hν : 0 < ν) (hCAG : 0 ≤ C_AG) (hCSA : 0 ≤ C_SA) (hΛ : 0 ≤ Λ_At)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (hAG : ∀ y : Y, gSeminorm gForm y ≤ C_AG * ellipticEnergyNorm a y)
    (hSA : ∀ u : U, ellipticEnergyNorm a (controlToState A B u) ≤ C_SA * ‖u‖)
    (hrel : ∀ u : U,
      ellipticEnergyNorm a (controlToState At B u - controlToState A B u) ≤
        Λ_At * ellipticEnergyNorm a (controlToState A B u))
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : P) (k : ℕ) :
    let xStar := ((ocSaddleEquiv A B hg_psd hν hPRefl).symm (s_x.coprod 0)).1
    let x := pdpOCIterate A At B gForm hg_psd hν hPRefl s_x x₀ p₀
    let ε := C_AG * C_SA * Λ_At
    let κ := (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2
    Real.sqrt (ocMBilin gForm ν (x k - xStar) (x k - xStar)) ≤
      ((κ - 1) / (κ + 1)) ^ k * Real.sqrt (ocMBilin gForm ν (x₀ - xStar) (x₀ - xStar)) := by
  dsimp only
  rw [← pdpOpt_oc_eq_ocSaddleEquiv_symm_fst A B hg_symm hg_psd hν hPRefl s_x hx₀]
  exact pdpOC_linear_convergence_of_energy_rel A At B a hg_symm hg_psd hν hCAG hCSA hΛ
    hPRefl hAG hSA hrel s_x hx₀ p₀ k

end PDPSaddleSolutionEquivalence

end AccuracyMatchingAndSolutionEquivalence

/-! ### Section 2: Chebyshev Invertibility & End-to-End PDP Coupling (Section 6.1) -/

section ChebyshevPDPCoupling

section BilinearCauchySchwarz

variable {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Cauchy–Schwarz inequality `|a u v| ≤ ‖u‖_a ‖v‖_a` for any symmetric positive semidefinite
continuous bilinear form `a : Y →L[ℝ] Y →L[ℝ] ℝ`. -/
theorem abs_bilin_le_ellipticEnergyNorm_mul {a : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (ha_nn : ∀ y : Y, 0 ≤ a y y) (u v : Y) :
    |a u v| ≤ ellipticEnergyNorm a u * ellipticEnergyNorm a v := by
  have htri : (a u v) ^ 2 ≤ a u u * a v v := by
    rcases eq_or_lt_of_le (ha_nn v) with hvv0 | hvvpos
    · have h0 : a u v = 0 := by
        by_contra hne
        have hnn := ha_nn (u + ((-a u u - 1) / (2 * a u v)) • v)
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ha_symm v u, ← hvv0,
          mul_zero, add_zero] at hnn
        have hc : a u u + 2 * ((-a u u - 1) / (2 * a u v)) * a u v = -1 := by
          field_simp [hne]; ring
        linarith
      rw [h0, ← hvv0]; simp
    · have hnn := ha_nn (a v v • u - a u v • v)
      have hexp : a (a v v • u - a u v • v) (a v v • u - a u v • v) =
          a v v * (a u u * a v v - (a u v) ^ 2) := by
        simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, ha_symm v u]; ring
      rw [hexp] at hnn
      linarith [nonneg_of_mul_nonneg_right hnn hvvpos]
  rw [← Real.sqrt_sq_eq_abs (a u v),
    ← Real.sqrt_sq (mul_nonneg (ellipticEnergyNorm_nonneg a u) (ellipticEnergyNorm_nonneg a v)),
    mul_pow, ellipticEnergyNorm_sq ha_nn u, ellipticEnergyNorm_sq ha_nn v]
  exact Real.sqrt_le_sqrt htri

end BilinearCauchySchwarz

/-- Whenever `1 ≤ k` and `0 < ςmin < ςmax`, the Chebyshev contraction factor
`2 * (ρ ^ k + ρ ^ (-k))⁻¹` lies strictly inside `(0, 1)`. -/
theorem chebyshev_factor_lt_one {k : ℕ} (hk : 1 ≤ k) {ςmin ςmax : ℝ}
    (hmin : 0 < ςmin) (hminmax : ςmin < ςmax) :
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    0 < ρ ∧ ρ < 1 ∧ 0 < 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ ∧
      2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ < 1 := by
  dsimp only
  set κ := ςmax / ςmin
  have hκ : 1 < κ := (one_lt_div hmin).mpr hminmax
  have hsqrt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  set ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hs_add : 0 < Real.sqrt κ + 1 := by positivity
  have hρ_pos : 0 < ρ := div_pos (sub_pos.mpr hsqrt) hs_add
  have hρ_lt : ρ < 1 := (div_lt_one hs_add).mpr (by linarith)
  have hk_ne : k ≠ 0 := by omega
  have hpk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
  have hpk_lt : ρ ^ k < 1 := pow_lt_one₀ hρ_pos.le hρ_lt hk_ne
  have hzpow : ρ ^ (-(k : ℤ)) = (ρ ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  have hsum_gt : 2 < ρ ^ k + ρ ^ (-(k : ℤ)) := by
    rw [hzpow]
    have hdiff : 0 < (1 - ρ ^ k) ^ 2 / (ρ ^ k) := div_pos (sq_pos_of_pos (sub_pos.mpr hpk_lt))
      hpk_pos
    have hid : ρ ^ k + (ρ ^ k)⁻¹ - 2 = (1 - ρ ^ k) ^ 2 / (ρ ^ k) := by
      field_simp [hpk_pos.ne']; ring
    linarith
  have hpos_fac : 0 < 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ := by positivity
  have hlt_fac : 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]
    exact hsum_gt
  exact ⟨hρ_pos, hρ_lt, hpos_fac, hlt_fac⟩

section ChebyshevEquiv

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Coercivity of `a ((I - p_k(Q_A⁻¹ A)) u) v` when `1 ≤ k`, `0 < ςmin < ςmax`, and
`ςmin * qA ≤ a ≤ ςmax * qA`. -/
theorem isCoercive_bilinComp_one_sub_cheb {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) :
    let R := ContinuousLinearMap.id ℝ Y -
      Polynomial.aeval (ellipticPrecondOp a qA hqA)
        (Polynomial.chebyshevResidualPoly k ςmin ςmax)
    IsCoercive (a.bilinearComp R (ContinuousLinearMap.id ℝ Y)) := by
  dsimp only
  set κ := ςmax / ςmin
  set ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  set θ := 2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹
  obtain ⟨_, _, hθ_pos, hθ_lt⟩ := chebyshev_factor_lt_one hk hmin hminmax
  have ha_nn : ∀ y : Y, 0 ≤ a y y := ha.apply_self_nonneg
  rcases ha with ⟨α, hα, hcoerc⟩
  refine ⟨(1 - θ) * α, mul_pos (sub_pos.mpr hθ_lt) hα, fun y ↦ ?_⟩
  set E := Polynomial.aeval (ellipticPrecondOp a qA hqA)
    (Polynomial.chebyshevResidualPoly k ςmin ςmax)
  have hE := ellipticEnergyNorm_aeval_chebyshevResidualPoly_le ha_symm hqA_symm hqA hmin hminmax
    hspec k y
  have hcs := abs_bilin_le_ellipticEnergyNorm_mul ha_symm ha_nn (E y) y
  have hE_abs : |a (E y) y| ≤ θ * a y y := by
    calc |a (E y) y| ≤ ellipticEnergyNorm a (E y) * ellipticEnergyNorm a y := hcs
      _ ≤ (θ * ellipticEnergyNorm a y) * ellipticEnergyNorm a y :=
          mul_le_mul_of_nonneg_right hE (ellipticEnergyNorm_nonneg a y)
      _ = θ * (ellipticEnergyNorm a y ^ 2) := by ring
      _ = θ * a y y := by rw [ellipticEnergyNorm_sq ha_nn y]
  have hsub : (1 - θ) * a y y ≤ a (y - E y) y := by
    rw [map_sub, sub_apply]
    linarith [(le_abs_self (a (E y) y)).trans hE_abs]
  have hy_coerc : α * ‖y‖ * ‖y‖ ≤ a y y := hcoerc y
  have hmul := mul_le_mul_of_nonneg_left hy_coerc (sub_nonneg.mpr hθ_lt.le)
  have hlhs : ((1 - θ) * α) * ‖y‖ * ‖y‖ = (1 - θ) * (α * ‖y‖ * ‖y‖) := by ring
  change ((1 - θ) * α) * ‖y‖ * ‖y‖ ≤ a (y - E y) y
  linarith

/-- Topological linear equivalence `Ã : Y ≃L[ℝ] StrongDual ℝ Y` whose inverse
`chebApproxEquiv.symm` equals `chebApproxInv a qA hqA k ςmin ςmax` whenever `1 ≤ k`,
`0 < ςmin < ςmax`, and `ςmin * qA ≤ a ≤ ςmax * qA`. -/
noncomputable def chebApproxEquiv {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) :
    Y ≃L[ℝ] StrongDual ℝ Y :=
  let hR := isCoercive_bilinComp_one_sub_cheb ha_symm hqA_symm ha hqA hk hmin hminmax hspec
  let A_equiv : Y ≃L[ℝ] StrongDual ℝ Y :=
    ha.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
  let R_equiv : Y ≃L[ℝ] Y :=
    hR.continuousLinearEquivOfBilin.trans ha.continuousLinearEquivOfBilin.symm
  (A_equiv.symm.trans R_equiv).symm

/-- Definitional unfolding of `Papers.arxiv_2012_01848.chebApproxEquiv`. -/
theorem chebApproxEquiv_def {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) :
    chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec =
      let hR := isCoercive_bilinComp_one_sub_cheb ha_symm hqA_symm ha hqA hk hmin hminmax hspec
      let A_equiv : Y ≃L[ℝ] StrongDual ℝ Y :=
        ha.continuousLinearEquivOfBilin.trans
          (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
      let R_equiv : Y ≃L[ℝ] Y :=
        hR.continuousLinearEquivOfBilin.trans ha.continuousLinearEquivOfBilin.symm
      (A_equiv.symm.trans R_equiv).symm :=
  rfl

/-- Exact inverse identity: `(chebApproxEquiv ...).symm.toContinuousLinearMap = chebApproxInv ...`.
-/
theorem chebApproxEquiv_symm_eq {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) :
    (chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec).symm.toContinuousLinearMap =
      chebApproxInv a qA hqA k ςmin ςmax := by
  ext f
  rw [chebApproxInv_eq_one_sub_comp_ellipticInv ha hqA k hmin hminmax,
    ContinuousLinearMap.comp_apply]
  set hR := isCoercive_bilinComp_one_sub_cheb ha_symm hqA_symm ha hqA hk hmin hminmax hspec
  set R := ContinuousLinearMap.id ℝ Y -
    Polynomial.aeval (ellipticPrecondOp a qA hqA)
      (Polynomial.chebyshevResidualPoly k ςmin ςmax)
  set A_equiv : Y ≃L[ℝ] StrongDual ℝ Y :=
    ha.continuousLinearEquivOfBilin.trans (InnerProductSpace.toDual ℝ Y).toContinuousLinearEquiv
  set R_equiv : Y ≃L[ℝ] Y :=
    hR.continuousLinearEquivOfBilin.trans ha.continuousLinearEquivOfBilin.symm
  have hA_equiv_symm : A_equiv.symm f = ha.solutionOfFunctional f :=
    ha.eq_solutionOfFunctional fun v ↦ by
      have h := DFunLike.congr_fun (A_equiv.apply_symm_apply f) v
      dsimp only [A_equiv, ContinuousLinearEquiv.trans_apply] at h
      rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        InnerProductSpace.toDual_apply_apply, ha.continuousLinearEquivOfBilin_apply] at h
      exact h
  have hsymm_eq : (chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec).symm f =
      R_equiv (ha.solutionOfFunctional f) := by
    rw [chebApproxEquiv_def, ContinuousLinearEquiv.symm_symm]
    change R_equiv (A_equiv.symm f) = R_equiv (ha.solutionOfFunctional f)
    rw [hA_equiv_symm]
  rw [ContinuousLinearEquiv.coe_coe, hsymm_eq]
  set u := ha.solutionOfFunctional f
  have hbilin : ∀ v : Y,
      a (ha.continuousLinearEquivOfBilin.symm (hR.continuousLinearEquivOfBilin u)) v =
        a (R u) v := fun v ↦ by
    rw [← ha.continuousLinearEquivOfBilin_apply, ContinuousLinearEquiv.apply_symm_apply,
      hR.continuousLinearEquivOfBilin_apply]
    rfl
  have hsol := ha.eq_solutionOfFunctional (ℓ := a (R u)) fun v ↦ hbilin v
  rw [← ellipticInv_def ha, ellipticInv_apply_self ha (R u)] at hsol
  exact hsol

@[simp, grind =] theorem chebApproxEquiv_symm_apply {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y) (f : StrongDual ℝ Y) :
    (chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec).symm f =
      chebApproxInv a qA hqA k ςmin ςmax f :=
  DFunLike.congr_fun (chebApproxEquiv_symm_eq ha_symm hqA_symm ha hqA hk hmin hminmax hspec) f

/-- **Relative energy error bound for `chebApproxEquiv`** with respect to any `A : Y ≃L[ℝ] Y^*`
representing `a`: `‖(S̃ - S) u‖_a ≤ 2 (ρ^k + ρ^(-k))⁻¹ ‖S u‖_a`. -/
theorem chebApproxEquiv_controlToState_sub_le {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {a qA : Y →L[ℝ] Y →L[ℝ] ℝ}
    (ha_symm : ∀ u v : Y, a u v = a v u) (hqA_symm : ∀ u v : Y, qA u v = qA v u)
    (ha : IsCoercive a) (hqA : IsCoercive qA) {k : ℕ} (hk : 1 ≤ k)
    {ςmin ςmax : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y)
    (A : Y ≃L[ℝ] StrongDual ℝ Y) (hA : ∀ y v : Y, A y v = a y v)
    (B : U →L[ℝ] StrongDual ℝ Y) (u : U) :
    let At := chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec
    let κ := ςmax / ςmin
    let ρ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ellipticEnergyNorm a (controlToState At B u - controlToState A B u) ≤
      2 * (ρ ^ k + ρ ^ (-(k : ℤ)))⁻¹ * ellipticEnergyNorm a (controlToState A B u) := by
  dsimp only
  have hAinv : ∀ f : StrongDual ℝ Y, A.symm f = ha.solutionOfFunctional f := fun f ↦
    ha.eq_solutionOfFunctional fun v ↦ by
      rw [← hA, A.apply_symm_apply]
  have hSt : controlToState (chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec) B u =
      chebApproxInv a qA hqA k ςmin ςmax (B u) := by
    rw [controlToState_apply, chebApproxEquiv_symm_apply]
  have hS : controlToState A B u = ha.solutionOfFunctional (B u) := by
    rw [controlToState_apply, hAinv]
  rw [hSt, hS]
  simpa [sub_apply] using
    ellipticEnergyNorm_chebApproxInv_sub_le ha_symm hqA_symm ha hqA hmin hminmax hspec (B u) k

end ChebyshevEquiv

section EndToEndCoupling

variable {Y U : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **End-to-end Chebyshev–PDP Convergence (Sections 5.2 and 6.1)**:
given symmetric coercive forms `a, qA` on `Y` with `ςmin * qA ≤ a ≤ ςmax * qA` (`0 < ςmin < ςmax`),
an exact state operator `A : Y ≃L[ℝ] StrongDual ℝ Y` representing `a`, and target Chebyshev
tolerance `Λ_At > 0`, there exists a minimal Chebyshev iteration count `kCheb ≥ 1` such that
Algorithm 5 (`pdpOCIterate`) using `At := chebApproxEquiv ... kCheb` converges linearly to the
exact KKT solution with `ε = C_{A,G} C_{S,A} Λ_{Ã}`. -/
theorem pdpOC_cheb_end_to_end_convergence
    (A : Y ≃L[ℝ] StrongDual ℝ Y) (B : U →L[ℝ] StrongDual ℝ Y)
    {a qA : Y →L[ℝ] Y →L[ℝ] ℝ} (ha_symm : ∀ y₁ y₂ : Y, a y₁ y₂ = a y₂ y₁)
    (hqA_symm : ∀ y₁ y₂ : Y, qA y₁ y₂ = qA y₂ y₁) (ha : IsCoercive a) (hqA : IsCoercive qA)
    (hA : ∀ y v : Y, A y v = a y v) {ςmin ςmax Λ_At : ℝ} (hmin : 0 < ςmin)
    (hminmax : ςmin < ςmax) (hΛ : 0 < Λ_At)
    (hspec : ∀ y : Y, ςmin * qA y y ≤ a y y ∧ a y y ≤ ςmax * qA y y)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν C_AG C_SA : ℝ} (hν : 0 < ν)
    (hCAG : 0 ≤ C_AG) (hCSA : 0 ≤ C_SA)
    (hAG : ∀ y : Y, gSeminorm gForm y ≤ C_AG * ellipticEnergyNorm a y)
    (hSA : ∀ u : U, ellipticEnergyNorm a (controlToState A B u) ≤ C_SA * ‖u‖)
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint A B x₀ = 0)
    (p₀ : Y) :
    let κC := ςmax / ςmin
    let ρ := (Real.sqrt κC - 1) / (Real.sqrt κC + 1)
    ∃ (kCheb : ℕ) (hk : 1 ≤ kCheb),
      IsLeast {m : ℕ | 1 ≤ m ∧ 2 * (ρ ^ m + ρ ^ (-(m : ℤ)))⁻¹ ≤ Λ_At} kCheb ∧
      let At := chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec
      let hYRefl := surjective_inclusionInDoubleDual_of_innerProductSpace Y
      let xStar := ((ocSaddleEquiv A B hg_psd hν hYRefl).symm (s_x.coprod 0)).1
      let x := pdpOCIterate A At B gForm hg_psd hν hYRefl s_x x₀ p₀
      let ε := C_AG * C_SA * Λ_At
      let κ := (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2
      ∀ j : ℕ,
        Real.sqrt (ocMBilin gForm ν (x j - xStar) (x j - xStar)) ≤
          ((κ - 1) / (κ + 1)) ^ j *
            Real.sqrt (ocMBilin gForm ν (x₀ - xStar) (x₀ - xStar)) := by
  dsimp only
  obtain ⟨kCheb, hkLeast, _, _⟩ := exists_least_chebSteps ha_symm hqA_symm ha hqA hmin hminmax hΛ
    hspec
  have hk : 1 ≤ kCheb := hkLeast.1.1
  have hθ_le : 2 * (((Real.sqrt (ςmax / ςmin) - 1) / (Real.sqrt (ςmax / ςmin) + 1)) ^ kCheb +
      ((Real.sqrt (ςmax / ςmin) - 1) / (Real.sqrt (ςmax / ςmin) + 1)) ^ (-(kCheb : ℤ)))⁻¹ ≤
      Λ_At := hkLeast.1.2
  refine ⟨kCheb, hk, hkLeast, fun j ↦ ?_⟩
  set At := chebApproxEquiv ha_symm hqA_symm ha hqA hk hmin hminmax hspec
  have hrel : ∀ u : U, ellipticEnergyNorm a (controlToState At B u - controlToState A B u) ≤
      Λ_At * ellipticEnergyNorm a (controlToState A B u) := fun u ↦
    (chebApproxEquiv_controlToState_sub_le ha_symm hqA_symm ha hqA hk hmin hminmax hspec A hA B
      u).trans (mul_le_mul_of_nonneg_right hθ_le (ellipticEnergyNorm_nonneg a _))
  exact pdpOC_converges_to_ocSaddle A At B a hg_symm hg_psd hν hCAG hCSA hΛ.le
    (surjective_inclusionInDoubleDual_of_innerProductSpace Y) hAG hSA hrel s_x hx₀ p₀ j

/-- **Matrix Lanczos–Chebyshev–PDP specialization** on `Y = EuclideanSpace ℝ n`:
for `A_mat, Q_mat : Matrix n n ℝ` positive definite with
`spectrum ℝ (Q_mat⁻¹ * A_mat) ⊆ [ςmin, ςmax]` (approximated in PCG by the Lanczos tridiagonal
spectrum `spectrum_cgLanczosMatrix_subset_Icc`), Algorithm 5 with the `kCheb`-step Chebyshev
approximate inverse converges linearly to the exact discrete KKT solution. -/
theorem pdpOC_cheb_lanczos_matrix_convergence {n : Type*} [Fintype n] [DecidableEq n]
    {A_mat Q_mat : Matrix n n ℝ} (hA_mat : A_mat.PosDef) (hQ_mat : Q_mat.PosDef)
    (b_pcg x_pcg : n → ℝ) {m_lan : ℕ}
    (hr_lan : ∀ j ≤ m_lan, pcgResidual A_mat Q_mat b_pcg x_pcg j ≠ 0)
    {ςmin ςmax Λ_At : ℝ} (hmin : 0 < ςmin) (hminmax : ςmin < ςmax) (hΛ : 0 < Λ_At)
    (hspec_mat : spectrum ℝ (Q_mat⁻¹ * A_mat) ⊆ Set.Icc ςmin ςmax)
    (B : U →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ n))
    {gForm : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ}
    (hg_symm : ∀ y₁ y₂, gForm y₁ y₂ = gForm y₂ y₁) (hg_psd : ∀ y, 0 ≤ gForm y y)
    {ν C_AG C_SA : ℝ} (hν : 0 < ν) (hCAG : 0 ≤ C_AG) (hCSA : 0 ≤ C_SA)
    (hAG : ∀ y, gSeminorm gForm y ≤ C_AG * ellipticEnergyNorm (matrixEllipticForm A_mat) y)
    (s_x : StrongDual ℝ (EuclideanSpace ℝ n × U))
    {x₀ : EuclideanSpace ℝ n × U}
    (p₀ : EuclideanSpace ℝ n) :
    let a := matrixEllipticForm A_mat
    let ha := isCoercive_matrixEllipticForm hA_mat
    let hqA := isCoercive_matrixEllipticForm hQ_mat
    let A : EuclideanSpace ℝ n ≃L[ℝ] StrongDual ℝ (EuclideanSpace ℝ n) :=
      ha.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).toContinuousLinearEquiv
    (spectrum ℝ (cgLanczosMatrix m_lan (pcgAlpha A_mat Q_mat b_pcg x_pcg)
        (pcgBeta A_mat Q_mat b_pcg x_pcg)) ⊆
      Set.Icc (sInf (spectrum ℝ (Q_mat⁻¹ * A_mat))) (sSup (spectrum ℝ (Q_mat⁻¹ * A_mat)))) ∧
    (ocConstraint A B x₀ = 0 →
      (∀ u : U, ellipticEnergyNorm a (controlToState A B u) ≤ C_SA * ‖u‖) →
      ∃ (kCheb : ℕ) (hk : 1 ≤ kCheb),
        let At := chebApproxEquiv (matrixEllipticForm_symm hA_mat.isHermitian)
          (matrixEllipticForm_symm hQ_mat.isHermitian) ha hqA hk hmin hminmax
          (matrixEllipticForm_bounds_of_spectrum_subset_Icc hA_mat hQ_mat hspec_mat)
        let hYRefl := surjective_inclusionInDoubleDual_of_innerProductSpace (EuclideanSpace ℝ n)
        let xStar := ((ocSaddleEquiv A B hg_psd hν hYRefl).symm (s_x.coprod 0)).1
        let x := pdpOCIterate A At B gForm hg_psd hν hYRefl s_x x₀ p₀
        let ε := C_AG * C_SA * Λ_At
        let κ := (1 + ε / Real.sqrt ν + ε ^ 2 / ν) ^ 2
        ∀ j : ℕ,
          Real.sqrt (ocMBilin gForm ν (x j - xStar) (x j - xStar)) ≤
            ((κ - 1) / (κ + 1)) ^ j *
              Real.sqrt (ocMBilin gForm ν (x₀ - xStar) (x₀ - xStar))) := by
  dsimp only
  refine ⟨spectrum_cgLanczosMatrix_subset_Icc hA_mat hQ_mat hr_lan, fun hx₀ hSA ↦ ?_⟩
  set a := matrixEllipticForm A_mat
  have ha := isCoercive_matrixEllipticForm hA_mat
  have hqA := isCoercive_matrixEllipticForm hQ_mat
  set A : EuclideanSpace ℝ n ≃L[ℝ] StrongDual ℝ (EuclideanSpace ℝ n) :=
    ha.continuousLinearEquivOfBilin.trans
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).toContinuousLinearEquiv
  have hA : ∀ y v : EuclideanSpace ℝ n, A y v = a y v := fun y v ↦ by
    change ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n))
      (ha.continuousLinearEquivOfBilin y)) v = a y v
    rw [InnerProductSpace.toDual_apply_apply, ha.continuousLinearEquivOfBilin_apply]
  obtain ⟨kCheb, hk, _, hconv⟩ := pdpOC_cheb_end_to_end_convergence A B
    (matrixEllipticForm_symm hA_mat.isHermitian) (matrixEllipticForm_symm hQ_mat.isHermitian)
    ha hqA hA hmin hminmax hΛ
    (matrixEllipticForm_bounds_of_spectrum_subset_Icc hA_mat hQ_mat hspec_mat)
    hg_symm hg_psd hν hCAG hCSA hAG hSA s_x hx₀ p₀
  exact ⟨kCheb, hk, hconv⟩

end EndToEndCoupling

end ChebyshevPDPCoupling

end Papers.arxiv_2012_01848
