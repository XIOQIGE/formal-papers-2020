module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Vaškevičius, Nikita Zhivotovskiy,
   "Suboptimality of constrained least squares and improvements via non-linear predictors",
   arXiv:2009.09304v2 (https://arxiv.org/abs/2009.09304; DOI: 10.3150/22-bej1465; preprint
   2020, rev. 2021; Bernoulli 29(1), 473–495, 2023). Original paper copyright (c) 2020–2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_09304.SparseGram

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Deterministic Spectral Perturbation Bounds for Sparse Gram Matrices

This module proves in Lean 4 under standard Lean axioms the deterministic spectral perturbation
inequalities connecting eigenvalue bounds on a positive-definite matrix
`A : Matrix (Fin d) (Fin d) ℝ`, its projection `perpProjMatrix d * A * perpProjMatrix d`
orthogonal to `allOnesVec d`, and its operator norm distance `‖A - m • sparseUnitExpectedGram d‖`
to the inverse quadratic forms `ζᵀ A⁻¹ ζ`, `1ᵀ A⁻¹ 1`, and `1ᵀ (A⁻¹)² 1` (`arXiv:2009.09304v2`,
Appendix D.3):

1. **Courant–Fischer projection bound**:
   `eigenvalues₀_le_lambdaMax_perpProj` bounds every non-leading sorted eigenvalue `eigenvalues₀ i`
   (`i ≥ 1`) by `(perpProjMatrix d * A * perpProjMatrix d).lambdaMax`.
2. **Inverse quadratic-form lower bound (`ζᵀ A⁻¹ ζ`)**:
   `zeta_inv_quadratic_ge_of_spectral_events` bounds top-eigenvector leakage `⟪u₀, ζ⟫²` when
   `⟪ζ, 1⟫ = 0` and derives `(8⁻¹ * d / m) * ‖ζ‖ ^ 2 ≤ ζᵀ A⁻¹ ζ`.
3. **Inverse and squared-inverse quadratic-form upper bounds (`1ᵀ A⁻¹ 1` and `1ᵀ (A⁻¹)² 1`)**:
   `allOnes_inv_quadratic_le_of_spectral_events` and
   `allOnes_inv_sq_quadratic_le_of_spectral_events` bound `d - ⟪u₀, 1⟫² ≤ 4` via Weyl's inequality
   and establish `1ᵀ A⁻¹ 1 ≤ 17 * d * √d / m` and `1ᵀ (A⁻¹)² 1 ≤ 65 * d ^ 2 / m ^ 2`.

## Main declarations

* `Papers.arxiv_2009_09304.eigenvalues₀_le_lambdaMax_perpProj`
* `Papers.arxiv_2009_09304.zeta_inv_quadratic_ge_of_spectral_events`
* `Papers.arxiv_2009_09304.allOnes_inv_quadratic_le_of_spectral_events`
* `Papers.arxiv_2009_09304.allOnes_inv_sq_quadratic_le_of_spectral_events`

## Source correspondence

* `main.tex` (`arXiv:2009.09304v2`):
  - Appendix D.3 (Proof of Lemma 4.3, lines 1584–1715).
-/

public section

noncomputable section

open Finset InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace unitInterval

namespace Papers.arxiv_2009_09304

/-! ### 1. Deterministic Spectral Perturbation Bounds for `A⁻¹` and `(A⁻¹)²` -/

section DeterministicSpectralBounds

private lemma parseval_eigenvectorBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : Fin d → ℝ) :
    ∑ k : Fin d, ⟪hA.eigenvectorBasis k, toLp 2 x⟫ ^ 2 = x ⬝ᵥ x := by
  have h := hA.eigenvectorBasis.sum_sq_norm_inner_right (toLp 2 x)
  have hnorm : ‖toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hnorm] at h
  simpa only [Real.norm_eq_abs, sq_abs] using h

private lemma inv_eigenvectorBasis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (k : Fin d) :
    A⁻¹ *ᵥ (hA.isHermitian.eigenvectorBasis k).ofLp =
      (hA.isHermitian.eigenvalues k)⁻¹ • (hA.isHermitian.eigenvectorBasis k).ofLp := by
  have hH := hA.isHermitian
  have hdet : IsUnit A.det := Matrix.isUnit_iff_isUnit_det _ |>.mp hA.isUnit
  have heig_pos : 0 < hH.eigenvalues k := hA.eigenvalues_pos k
  have hmul : A *ᵥ (hH.eigenvectorBasis k).ofLp =
      hH.eigenvalues k • (hH.eigenvectorBasis k).ofLp := by
    simpa only [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k
  calc A⁻¹ *ᵥ (hH.eigenvectorBasis k).ofLp
      = A⁻¹ *ᵥ ((hH.eigenvalues k)⁻¹ • (A *ᵥ (hH.eigenvectorBasis k).ofLp)) := by
          rw [hmul, smul_smul, inv_mul_cancel₀ heig_pos.ne', one_smul]
    _ = (hH.eigenvalues k)⁻¹ • ((A⁻¹ * A) *ᵥ (hH.eigenvectorBasis k).ofLp) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = (hH.eigenvalues k)⁻¹ • (hH.eigenvectorBasis k).ofLp := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma inv_mulVec_toLp_eq_sum {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : Fin d → ℝ) :
    toLp 2 (A⁻¹ *ᵥ x) =
      ∑ k : Fin d, ((hA.isHermitian.eigenvalues k)⁻¹ *
        ⟪hA.isHermitian.eigenvectorBasis k, toLp 2 x⟫) • hA.isHermitian.eigenvectorBasis k := by
  have hH := hA.isHermitian
  have hx_eq : x = ∑ k : Fin d, ⟪hH.eigenvectorBasis k, toLp 2 x⟫ •
      (hH.eigenvectorBasis k).ofLp := by
    simpa [WithLp.ofLp_sum] using congrArg WithLp.ofLp
      (hH.eigenvectorBasis.sum_repr' (toLp 2 x)).symm
  apply WithLp.ofLp_injective
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul]
  conv_lhs => rw [hx_eq]
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_smul, inv_eigenvectorBasis hA k, smul_smul, mul_comm]

private lemma quadratic_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ k : Fin d, hA.eigenvalues k * ⟪hA.eigenvectorBasis k, toLp 2 x⟫ ^ 2 := by
  have hx_eq : x = ∑ k : Fin d, ⟪hA.eigenvectorBasis k, toLp 2 x⟫ •
      (hA.eigenvectorBasis k).ofLp := by
    simpa [WithLp.ofLp_sum] using congrArg WithLp.ofLp
      (hA.eigenvectorBasis.sum_repr' (toLp 2 x)).symm
  have hAx : A *ᵥ x = ∑ k : Fin d, (hA.eigenvalues k * ⟪hA.eigenvectorBasis k, toLp 2 x⟫) •
      (hA.eigenvectorBasis k).ofLp := by
    conv_lhs => rw [hx_eq]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : A *ᵥ (hA.eigenvectorBasis k).ofLp =
        hA.eigenvalues k • (hA.eigenvectorBasis k).ofLp := by
      simpa only [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis k
    rw [Matrix.mulVec_smul, hmul, smul_smul, mul_comm]
  rw [hAx, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : x ⬝ᵥ (hA.eigenvectorBasis k).ofLp = ⟪hA.eigenvectorBasis k, toLp 2 x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_smul, smul_eq_mul, hinner]
  ring

private lemma inv_quadratic_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : Fin d → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ x) =
      ∑ k : Fin d, (hA.isHermitian.eigenvalues k)⁻¹ *
        ⟪hA.isHermitian.eigenvectorBasis k, toLp 2 x⟫ ^ 2 := by
  have hH := hA.isHermitian
  have hAinv := congrArg WithLp.ofLp (inv_mulVec_toLp_eq_sum hA x)
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hAinv
  rw [hAinv, dotProduct_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinner : x ⬝ᵥ (hH.eigenvectorBasis k).ofLp = ⟪hH.eigenvectorBasis k, toLp 2 x⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_smul, smul_eq_mul, hinner]
  ring

private lemma inv_sq_quadratic_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (x : Fin d → ℝ) :
    x ⬝ᵥ ((A⁻¹ ^ 2) *ᵥ x) =
      ∑ k : Fin d, ((hA.isHermitian.eigenvalues k) ^ 2)⁻¹ *
        ⟪hA.isHermitian.eigenvectorBasis k, toLp 2 x⟫ ^ 2 := by
  have hH := hA.isHermitian
  have hAsymm : A⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.posSemidef.inv.isHermitian
  have hsq : x ⬝ᵥ ((A⁻¹ ^ 2) *ᵥ x) = ‖toLp 2 (A⁻¹ *ᵥ x)‖ ^ 2 := by
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hAsymm.eq, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
  rw [hsq, ← hH.eigenvectorBasis.sum_sq_norm_inner_right (toLp 2 (A⁻¹ *ᵥ x))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoord : ⟪hH.eigenvectorBasis k, toLp 2 (A⁻¹ *ᵥ x)⟫ =
      (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, toLp 2 x⟫ := by
    rw [inv_mulVec_toLp_eq_sum hA x, inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, hH.eigenvectorBasis.norm_eq_one k,
        one_pow, mul_one]
    · intro j _ hjk
      rw [inner_smul_right, hH.eigenvectorBasis.orthonormal.2 hjk.symm, mul_zero]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  rw [Real.norm_eq_abs, sq_abs, hcoord, mul_pow, inv_pow]

/-- Courant–Fischer second-eigenvalue bound via `perpProjMatrix d`:
for any symmetric PSD matrix `A : Matrix (Fin d) (Fin d) ℝ` with `2 ≤ d`, every sorted eigenvalue
`eigenvalues₀ i` for `i ≥ 1` is at most `(perpProjMatrix d * A * perpProjMatrix d).lambdaMax`. -/
lemma eigenvalues₀_le_lambdaMax_perpProj {d : ℕ} (hd2 : 2 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card (Fin d))) (hi : 1 ≤ (i : ℕ)) :
    hA.isHermitian.eigenvalues₀ i ≤
      (perpProjMatrix d * A * perpProjMatrix d).lambdaMax := by
  have hd1 : 1 ≤ d := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hH := hA.isHermitian
  have hS := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let k1 : Fin (Fintype.card (Fin d)) := ⟨1, by rw [Fintype.card_fin]; exact hd2⟩
  have hk1_le : k1 ≤ i := Fin.le_def.mpr hi
  refine (hH.eigenvalues₀_antitone hk1_le).trans ?_
  let s01 : Set (Fin (Fintype.card (Fin d))) := (Finset.Iic k1 : Set _)
  let W := (hS.eigenvectorBasis finrank_euclideanSpace).spanIndices s01
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [(hS.eigenvectorBasis finrank_euclideanSpace).finrank_spanIndices, Fin.card_Iic]
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ allOnesVec d)ᗮ
  have hspan_dim : Module.finrank ℝ (ℝ ∙ allOnesVec d) = 1 :=
    finrank_span_singleton (by
      intro h0
      have hn := norm_sq_allOnesVec d
      rw [h0, norm_zero, zero_pow two_ne_zero] at hn
      linarith [show (2 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd2])
  have hsum_dim : 1 + Module.finrank ℝ U = d := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ allOnesVec d)
    rwa [hspan_dim, finrank_euclideanSpace, Fintype.card_fin] at hsum
  have hinf : W ⊓ U ≠ ⊥ := by
    apply Submodule.inf_ne_bot_of_finrank_lt
    rw [finrank_euclideanSpace, Fintype.card_fin, hW_dim]
    omega
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  rcases Submodule.mem_inf.mp hz with ⟨hzW, hzU⟩
  have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let x : EuclideanSpace ℝ (Fin d) := ‖z‖⁻¹ • z
  have hxW : x ∈ W := W.smul_mem _ hzW
  have hxU : x ∈ U := U.smul_mem _ hzU
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_norm_pos.le),
      inv_mul_cancel₀ hz_norm_pos.ne']
  have hlow : hH.eigenvalues₀ k1 ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    have hcf := hS.le_re_inner_apply_self_of_mem_spanIndices finrank_euclideanSpace
      (s := s01) (c := hH.eigenvalues₀ k1)
      (fun j hj ↦ hH.eigenvalues₀_antitone (Finset.mem_Iic.mp hj)) hxW
    rw [hx_norm, one_pow, mul_one, RCLike.re_to_real, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hcf
    exact hcf
  have hx_orth : (allOnesVec d).ofLp ⬝ᵥ x.ofLp = 0 := by
    have hinner : ⟪x, allOnesVec d⟫ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hxU _ (Submodule.mem_span_singleton_self _)
    rwa [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at hinner
  have hPx : perpProjMatrix d *ᵥ x.ofLp = x.ofLp := perpProjMatrix_mulVec_of_orthog hx_orth
  have hPAP_symm : (perpProjMatrix d * A * perpProjMatrix d).IsSymm := by
    have hP_herm := (posSemidef_perpProjMatrix d).isHermitian
    have hPAP_psd : (perpProjMatrix d * A * perpProjMatrix d).PosSemidef := by
      simpa only [hP_herm.eq] using hA.mul_mul_conjTranspose_same (perpProjMatrix d)
    exact Matrix.isHermitian_iff_isSymm.mp hPAP_psd.isHermitian
  have hle_max : perpProjMatrix d * A * perpProjMatrix d ≤
      (perpProjMatrix d * A * perpProjMatrix d).lambdaMax • 1 :=
    (hPAP_symm.lambdaMax_le_iff_le_smul_one _).mp le_rfl
  have hq := (Matrix.le_iff.mp hle_max).re_dotProduct_nonneg x.ofLp
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  have hquad_eq : x.ofLp ⬝ᵥ ((perpProjMatrix d * A * perpProjMatrix d) *ᵥ x.ofLp) =
      x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPx,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_perpProjMatrix d).eq, hPx]
  have hx_dot : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    have h1 : ‖x‖ ^ 2 = 1 := by rw [hx_norm, one_pow]
    rwa [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
  rw [hquad_eq, hx_dot, mul_one] at hq
  exact hlow.trans hq

private lemma mulVec_vecMulVec_self_sc {d : ℕ} (v x : Fin d → ℝ) :
    Matrix.vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Deterministic lower bound on `ζᵀ A⁻¹ ζ` under the spectral event:
when `16 ≤ d`, `A` is positive definite with `m * d^{-1/2} ≤ A.lambdaMax`,
`(perpProjMatrix d * A * perpProjMatrix d).lambdaMax ≤ 2 * m * d⁻¹`,
`‖A - m • sparseUnitExpectedGram d‖ ≤ m * d⁻¹`, `⟪ζ, 1⟫ = 0`, and `0 < m`, we have
`(8⁻¹ * (d : ℝ) / m) * ‖ζ‖ ^ 2 ≤ ζ.ofLp ⬝ᵥ (A⁻¹ *ᵥ ζ.ofLp)`. -/
theorem zeta_inv_quadratic_ge_of_spectral_events {d : ℕ} (hd16 : 16 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {m : ℝ} (hm : 0 < m)
    (hlam1 : m * (Real.sqrt (d : ℝ))⁻¹ ≤ A.lambdaMax)
    (hlam2 : (perpProjMatrix d * A * perpProjMatrix d).lambdaMax ≤ 2 * m * (d : ℝ)⁻¹)
    (hbern : ‖A - m • sparseUnitExpectedGram d‖ ≤ m * (d : ℝ)⁻¹)
    {ζ : EuclideanSpace ℝ (Fin d)} (hζ_orth : ⟪ζ, allOnesVec d⟫ = 0) :
    (8⁻¹ * (d : ℝ) / m) * ‖ζ‖ ^ 2 ≤ ζ.ofLp ⬝ᵥ (A⁻¹ *ᵥ ζ.ofLp) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hH := hA.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let i₀ : Fin d := e ⟨0, Fintype.card_pos⟩
  have hi₀_eig : hH.eigenvalues i₀ = A.lambdaMax := by
    rw [_root_.Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH, hH.lambdaMax_eq_eigenvalues₀]
  have hother_eig : ∀ k : Fin d, k ≠ i₀ → hH.eigenvalues k ≤ 2 * m * (d : ℝ)⁻¹ := by
    intro k hk
    have hidx : 1 ≤ (e.symm k : ℕ) := by
      by_contra h0
      have hval0 : (e.symm k : ℕ) = 0 := by omega
      have heq0 : e.symm k = ⟨0, Fintype.card_pos⟩ := Fin.ext hval0
      exact hk (by simpa [i₀] using congrArg e heq0)
    have hcf := eigenvalues₀_le_lambdaMax_perpProj hd2 hA.posSemidef (e.symm k) hidx
    have heig_eq : hH.eigenvalues k = hH.eigenvalues₀ (e.symm k) := rfl
    exact heig_eq ▸ hcf.trans hlam2
  set u₀ : EuclideanSpace ℝ (Fin d) := hH.eigenvectorBasis i₀
  have hu₀_norm : ‖u₀‖ = 1 := hH.eigenvectorBasis.norm_eq_one i₀
  have hAu₀ : toLp 2 (A *ᵥ u₀.ofLp) = A.lambdaMax • u₀ := by
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, ← hi₀_eig]
    simpa only [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis i₀
  have hEu₀_inner : ⟪toLp 2 ((m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp), ζ⟫ =
      m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) * ⟪u₀, ζ⟫ := by
    have hexp : (m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp =
        (m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d)) • u₀.ofLp +
          (m * sparseOffDiagEntry d * ((allOnesVec d).ofLp ⬝ᵥ u₀.ofLp)) •
            (allOnesVec d).ofLp := by
      rw [Matrix.smul_mulVec, sparseUnitExpectedGram_def, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, mulVec_vecMulVec_self_sc, smul_add, smul_smul,
        smul_smul, smul_smul]
    have hlp : toLp 2 ((m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp) =
        (m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d)) • u₀ +
          (m * sparseOffDiagEntry d * ((allOnesVec d).ofLp ⬝ᵥ u₀.ofLp)) • allOnesVec d := by
      apply WithLp.ofLp_injective
      simpa using hexp
    have h1ζ : ⟪allOnesVec d, ζ⟫ = 0 := by rw [real_inner_comm, hζ_orth]
    rw [hlp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, h1ζ, mul_zero, add_zero]
  have hdiff_inner : A.lambdaMax * ⟪u₀, ζ⟫ =
      ⟪toLp 2 ((A - m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp), ζ⟫ +
        m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) * ⟪u₀, ζ⟫ := by
    rw [← hEu₀_inner, ← inner_add_left]
    have hadd_lp : toLp 2 ((A - m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp) +
        toLp 2 ((m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp) = toLp 2 (A *ᵥ u₀.ofLp) := by
      apply WithLp.ofLp_injective
      simp [Matrix.sub_mulVec]
    rw [hadd_lp, hAu₀, inner_smul_left, RCLike.conj_to_real]
  have hnorm_diff_u₀ : ‖toLp 2 ((A - m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp)‖ ≤
      m * (d : ℝ)⁻¹ := by
    have hop := Matrix.l2_opNorm_mulVec (A - m • sparseUnitExpectedGram d) u₀
    rw [hu₀_norm, mul_one] at hop
    exact hop.trans hbern
  have habs_diff : |⟪toLp 2 ((A - m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp), ζ⟫| ≤
      m * (d : ℝ)⁻¹ * ‖ζ‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_diff_u₀ (norm_nonneg ζ))
  have habs_E : |m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) * ⟪u₀, ζ⟫| ≤
      m * (d : ℝ)⁻¹ * ‖ζ‖ := by
    have hminor := sparseUnitExpectedGram_minor_eigenvalue_bounds hd1
    have hnn : 0 ≤ m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) :=
      mul_nonneg hm.le (le_trans (by positivity) hminor.1)
    have hle_d : m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) ≤ m * (d : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hminor.2 hm.le
    have huζ : |⟪u₀, ζ⟫| ≤ ‖ζ‖ := by
      simpa [hu₀_norm] using abs_real_inner_le_norm u₀ ζ
    rw [abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul hle_d huζ (abs_nonneg _) (by positivity)
  have hlam1_pos : 0 < A.lambdaMax := lt_of_lt_of_le (by positivity) hlam1
  have habs_prod : A.lambdaMax * |⟪u₀, ζ⟫| ≤ 2 * m * (d : ℝ)⁻¹ * ‖ζ‖ := by
    have h1 : |A.lambdaMax * ⟪u₀, ζ⟫| = A.lambdaMax * |⟪u₀, ζ⟫| := by
      rw [abs_mul, abs_of_pos hlam1_pos]
    rw [← h1, hdiff_inner]
    calc |⟪toLp 2 ((A - m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp), ζ⟫ +
            m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) * ⟪u₀, ζ⟫|
        ≤ |⟪toLp 2 ((A - m • sparseUnitExpectedGram d) *ᵥ u₀.ofLp), ζ⟫| +
            |m * ((d : ℝ)⁻¹ - sparseOffDiagEntry d) * ⟪u₀, ζ⟫| := abs_add_le _ _
      _ ≤ m * (d : ℝ)⁻¹ * ‖ζ‖ + m * (d : ℝ)⁻¹ * ‖ζ‖ := add_le_add habs_diff habs_E
      _ = 2 * m * (d : ℝ)⁻¹ * ‖ζ‖ := by ring
  have hu₀ζ_le : |⟪u₀, ζ⟫| ≤ 2 * (Real.sqrt (d : ℝ))⁻¹ * ‖ζ‖ := by
    have hmul : (m * (Real.sqrt (d : ℝ))⁻¹) * |⟪u₀, ζ⟫| ≤ 2 * m * (d : ℝ)⁻¹ * ‖ζ‖ :=
      (mul_le_mul_of_nonneg_right hlam1 (abs_nonneg _)).trans habs_prod
    have hdiv : |⟪u₀, ζ⟫| ≤ (2 * m * (d : ℝ)⁻¹ * ‖ζ‖) / (m * (Real.sqrt (d : ℝ))⁻¹) :=
      (le_div_iff₀' (by positivity)).mpr hmul
    refine hdiv.trans_eq ?_
    field_simp [hm.ne', hd_pos.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hd_pos.le, mul_comm]
  have hu₀ζ_sq : ⟪u₀, ζ⟫ ^ 2 ≤ 4⁻¹ * ‖ζ‖ ^ 2 := by
    have hsq_le : ⟪u₀, ζ⟫ ^ 2 ≤ (2 * (Real.sqrt (d : ℝ))⁻¹ * ‖ζ‖) ^ 2 := by
      rw [← sq_abs ⟪u₀, ζ⟫]
      exact pow_le_pow_left₀ (abs_nonneg _) hu₀ζ_le 2
    have h4 : (2 * (Real.sqrt (d : ℝ))⁻¹) ^ 2 ≤ 4⁻¹ := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
      have hd16R : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd16
      have hdiv4 : (2 : ℝ) ^ 2 * (d : ℝ)⁻¹ = 4 / (d : ℝ) := by ring
      rw [hdiv4, div_le_iff₀ hd_pos]
      linarith
    have hmul_pow : (2 * (Real.sqrt (d : ℝ))⁻¹ * ‖ζ‖) ^ 2 =
        (2 * (Real.sqrt (d : ℝ))⁻¹) ^ 2 * ‖ζ‖ ^ 2 := by ring
    exact (hsq_le.trans_eq hmul_pow).trans (mul_le_mul_of_nonneg_right h4 (sq_nonneg _))
  rw [inv_quadratic_eq_sum_eigenvalues hA ζ.ofLp]
  have htoLp : toLp 2 ζ.ofLp = ζ := rfl
  simp_rw [htoLp]
  have hparseval : ∑ k : Fin d, ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 = ‖ζ‖ ^ 2 := by
    rw [parseval_eigenvectorBasis hH ζ.ofLp]
    have hnorm : ‖ζ‖ ^ 2 = ζ.ofLp ⬝ᵥ ζ.ofLp := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact hnorm.symm
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2) (Finset.mem_univ i₀)
  rw [hparseval] at hsplit
  have herase_sum : (3 / 4 : ℝ) * ‖ζ‖ ^ 2 ≤
      ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 := by
    linarith [hu₀ζ_sq]
  have hsum_ge : (2 * m * (d : ℝ)⁻¹)⁻¹ *
        ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 ≤
      ∑ k : Fin d, (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin d ↦ (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2)
      (Finset.mem_univ i₀)]
    have h0_nn : 0 ≤ (hH.eigenvalues i₀)⁻¹ * ⟪hH.eigenvectorBasis i₀, ζ⟫ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (hA.eigenvalues_pos i₀).le) (sq_nonneg _)
    have hrest : (2 * m * (d : ℝ)⁻¹)⁻¹ *
          ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 ≤
        ∑ k ∈ Finset.univ.erase i₀, (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hne : k ≠ i₀ := Finset.ne_of_mem_erase hk
      have heig_pos : 0 < hH.eigenvalues k := hA.eigenvalues_pos k
      have hinv : (2 * m * (d : ℝ)⁻¹)⁻¹ ≤ (hH.eigenvalues k)⁻¹ :=
        inv_anti₀ heig_pos (hother_eig k hne)
      exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    linarith
  have halg : (8⁻¹ * (d : ℝ) / m) * ‖ζ‖ ^ 2 ≤
      (2 * m * (d : ℝ)⁻¹)⁻¹ *
        ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 := by
    have hpos_inv : 0 ≤ (2 * m * (d : ℝ)⁻¹)⁻¹ := by positivity
    have hm1 : (2 * m * (d : ℝ)⁻¹)⁻¹ * ((3 / 4 : ℝ) * ‖ζ‖ ^ 2) ≤
        (2 * m * (d : ℝ)⁻¹)⁻¹ *
          ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, ζ⟫ ^ 2 :=
      mul_le_mul_of_nonneg_left herase_sum hpos_inv
    have hcoef : (2 * m * (d : ℝ)⁻¹)⁻¹ * ((3 / 4 : ℝ) * ‖ζ‖ ^ 2) =
        3 * (8⁻¹ * (d : ℝ) / m * ‖ζ‖ ^ 2) := by
      field_simp [hm.ne', hd_pos.ne']
      ring
    have hnn_lhs : 0 ≤ 8⁻¹ * (d : ℝ) / m * ‖ζ‖ ^ 2 := by positivity
    linarith
  exact halg.trans hsum_ge

/-- Upper bound on the alignment defect `d - ⟪u_{i₀}, 1⟫ ^ 2` of the top eigenvector of `A`
with `allOnesVec d` when `16 ≤ d`:
`d - ⟪u_{i₀}, 1⟫ ^ 2 ≤ 4 * d * √d * ‖A - m • E₁‖ / m`. -/
private lemma top_eigenvector_allOnes_defect_le {d : ℕ} (hd16 : 16 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) {m : ℝ} (hm : 0 < m)
    (h1A1 : (allOnesVec d).ofLp ⬝ᵥ (A *ᵥ (allOnesVec d).ofLp) = m * Real.sqrt (d : ℝ))
    (hlam1 : m * (Real.sqrt (d : ℝ))⁻¹ ≤ A.lambdaMax)
    (hlam2 : (perpProjMatrix d * A * perpProjMatrix d).lambdaMax ≤ 2 * m * (d : ℝ)⁻¹) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
    let i₀ : Fin d := e ⟨0, by rw [Fintype.card_fin]; omega⟩
    (d : ℝ) - ⟪hA.isHermitian.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 ≤
      4 * (d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h16 : (4 : ℝ) ^ 2 ≤ (d : ℝ) := by norm_num; exact_mod_cast hd16
    exact Real.le_sqrt_of_sq_le h16
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hH := hA.isHermitian
  intro e i₀
  have hi₀_eig : hH.eigenvalues i₀ = A.lambdaMax := by
    rw [_root_.Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH, hH.lambdaMax_eq_eigenvalues₀]
  have hother_eig : ∀ k : Fin d, k ≠ i₀ → hH.eigenvalues k ≤ 2 * m * (d : ℝ)⁻¹ := by
    intro k hk
    have hidx : 1 ≤ (e.symm k : ℕ) := by
      by_contra h0
      have hval0 : (e.symm k : ℕ) = 0 := by omega
      have heq0 : e.symm k = ⟨0, by rw [Fintype.card_fin]; omega⟩ := Fin.ext hval0
      exact hk (by simpa [i₀] using congrArg e heq0)
    have hcf := eigenvalues₀_le_lambdaMax_perpProj hd2 hA (e.symm k) hidx
    have heig_eq : hH.eigenvalues k = hH.eigenvalues₀ (e.symm k) := rfl
    exact heig_eq ▸ hcf.trans hlam2
  have hlam1_pos : 0 < A.lambdaMax := lt_of_lt_of_le (by positivity) hlam1
  have hparseval : ∑ k : Fin d, ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 = (d : ℝ) := by
    have hp := parseval_eigenvectorBasis hH (allOnesVec d).ofLp
    have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by simp [dotProduct]
    simpa [hall] using hp
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2) (Finset.mem_univ i₀)
  rw [hparseval] at hsplit
  set defect : ℝ := (d : ℝ) - ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2
  have hdefect_eq : ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 =
      defect := by linarith
  have hquad := quadratic_eq_sum_eigenvalues hH (allOnesVec d).ofLp
  have htoLp : toLp 2 (allOnesVec d).ofLp = allOnesVec d := rfl
  simp_rw [htoLp] at hquad
  rw [h1A1, ← Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ hH.eigenvalues k * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2)
    (Finset.mem_univ i₀), hi₀_eig] at hquad
  have hrest_le : ∑ k ∈ Finset.univ.erase i₀,
        hH.eigenvalues k * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 ≤
      (2 * m * (d : ℝ)⁻¹) * defect := by
    rw [← hdefect_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact mul_le_mul_of_nonneg_right (hother_eig k (Finset.ne_of_mem_erase hk)) (sq_nonneg _)
  have hdiv_le : m * Real.sqrt (d : ℝ) / A.lambdaMax ≤
      ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 + 2 * (Real.sqrt (d : ℝ))⁻¹ * defect := by
    rw [div_le_iff₀ hlam1_pos]
    have h1 : m * Real.sqrt (d : ℝ) ≤
        A.lambdaMax * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 +
          (2 * m * (d : ℝ)⁻¹) * defect := by linarith
    have hdefect_nn : 0 ≤ defect := by
      rw [← hdefect_eq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : (2 * m * (d : ℝ)⁻¹) ≤ 2 * (Real.sqrt (d : ℝ))⁻¹ * A.lambdaMax := by
      have hm_le := mul_le_mul_of_nonneg_left hlam1
        (show 0 ≤ 2 * (Real.sqrt (d : ℝ))⁻¹ by positivity)
      have heq : 2 * (Real.sqrt (d : ℝ))⁻¹ * (m * (Real.sqrt (d : ℝ))⁻¹) =
          2 * m * (d : ℝ)⁻¹ := by
        field_simp [hd_pos.ne', hsqrt_pos.ne']
        rw [Real.sq_sqrt hd_pos.le]
      linarith
    have h3 : (2 * m * (d : ℝ)⁻¹) * defect ≤
        (2 * (Real.sqrt (d : ℝ))⁻¹ * A.lambdaMax) * defect :=
      mul_le_mul_of_nonneg_right h2 hdefect_nn
    linarith
  have hhalf_defect : (1 / 2 : ℝ) * defect ≤
      (1 - 2 * (Real.sqrt (d : ℝ))⁻¹) * defect := by
    have hdefect_nn : 0 ≤ defect := by
      rw [← hdefect_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hinv_le : (Real.sqrt (d : ℝ))⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hsqrt_ge4
    exact mul_le_mul_of_nonneg_right (by linarith) hdefect_nn
  have hstep1 : defect ≤ 2 * ((d : ℝ) - m * Real.sqrt (d : ℝ) / A.lambdaMax) := by
    have h1 : (1 - 2 * (Real.sqrt (d : ℝ))⁻¹) * defect ≤
        (d : ℝ) - m * Real.sqrt (d : ℝ) / A.lambdaMax := by
      linarith [show ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 = (d : ℝ) - defect by ring]
    linarith
  have hEsymm : (m • sparseUnitExpectedGram d).IsSymm := (isSymm_sparseUnitExpectedGram d).smul m
  have hEH : (m • sparseUnitExpectedGram d).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hEsymm
  have hElam : (m • sparseUnitExpectedGram d).lambdaMax = m * (Real.sqrt (d : ℝ))⁻¹ := by
    rw [(isSymm_sparseUnitExpectedGram d).lambdaMax_smul hm.le,
      lambdaMax_sparseUnitExpectedGram hd1]
  have hweyl : A.lambdaMax - m * (Real.sqrt (d : ℝ))⁻¹ ≤
      ‖A - m • sparseUnitExpectedGram d‖ := by
    have hw := _root_.Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hH hEH ⟨0, Fintype.card_pos⟩
    rw [← hH.lambdaMax_eq_eigenvalues₀, ← hEH.lambdaMax_eq_eigenvalues₀, hElam] at hw
    exact (le_abs_self _).trans hw
  have hstep2 : (d : ℝ) - m * Real.sqrt (d : ℝ) / A.lambdaMax ≤
      (d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m := by
    have hrewrite : (d : ℝ) - m * Real.sqrt (d : ℝ) / A.lambdaMax =
        (d : ℝ) * (A.lambdaMax - m * (Real.sqrt (d : ℝ))⁻¹) / A.lambdaMax := by
      field_simp [hlam1_pos.ne', hsqrt_pos.ne']
      calc Real.sqrt (d : ℝ) * ((d : ℝ) * A.lambdaMax - m * Real.sqrt (d : ℝ))
          = (d : ℝ) * (Real.sqrt (d : ℝ) * A.lambdaMax) -
              m * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) := by ring
        _ = (d : ℝ) * (Real.sqrt (d : ℝ) * A.lambdaMax - m) := by
              rw [Real.mul_self_sqrt hd_pos.le]; ring
    rw [hrewrite]
    have hnum : (d : ℝ) * (A.lambdaMax - m * (Real.sqrt (d : ℝ))⁻¹) ≤
        (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ :=
      mul_le_mul_of_nonneg_left hweyl hd_pos.le
    have hnn_rhs : 0 ≤ (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ := by positivity
    calc (d : ℝ) * (A.lambdaMax - m * (Real.sqrt (d : ℝ))⁻¹) / A.lambdaMax
        ≤ ((d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖) / A.lambdaMax :=
          div_le_div_of_nonneg_right hnum hlam1_pos.le
      _ ≤ ((d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖) / (m * (Real.sqrt (d : ℝ))⁻¹) :=
          div_le_div_of_nonneg_left hnn_rhs (by positivity) hlam1
      _ = (d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m := by
          field_simp [hm.ne', hsqrt_pos.ne']
  have hnn_term : 0 ≤ (d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m := by
    positivity
  have hcomb : defect ≤ 2 * ((d : ℝ) * Real.sqrt (d : ℝ) *
      ‖A - m • sparseUnitExpectedGram d‖ / m) :=
    hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
  calc defect
      ≤ 2 * ((d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m) := hcomb
    _ ≤ 4 * ((d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn_term
    _ = 4 * (d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m := by ring

private lemma exists_top_eigenvector_allOnes_split {d : ℕ} (hd16 : 16 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {m : ℝ} (hm : 0 < m)
    (h1A1 : (allOnesVec d).ofLp ⬝ᵥ (A *ᵥ (allOnesVec d).ofLp) = m * Real.sqrt (d : ℝ))
    (hlam1 : m * (Real.sqrt (d : ℝ))⁻¹ ≤ A.lambdaMax)
    (hlam2 : (perpProjMatrix d * A * perpProjMatrix d).lambdaMax ≤ 2 * m * (d : ℝ)⁻¹)
    (hbern_sharp : ‖A - m • sparseUnitExpectedGram d‖ ≤ m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹) :
    ∃ i₀ : Fin d,
      hA.isHermitian.eigenvalues i₀ = A.lambdaMax ∧
      ⟪hA.isHermitian.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 ≤ (d : ℝ) ∧
      ∑ k ∈ Finset.univ.erase i₀,
        ⟪hA.isHermitian.eigenvectorBasis k, allOnesVec d⟫ ^ 2 ≤ 4 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd1
  have hH := hA.isHermitian
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let i₀ : Fin d := e ⟨0, Fintype.card_pos⟩
  have hi₀_eig : hH.eigenvalues i₀ = A.lambdaMax := by
    rw [_root_.Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH, hH.lambdaMax_eq_eigenvalues₀]
  have hdefect := top_eigenvector_allOnes_defect_le hd16 hA.posSemidef hm h1A1 hlam1 hlam2
  have hdefect_le4 : (d : ℝ) - ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 ≤ 4 := by
    have hm1 : 4 * (d : ℝ) * Real.sqrt (d : ℝ) * ‖A - m • sparseUnitExpectedGram d‖ / m ≤
        4 * (d : ℝ) * Real.sqrt (d : ℝ) * (m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹) / m := by
      gcongr
    have hm2 : 4 * (d : ℝ) * Real.sqrt (d : ℝ) *
        (m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹) / m = 4 := by
      field_simp [hm.ne', hd_pos.ne', hsqrt_pos.ne']
    exact hdefect.trans (hm1.trans_eq hm2)
  have hparseval : ∑ k : Fin d, ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 = (d : ℝ) := by
    have hp := parseval_eigenvectorBasis hH (allOnesVec d).ofLp
    have hall : (allOnesVec d).ofLp ⬝ᵥ (allOnesVec d).ofLp = (d : ℝ) := by simp [dotProduct]
    simpa [hall] using hp
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2) (Finset.mem_univ i₀)
  rw [hparseval] at hsplit
  have hnn : 0 ≤ ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨i₀, hi₀_eig, by linarith, by linarith⟩

/-- Deterministic upper bound on `1ᵀ A⁻¹ 1` under the spectral event:
when `16 ≤ d`, `A` is positive definite with `1ᵀ A 1 = m √d`, `m d^{-1/2} ≤ A.lambdaMax`,
`(4 * d)⁻¹ * m ≤ A.lambdaMin`, `(P_⊥ A P_⊥).lambdaMax ≤ 2 * m * d⁻¹`, and
`‖A - m • E₁‖ ≤ m * (d * √d)⁻¹`, we have `1ᵀ A⁻¹ 1 ≤ 17 * d * √d / m`. -/
theorem allOnes_inv_quadratic_le_of_spectral_events {d : ℕ} (hd16 : 16 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {m : ℝ} (hm : 0 < m)
    (h1A1 : (allOnesVec d).ofLp ⬝ᵥ (A *ᵥ (allOnesVec d).ofLp) = m * Real.sqrt (d : ℝ))
    (hlam1 : m * (Real.sqrt (d : ℝ))⁻¹ ≤ A.lambdaMax)
    (hlam_min : (4 * (d : ℝ))⁻¹ * m ≤ A.lambdaMin)
    (hlam2 : (perpProjMatrix d * A * perpProjMatrix d).lambdaMax ≤ 2 * m * (d : ℝ)⁻¹)
    (hbern_sharp : ‖A - m • sparseUnitExpectedGram d‖ ≤ m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹) :
    (allOnesVec d).ofLp ⬝ᵥ (A⁻¹ *ᵥ (allOnesVec d).ofLp) ≤
      17 * (d : ℝ) * Real.sqrt (d : ℝ) / m := by
  obtain ⟨i₀, hi₀_eig, hu₀_le_d, hrest_le4⟩ :=
    exists_top_eigenvector_allOnes_split hd16 hA hm h1A1 hlam1 hlam2 hbern_sharp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have : Nonempty (Fin d) := ⟨i₀⟩
  have hH := hA.isHermitian
  rw [inv_quadratic_eq_sum_eigenvalues hA (allOnesVec d).ofLp]
  have htoLp : toLp 2 (allOnesVec d).ofLp = allOnesVec d := rfl
  simp_rw [htoLp]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2)
    (Finset.mem_univ i₀), hi₀_eig]
  have hterm0 : (A.lambdaMax)⁻¹ * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 ≤
      (d : ℝ) * Real.sqrt (d : ℝ) / m := by
    have hinv1 : (A.lambdaMax)⁻¹ ≤ (m * (Real.sqrt (d : ℝ))⁻¹)⁻¹ :=
      inv_anti₀ (by positivity) hlam1
    calc (A.lambdaMax)⁻¹ * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2
        ≤ (m * (Real.sqrt (d : ℝ))⁻¹)⁻¹ * (d : ℝ) :=
          mul_le_mul hinv1 hu₀_le_d (sq_nonneg _) (by positivity)
      _ = (d : ℝ) * Real.sqrt (d : ℝ) / m := by field_simp [hm.ne', hsqrt_pos.ne']
  have hterm_rest : ∑ k ∈ Finset.univ.erase i₀,
        (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 ≤
      16 * (d : ℝ) / m := by
    have hmin_pos : 0 < (4 * (d : ℝ))⁻¹ * m := by positivity
    have hbound : ∀ k ∈ Finset.univ.erase i₀,
        (hH.eigenvalues k)⁻¹ ≤ ((4 * (d : ℝ))⁻¹ * m)⁻¹ := fun k _ ↦
      inv_anti₀ hmin_pos (hlam_min.trans (hH.lambdaMin_le_eigenvalues k))
    calc ∑ k ∈ Finset.univ.erase i₀,
          (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2
        ≤ ∑ k ∈ Finset.univ.erase i₀,
          ((4 * (d : ℝ))⁻¹ * m)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hbound k hk) (sq_nonneg _)
      _ = ((4 * (d : ℝ))⁻¹ * m)⁻¹ *
          ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ((4 * (d : ℝ))⁻¹ * m)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left hrest_le4 (by positivity)
      _ = 16 * (d : ℝ) / m := by field_simp [hm.ne', hd_pos.ne']; ring
  have h16_le : 16 * (d : ℝ) / m ≤ 16 * ((d : ℝ) * Real.sqrt (d : ℝ) / m) := by
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ d))
    have hpos : 0 ≤ 16 * (d : ℝ) / m := by positivity
    calc 16 * (d : ℝ) / m = (16 * (d : ℝ) / m) * 1 := (mul_one _).symm
      _ ≤ (16 * (d : ℝ) / m) * Real.sqrt (d : ℝ) := mul_le_mul_of_nonneg_left hsqrt1 hpos
      _ = 16 * ((d : ℝ) * Real.sqrt (d : ℝ) / m) := by ring
  calc (A.lambdaMax)⁻¹ * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 +
        ∑ k ∈ Finset.univ.erase i₀,
          (hH.eigenvalues k)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2
      ≤ (d : ℝ) * Real.sqrt (d : ℝ) / m + 16 * ((d : ℝ) * Real.sqrt (d : ℝ) / m) :=
        add_le_add hterm0 (hterm_rest.trans h16_le)
    _ = 17 * (d : ℝ) * Real.sqrt (d : ℝ) / m := by ring

/-- Deterministic upper bound on `1ᵀ (A⁻¹)² 1` under the spectral event:
when `16 ≤ d`, `A` is positive definite with `1ᵀ A 1 = m √d`, `m d^{-1/2} ≤ A.lambdaMax`,
`(4 * d)⁻¹ * m ≤ A.lambdaMin`, `(P_⊥ A P_⊥).lambdaMax ≤ 2 * m * d⁻¹`, and
`‖A - m • E₁‖ ≤ m * (d * √d)⁻¹`, we have `1ᵀ (A⁻¹)² 1 ≤ 65 * d ^ 2 / m ^ 2`. -/
theorem allOnes_inv_sq_quadratic_le_of_spectral_events {d : ℕ} (hd16 : 16 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) {m : ℝ} (hm : 0 < m)
    (h1A1 : (allOnesVec d).ofLp ⬝ᵥ (A *ᵥ (allOnesVec d).ofLp) = m * Real.sqrt (d : ℝ))
    (hlam1 : m * (Real.sqrt (d : ℝ))⁻¹ ≤ A.lambdaMax)
    (hlam_min : (4 * (d : ℝ))⁻¹ * m ≤ A.lambdaMin)
    (hlam2 : (perpProjMatrix d * A * perpProjMatrix d).lambdaMax ≤ 2 * m * (d : ℝ)⁻¹)
    (hbern_sharp : ‖A - m • sparseUnitExpectedGram d‖ ≤ m * ((d : ℝ) * Real.sqrt (d : ℝ))⁻¹) :
    (allOnesVec d).ofLp ⬝ᵥ ((A⁻¹ ^ 2) *ᵥ (allOnesVec d).ofLp) ≤
      65 * (d : ℝ) ^ 2 / m ^ 2 := by
  obtain ⟨i₀, hi₀_eig, hu₀_le_d, hrest_le4⟩ :=
    exists_top_eigenvector_allOnes_split hd16 hA hm h1A1 hlam1 hlam2 hbern_sharp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have : Nonempty (Fin d) := ⟨i₀⟩
  have hH := hA.isHermitian
  rw [inv_sq_quadratic_eq_sum_eigenvalues hA (allOnesVec d).ofLp]
  have htoLp : toLp 2 (allOnesVec d).ofLp = allOnesVec d := rfl
  simp_rw [htoLp]
  rw [← Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ ((hH.eigenvalues k) ^ 2)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2)
    (Finset.mem_univ i₀), hi₀_eig]
  have hterm0 : (A.lambdaMax ^ 2)⁻¹ * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 ≤
      (d : ℝ) ^ 2 / m ^ 2 := by
    have hsq_le : (m * (Real.sqrt (d : ℝ))⁻¹) ^ 2 ≤ A.lambdaMax ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlam1 2
    have hinv1 : (A.lambdaMax ^ 2)⁻¹ ≤ ((m * (Real.sqrt (d : ℝ))⁻¹) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) hsq_le
    calc (A.lambdaMax ^ 2)⁻¹ * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2
        ≤ ((m * (Real.sqrt (d : ℝ))⁻¹) ^ 2)⁻¹ * (d : ℝ) :=
          mul_le_mul hinv1 hu₀_le_d (sq_nonneg _) (by positivity)
      _ = (d : ℝ) ^ 2 / m ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hd_pos.le]
          field_simp [hm.ne', hd_pos.ne']
  have hterm_rest : ∑ k ∈ Finset.univ.erase i₀,
        ((hH.eigenvalues k) ^ 2)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 ≤
      64 * ((d : ℝ) ^ 2 / m ^ 2) := by
    have hmin_pos : 0 < ((4 * (d : ℝ))⁻¹ * m) ^ 2 := by positivity
    have hbound : ∀ k ∈ Finset.univ.erase i₀,
        ((hH.eigenvalues k) ^ 2)⁻¹ ≤ (((4 * (d : ℝ))⁻¹ * m) ^ 2)⁻¹ := fun k _ ↦
      inv_anti₀ hmin_pos (pow_le_pow_left₀ (by positivity)
        (hlam_min.trans (hH.lambdaMin_le_eigenvalues k)) 2)
    calc ∑ k ∈ Finset.univ.erase i₀,
          ((hH.eigenvalues k) ^ 2)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2
        ≤ ∑ k ∈ Finset.univ.erase i₀,
          (((4 * (d : ℝ))⁻¹ * m) ^ 2)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hbound k hk) (sq_nonneg _)
      _ = (((4 * (d : ℝ))⁻¹ * m) ^ 2)⁻¹ *
          ∑ k ∈ Finset.univ.erase i₀, ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (((4 * (d : ℝ))⁻¹ * m) ^ 2)⁻¹ * 4 :=
          mul_le_mul_of_nonneg_left hrest_le4 (by positivity)
      _ = 64 * ((d : ℝ) ^ 2 / m ^ 2) := by field_simp [hm.ne', hd_pos.ne']; ring
  calc (A.lambdaMax ^ 2)⁻¹ * ⟪hH.eigenvectorBasis i₀, allOnesVec d⟫ ^ 2 +
        ∑ k ∈ Finset.univ.erase i₀,
          ((hH.eigenvalues k) ^ 2)⁻¹ * ⟪hH.eigenvectorBasis k, allOnesVec d⟫ ^ 2
      ≤ (d : ℝ) ^ 2 / m ^ 2 + 64 * ((d : ℝ) ^ 2 / m ^ 2) := add_le_add hterm0 hterm_rest
    _ = 65 * (d : ℝ) ^ 2 / m ^ 2 := by ring

end DeterministicSpectralBounds

end Papers.arxiv_2009_09304
