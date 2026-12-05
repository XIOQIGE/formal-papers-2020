module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathieu Chalvidal, Emilie Chouzenoux,
   "Block Distributed Majorize-Minimize Memory Gradient Algorithm and its application to 3D
   image restoration", arXiv:2002.02328 (v1), https://arxiv.org/abs/2002.02328v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_02328.ImageDeblurring

/-!
# Undamped 3D Deblurring Majorant Curvature Counterexample

This module provides a concrete $2 \times 2 \times 2$ 3D volume counterexample under standard Lean
axioms showing that the unshifted (`μ = 0`) Chouzenoux et al. (2013) half-quadratic majorant for
`deblurringObjective` (`Implementation.tex` §3.1, line 23 of `arXiv:2002.02328v1`) satisfies
`IsBlockQuadraticMajorant` yet violates both `HasLiteralMajorantCurvature` and
`HasMajorantCurvatureSqrt` whenever the asynchronous delay bound satisfies `τ ≥ 1`, for every valid
gradient Lipschitz constant `L` of `deblurringObjective`.

## Main declarations

- `Papers.arxiv_2002_02328.counterexample_deblurring_undamped_majorant_curvature`: on a
  $2 \times 2 \times 2$ volume (`N = 8, C = 2, τ = 1`) with $H = 3\,\mathrm{Id}_8$, genuine 3D
  discrete gradients $V^{\mathsf{X}}, V^{\mathsf{Y}}, V^{\mathsf{Z}}$, intensity bounds
  $x_{\min} = 0 < 1 = x_{\max}$, positive weights $\eta = \lambda = \delta = \kappa = 1$, and
  Z-slice blocks `zSliceBlock 2 2 2`, `deblurringBlockMajorant ... 0` (`μ = 0`) violates
  `HasLiteralMajorantCurvature` and `HasMajorantCurvatureSqrt` for every `L` satisfying
  `IsSmoothSemialgebraicObjective`.

## Source correspondence

- `Implementation.tex` (§3.1, line 23): claim that Chouzenoux et al.
  (2013) majorizing matrices for `\eqref{eq_crit}` automatically fulfill Assumption `\ref{Ass:C}`.

## Formalization Notes

Documents and verifies Item 5 of `README.md#formalization-notes` against `arXiv:2002.02328v1`,
justifying the positive damping shift `μ > 0` in `deblurringMajorantFull` and
`deblurringBlockMajorant` for nonzero asynchronous latency `τ ≥ 1`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace MatrixOrder Gradient NNReal

namespace Papers.arxiv_2002_02328

/-- Undamped 3D deblurring curvature counterexample (`N_X = N_Y = N_Z = 2, C = 2, τ = 1`): on the
genuine $2 \times 2 \times 2$ volume with $H = 3\,\mathrm{Id}_8$, discrete 3D gradients
$V^{\mathsf{X}}, V^{\mathsf{Y}}, V^{\mathsf{Z}}$, positive parameters $\eta = \lambda = \delta =
\kappa = 1$, and Z-slice blocks `zSliceBlock 2 2 2`, the unshifted (`μ = 0`) Chouzenoux et al.
(2013) majorant satisfies `IsBlockQuadraticMajorant`, yet violates both
`HasLiteralMajorantCurvature` and `HasMajorantCurvatureSqrt` at delay `τ = 1` for every valid
gradient Lipschitz constant `L` of `deblurringObjective`. -/
theorem counterexample_deblurring_undamped_majorant_curvature :
    let H : Matrix (Fin (2 * 2 * 2)) (Fin (2 * 2 * 2)) ℝ := (3 : ℝ) • 1
    let VX := discreteGradX 2 2 2; let VY := discreteGradY 2 2 2; let VZ := discreteGradZ 2 2 2
    let f := deblurringObjective H 0 0 1 1 1 1 1 VX VY VZ
    let A0 := deblurringBlockMajorant H VX VY VZ 1 1 1 1 0
    IsSmoothSemialgebraicObjective f (deblurringLipschitzConst H VX VY VZ 1 1 1 1) ∧
      IsBlockQuadraticMajorant f A0 ∧
      ∀ (L νLow νBar : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin (2 * 2 * 2)))
        (δ : ℕ → Fin (2 * 2 * 2) → ℕ), IsSmoothSemialgebraicObjective f L →
        ¬ HasLiteralMajorantCurvature A0 x δ (fun _ ↦ zSliceBlock 2 2 2) L 1 νLow νBar ∧
        ¬ HasMajorantCurvatureSqrt A0 x δ
          (fun k ↦ zSliceBlock 2 2 2 ⟨k % 2, Nat.mod_lt k (by decide)⟩) L 1 νLow νBar := by
  intro H VX VY VZ f A0
  refine ⟨isSmoothSemialgebraicObjective_deblurringObjective H 0 VX VY VZ zero_le_one zero_lt_one
    zero_le_one zero_lt_one zero_le_one, isBlockQuadraticMajorant_deblurringBlockMajorant H 0 VX VY
    VZ zero_le_one zero_lt_one zero_le_one zero_lt_one zero_le_one le_rfl,
    fun L νLow νBar x δ hfL ↦ ?_⟩
  let u₁ : EuclideanSpace ℝ (Fin (2 * 2 * 2)) := WithLp.toLp 2 (fun _ ↦ 1)
  let u₂ : EuclideanSpace ℝ (Fin (2 * 2 * 2)) := WithLp.toLp 2 (fun _ ↦ 2)
  have htriple : ∀ (M D : Matrix (Fin (2 * 2 * 2)) (Fin (2 * 2 * 2)) ℝ)
      (v : Fin (2 * 2 * 2) → ℝ), M *ᵥ v = 0 → (Mᵀ * D * M) *ᵥ v = 0 := fun M D v hv ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hgrad_c : ∀ t : ℝ, (1 : ℝ) ≤ t →
      gradient f (WithLp.toLp 2 fun _ ↦ t) = WithLp.toLp 2 (fun _ ↦ 9 * t + 2 * (t - 1)) := by
    intro t ht; dsimp only [f]
    rw [gradient_deblurringObjective H 0 1 1 1 VX VY VZ zero_le_one zero_lt_one _,
      deblurringGrad_def, nearestPointProj_intensityBox zero_le_one]
    have hX : VX *ᵥ (fun _ ↦ t) = 0 := by
      ext n; obtain ⟨⟨ix, iy, iz⟩, rfl⟩ := (voxelEquiv 2 2 2).surjective n
      rw [discreteGradX_mulVec_voxelEquiv]; simp
    have hY : VY *ᵥ (fun _ ↦ t) = 0 := by
      ext n; obtain ⟨⟨ix, iy, iz⟩, rfl⟩ := (voxelEquiv 2 2 2).surjective n
      rw [discreteGradY_mulVec_voxelEquiv]; simp
    have hZ : VZ *ᵥ (fun _ ↦ t) = 0 := by
      ext n; obtain ⟨⟨ix, iy, iz⟩, rfl⟩ := (voxelEquiv 2 2 2).surjective n
      rw [discreteGradZ_mulVec_voxelEquiv]; simp
    have hXY0 : (VXᵀ * Matrix.diagonal (tvWeight VX VY 1 1 (WithLp.toLp 2 fun _ ↦ t)) * VX +
        VYᵀ * Matrix.diagonal (tvWeight VX VY 1 1 (WithLp.toLp 2 fun _ ↦ t)) * VY) *ᵥ
          (fun _ ↦ t) = 0 := by
      rw [Matrix.add_mulVec, htriple VX _ _ hX, htriple VY _ _ hY, add_zero]
    have hZ0 : (VZᵀ * VZ) *ᵥ (fun _ ↦ t) = 0 := by
      rw [← Matrix.mulVec_mulVec, hZ, Matrix.mulVec_zero]
    ext n; dsimp only [WithLp.ofLp_toLp]
    rw [hXY0, hZ0]
    simp [H, Matrix.smul_mulVec, min_eq_left ht]; ring
  have hL_ge : 11 ≤ L := by
    have hlip := hfL.norm_gradient_sub_le u₂ u₁
    have hdiff : gradient f u₂ - gradient f u₁ = (11 : ℝ) • (u₂ - u₁) := by
      rw [hgrad_c 2 (by norm_num), hgrad_c 1 le_rfl]; ext n; simp [u₁, u₂]; norm_num
    have hpos : 0 < ‖u₂ - u₁‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h := congr_fun (congrArg WithLp.ofLp h0) 0; simp [u₁, u₂] at h; norm_num at h
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)] at hlip
    exact le_of_mul_le_mul_right hlip hpos
  let S₀ := zSliceBlock 2 2 2 0; let e : EuclideanSpace ℝ S₀ := WithLp.toLp 2 (fun _ ↦ 1)
  let w := blockEmbed S₀ e
  have hw : ∀ ix iy iz, w.ofLp (voxelEquiv 2 2 2 (ix, iy, iz)) = if iz = 0 then 1 else 0 := by
    intro ix iy iz; dsimp only [w]
    by_cases h : iz = 0
    · subst h; simp only [↓reduceIte]
      exact blockEmbed_ofLp_of_mem S₀ e
        ((voxelEquiv_mem_zSliceBlock_iff 2 2 2 ix iy 0 0).mpr rfl)
    · simp only [h, ↓reduceIte]
      exact blockEmbed_ofLp_of_notMem S₀ e
        (mt (voxelEquiv_mem_zSliceBlock_iff 2 2 2 ix iy iz 0).mp h)
  have he_sq : ‖e‖ ^ 2 = 4 := by
    rw [← norm_blockEmbed S₀ e, show blockEmbed S₀ e = w from rfl, EuclideanSpace.norm_sq_eq,
      ← (voxelEquiv 2 2 2).sum_comp]
    simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, Fin.sum_univ_two, hw]; norm_num
  have hA0_quad : ∀ z, Matrix.energyQuad (A0 S₀ z) e.ofLp = 52 := fun z ↦ by
    have hwX : VX *ᵥ w.ofLp = 0 := by
      ext n; obtain ⟨⟨ix, iy, iz⟩, rfl⟩ := (voxelEquiv 2 2 2).surjective n
      rw [discreteGradX_mulVec_voxelEquiv]; simp [hw]
    have hwY : VY *ᵥ w.ofLp = 0 := by
      ext n; obtain ⟨⟨ix, iy, iz⟩, rfl⟩ := (voxelEquiv 2 2 2).surjective n
      rw [discreteGradY_mulVec_voxelEquiv]; simp [hw]
    dsimp only [A0]
    rw [deblurringBlockMajorant_def,
      ← energyQuad_blockEmbed (deblurringMajorantFull H VX VY VZ 1 1 1 1 0 z) S₀ e,
      show blockEmbed S₀ e = w from rfl]
    change w.ofLp ⬝ᵥ (deblurringMajorantFull H VX VY VZ 1 1 1 1 0 z *ᵥ w.ofLp) = 52
    rw [deblurringMajorantFull_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
      Matrix.add_mulVec, htriple VX _ _ hwX, htriple VY _ _ hwY]
    simp only [add_zero, Matrix.smul_mulVec, Matrix.one_mulVec, H, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [← Matrix.mulVec_mulVec w.ofLp VZᵀ VZ, Matrix.dotProduct_mulVec w.ofLp VZᵀ,
      Matrix.vecMul_transpose]
    dsimp only [VZ]
    simp only [dotProduct, ← (voxelEquiv 2 2 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
      discreteGradZ_mulVec_voxelEquiv, hw]; norm_num
  have hrefute : ¬ (0 < νLow ∧
      (L * Real.sqrt (1 : ℕ) + νLow) • (1 : Matrix S₀ S₀ ℝ) ≤
        gammaMatrix A0 S₀ (delayedReadVec x δ 0) (x 0)) := by
    rintro ⟨hν, hlo⟩
    have hnn := (Matrix.le_iff.mp hlo).energyQuad_nonneg e.ofLp
    rw [Matrix.energyQuad_apply, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.energyQuad_apply,
      ← Matrix.energyQuad_apply, energyQuad_smul_one, gammaMatrix_def, Matrix.energyQuad_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      ← Matrix.energyQuad_apply, ← Matrix.energyQuad_apply, hA0_quad, hA0_quad, he_sq,
      Nat.cast_one, Real.sqrt_one, mul_one] at hnn
    linarith
  exact ⟨fun h ↦ hrefute ⟨h.1, (h.2.2 0 0).1⟩, fun h ↦ hrefute ⟨h.1, (h.2.2 0).1⟩⟩

end Papers.arxiv_2002_02328
