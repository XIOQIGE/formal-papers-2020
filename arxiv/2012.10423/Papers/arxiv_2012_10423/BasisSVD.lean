module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Bemporad and Gionata Cimini,
   "Reduction of the Number of Variables in Parametric Constrained Least-Squares Problems",
   arXiv:2012.10423 (v1), https://arxiv.org/abs/2012.10423v1. Original paper copyright (c) 2020
   Alberto Bemporad and Gionata Cimini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2012_10423.EqualityElimination
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Affine Basis Parameterization and Economy-SVD PCA Variable Reduction

Section 3 (`\label{sec:basis-SVD}`, intro and Section 3.1, L290–359) of Alberto Bemporad and
Gionata Cimini, *"Reduction of the Number of Variables in Parametric Constrained Least-Squares
Problems"*, `arXiv:2012.10423v1`: affine basis parameterization (`basisLift`), repaired
unconstrained solution (`sUnc`) and QR constrained optimality (`isPCLSOpt_sUnc_lift_of_qr`),
reduced CLS problem (`reducedClsCost`, `IsReducedFeasible`, `liftReducedSol`, `sInf`
monotonicity, exact recovery), and PCA / economy-SVD basis (`sampleMean`, `centeredSampleMatrix`,
`pcaBasis`, `pcaCoords`, `pca_recon_le_of_any_basis_and_center`).

## Main declarations & source correspondence

- `\label{sec:basis-SVD}`, `\label{eq:s-basis}`–`\label{eq:unconstrained_sol}` (L290–313):
  `elimClsCost`, `basisLift`, `rank_eq_width_iff_mulVec_injective`,
  `basisLift_injective_iff_rank_eq`, `sUnc`, `isUnit_reducedGram_iff_mulVec_injective`,
  `isLeastSquaresSol_sUnc`, `existsUnique_elimClsCost_min_sUnc`, `isLeast_pclsCost_sUnc_lift`,
  `range_qTwo_eq_ker_of_qr`, `isPCLSOpt_sUnc_lift_of_qr`, `isLeast_pclsCost_sUnc_lift_of_qr`,
  `exists_qr_isPCLSOpt_sUnc_lift`, `exists_counterexample_unconstrained_sol_missing_transpose`.
- `\label{eq:pCLS-cost-r-v}`–`\label{eq:zstar-r}` (L314–327): `basePoint`, `reducedClsCost`,
  `IsReducedFeasible`, `liftReducedSol`, `mulVec_liftReducedSol_eq_of_ker`,
  `isReducedFeasible_iff_mulVec_liftReducedSol_le`, `sInf_elimClsCost_le_sInf_reducedClsCost`,
  `sInf_pclsCost_le_sInf_reducedClsCost`, `exists_isLeast_reducedClsCost_of_mem_affine_range`.
- `\label{eq:svd-W}`, `\label{eq:PCA-basis}` (L329–359): `sampleMean`, `centeredSampleMatrix`,
  `sum_norm_sub_sampleMean_sq_le`, `sum_norm_sub_sampleMean_sq_lt`, `svdLeadingBasis`, `pcaBasis`,
  `exists_economy_svd_of_le`, `rank_mul_transpose_le`, `sum_sq_singularValues_le_sample_recon_sq`,
  `frobenius_norm_sub_mul_svdLeadingBasis_sq`, `pcaCoords`,
  `sum_norm_pca_recon_sq_eq_sum_sq_singularValues`, `pca_recon_le_of_any_basis_and_center`.

## Formalization Notes

1. **Missing `A'` factor in `\eqref{eq:unconstrained_sol}` (`arXiv:2012.10423v1`, L309)**: Eq. `(8)`
   prints `s^*_u = (Q_2' A' A Q_2)^{-1} Q_2' (b - A \bar z)`, omitting `A'` before `b - A \bar z`,
   which fails to minimize `elimClsCost`
   (`exists_counterexample_unconstrained_sol_missing_transpose`); the exact minimizer is `sUnc`.
-/

@[expose] public section

namespace Papers.arxiv_2012_10423

open scoped Matrix InnerProductSpace ComplexOrder

/-! ### 1. Affine basis parameterization and unconstrained least-squares shortcut -/

section AffineBasisAndUnconstrained
variable {n_c n_e n_i ℓ n m : ℕ}

/-- Equality-eliminated CLS objective `(1 / 2) * ‖(A * Q₂) *ᵥ s - (b - A *ᵥ zBar)‖₂²`
(`\eqref{eq:pCLS-cost-r}`). -/
noncomputable def elimClsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (s : Fin n → ℝ) : ℝ :=
  pclsCost (A * Q₂) (b - A *ᵥ zBar) s
/-- Definitional formula for `elimClsCost`. -/
theorem elimClsCost_def (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (s : Fin n → ℝ) :
    elimClsCost A Q₂ b zBar s =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((A * Q₂) *ᵥ s - (b - A *ᵥ zBar))‖ ^ 2 := by
  rw [elimClsCost, pclsCost_def]
/-- Direct identification of `elimClsCost` with reduced `pclsCost`. -/
theorem elimClsCost_eq_pclsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (s : Fin n → ℝ) :
    elimClsCost A Q₂ b zBar s = pclsCost (A * Q₂) (b - A *ᵥ zBar) s := rfl
@[simp, grind =]
theorem elimClsCost_eq_pclsCost_lift (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (s : Fin n → ℝ) :
    elimClsCost A Q₂ b zBar s = pclsCost A b (zBar + Q₂ *ᵥ s) := by
  rw [elimClsCost_def, pclsCost_def, show (A * Q₂) *ᵥ s - (b - A *ᵥ zBar) =
    A *ᵥ (zBar + Q₂ *ᵥ s) - b from by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]; abel]

/-- Affine basis parameterization `s = φ₀ + Φ *ᵥ v` (`\eqref{eq:s-basis}`). -/
def basisLift (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) : Fin n → ℝ :=
  φ₀ + Φ *ᵥ v
/-- Definitional formula for `basisLift`. -/
theorem basisLift_def (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    basisLift φ₀ Φ v = φ₀ + Φ *ᵥ v := rfl
@[simp, grind =]
theorem basisLift_apply (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ)
    (j : Fin n) : basisLift φ₀ Φ v j = φ₀ j + (Φ *ᵥ v) j := rfl
@[simp, grind =]
theorem basisLift_zero (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) :
    basisLift φ₀ Φ 0 = φ₀ := by simp [basisLift_def]
/-- Full column rank `Φ.rank = m` holds if and only if `Φ.mulVec` is injective. -/
theorem rank_eq_width_iff_mulVec_injective (Φ : Matrix (Fin n) (Fin m) ℝ) :
    Φ.rank = m ↔ Function.Injective Φ.mulVec := by simpa using Φ.rank_eq_card_iff_mulVec_injective
/-- The affine parameterization `basisLift φ₀ Φ` is injective (no wasted degrees of freedom in
`v`, L300–301) if and only if `Φ` has full column rank `Φ.rank = m`. -/
theorem basisLift_injective_iff_rank_eq (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) :
    Function.Injective (basisLift φ₀ Φ) ↔ Φ.rank = m := by
  rw [rank_eq_width_iff_mulVec_injective]
  exact ⟨fun h _ _ hw ↦ h (by simp only [basisLift_def, hw]), fun h _ _ hw ↦ h (add_left_cancel hw)⟩

/-- Repaired unconstrained least-squares solution
`s^*_u = (Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ *ᵥ ((Q₂ᵀ * Aᵀ) *ᵥ (b - A *ᵥ zBar))` (`\eqref{eq:unconstrained_sol}`,
with the omitted `Aᵀ` factor restored). -/
noncomputable def sUnc (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) : Fin n → ℝ :=
  (Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ *ᵥ ((Q₂ᵀ * Aᵀ) *ᵥ (b - A *ᵥ zBar))
/-- Definitional formula for `sUnc`. -/
theorem sUnc_def (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) :
    sUnc A Q₂ b zBar = (Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ *ᵥ ((Q₂ᵀ * Aᵀ) *ᵥ (b - A *ᵥ zBar)) := rfl
private lemma reducedGram_eq_conjTranspose_mul_self (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) : Q₂ᵀ * Aᵀ * A * Q₂ = (A * Q₂)ᴴ * (A * Q₂) := by
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc]
/-- Nonsingularity of `Q₂ᵀ * Aᵀ * A * Q₂` is equivalent to injectivity of `(A * Q₂).mulVec`. -/
theorem isUnit_reducedGram_iff_mulVec_injective (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) :
    IsUnit (Q₂ᵀ * Aᵀ * A * Q₂) ↔ Function.Injective (A * Q₂).mulVec := by
  rw [reducedGram_eq_conjTranspose_mul_self,
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective]
/-- Under `IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)`, `sUnc A Q₂ b zBar` is a Euclidean least-squares minimizer
for `(A * Q₂, b - A *ᵥ zBar)`. -/
theorem isLeastSquaresSol_sUnc {A : Matrix (Fin n_c) (Fin ℓ) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)) (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) :
    (A * Q₂).IsLeastSquaresSol (WithLp.toLp 2 (b - A *ᵥ zBar))
      (WithLp.toLp 2 (sUnc A Q₂ b zBar)) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, ← reducedGram_eq_conjTranspose_mul_self, sUnc_def,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec _ _ (Q₂ᵀ * Aᵀ * A * Q₂)⁻¹,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram), Matrix.one_mulVec,
    show (A * Q₂)ᴴ = Q₂ᵀ * Aᵀ from by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]]
/-- Global minimization of `elimClsCost` at `sUnc` whenever `Q₂ᵀ * Aᵀ * A * Q₂` is invertible. -/
theorem elimClsCost_sUnc_le {A : Matrix (Fin n_c) (Fin ℓ) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)) (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (s : Fin n → ℝ) :
    elimClsCost A Q₂ b zBar (sUnc A Q₂ b zBar) ≤ elimClsCost A Q₂ b zBar s := by
  have hls := isLeastSquaresSol_sUnc hGram b zBar (WithLp.toLp 2 s)
  change ‖WithLp.toLp 2 ((A * Q₂) *ᵥ sUnc A Q₂ b zBar - (b - A *ᵥ zBar))‖ ≤
    ‖WithLp.toLp 2 ((A * Q₂) *ᵥ s - (b - A *ᵥ zBar))‖ at hls
  rw [elimClsCost_def, elimClsCost_def]; linarith [pow_le_pow_left₀ (norm_nonneg _) hls 2]
/-- Under `IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)`, `s` attains the unconstrained minimum value of
`elimClsCost A Q₂ b zBar` if and only if `s = sUnc A Q₂ b zBar`. -/
theorem elimClsCost_eq_sUnc_iff {A : Matrix (Fin n_c) (Fin ℓ) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)) (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (s : Fin n → ℝ) :
    elimClsCost A Q₂ b zBar s = elimClsCost A Q₂ b zBar (sUnc A Q₂ b zBar) ↔
      s = sUnc A Q₂ b zBar := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg _ h⟩
  have hls_s : (A * Q₂).IsLeastSquaresSol (WithLp.toLp 2 (b - A *ᵥ zBar)) (WithLp.toLp 2 s) := by
    intro y; obtain ⟨s', rfl⟩ : ∃ s' : Fin n → ℝ, WithLp.toLp 2 s' = y := ⟨y.ofLp, rfl⟩
    have hle := elimClsCost_sUnc_le hGram b zBar s'
    rw [← heq, elimClsCost_def, elimClsCost_def] at hle
    change ‖WithLp.toLp 2 ((A * Q₂) *ᵥ s - (b - A *ᵥ zBar))‖ ≤
      ‖WithLp.toLp 2 ((A * Q₂) *ᵥ s' - (b - A *ᵥ zBar))‖
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  exact (isUnit_reducedGram_iff_mulVec_injective A Q₂).mp hGram <| congrArg WithLp.ofLp <|
    (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls_s).trans
      (Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp (isLeastSquaresSol_sUnc hGram b zBar)).symm
/-- **Unique unconstrained least-squares optimality of `sUnc`.** When `IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)`,
`sUnc A Q₂ b zBar` is the unique global minimizer of `elimClsCost A Q₂ b zBar`. -/
theorem existsUnique_elimClsCost_min_sUnc {A : Matrix (Fin n_c) (Fin ℓ) ℝ}
    {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ} (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂))
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) :
    ∃! s : Fin n → ℝ, ∀ s' : Fin n → ℝ, elimClsCost A Q₂ b zBar s ≤ elimClsCost A Q₂ b zBar s' :=
  ⟨sUnc A Q₂ b zBar, elimClsCost_sUnc_le hGram b zBar, fun s hs ↦
    (elimClsCost_eq_sUnc_iff hGram b zBar s).mp
      (le_antisymm (hs (sUnc A Q₂ b zBar)) (elimClsCost_sUnc_le hGram b zBar s))⟩
/-- Feasibility of `z^*_u = zBar + Q₂ *ᵥ sUnc` when `C *ᵥ zBar = e`, `C * Q₂ = 0`, and
`(G * Q₂) *ᵥ sUnc ≤ g - G *ᵥ zBar` (L312–313). -/
theorem sUnc_lift_feasible (A : Matrix (Fin n_c) (Fin ℓ) ℝ) {C : Matrix (Fin n_e) (Fin ℓ) ℝ}
    {G : Matrix (Fin n_i) (Fin ℓ) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ} (b : Fin n_c → ℝ)
    {e : Fin n_e → ℝ} {g : Fin n_i → ℝ} {zBar : Fin ℓ → ℝ} (hzBar : C *ᵥ zBar = e)
    (hCQ : C * Q₂ = 0) (hIneq : (G * Q₂) *ᵥ sUnc A Q₂ b zBar ≤ g - G *ᵥ zBar) :
    let zUnc := zBar + Q₂ *ᵥ sUnc A Q₂ b zBar; C *ᵥ zUnc = e ∧ G *ᵥ zUnc ≤ g := by
  refine ⟨by rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hCQ, Matrix.zero_mulVec, add_zero, hzBar],
    fun i ↦ ?_⟩
  have hi := hIneq i; rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢; linarith
/-- **Exact full-space CLS optimality of `z^*_u = zBar + Q₂ *ᵥ sUnc` when active-free (L312–313).**
When `Q₂` spans `ker C`, `C *ᵥ zBar = e`, `IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)`, and
`(G * Q₂) *ᵥ sUnc ≤ g - G *ᵥ zBar`, `zBar + Q₂ *ᵥ sUnc A Q₂ b zBar` globally minimizes
`pclsCost A b` over `{z : Fin ℓ → ℝ | C *ᵥ z = e ∧ G *ᵥ z ≤ g}`. -/
theorem isLeast_pclsCost_sUnc_lift {A : Matrix (Fin n_c) (Fin ℓ) ℝ}
    {C : Matrix (Fin n_e) (Fin ℓ) ℝ} {G : Matrix (Fin n_i) (Fin ℓ) ℝ}
    {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ} (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂))
    (b : Fin n_c → ℝ) {e : Fin n_e → ℝ} {g : Fin n_i → ℝ} {zBar : Fin ℓ → ℝ}
    (hzBar : C *ᵥ zBar = e) (hKer : LinearMap.range Q₂.mulVecLin = LinearMap.ker C.mulVecLin)
    (hIneq : (G * Q₂) *ᵥ sUnc A Q₂ b zBar ≤ g - G *ᵥ zBar) :
    IsLeast (pclsCost A b '' {z : Fin ℓ → ℝ | C *ᵥ z = e ∧ G *ᵥ z ≤ g})
      (pclsCost A b (zBar + Q₂ *ᵥ sUnc A Q₂ b zBar)) := by
  have hCQ : C * Q₂ = 0 := by
    ext i j; have h0 := LinearMap.mem_ker.mp (hKer ▸ LinearMap.mem_range_self _ (Pi.single j 1))
    simp only [Matrix.coe_mulVecLin, Matrix.mulVec_mulVec] at h0
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 i
  refine ⟨⟨zBar + Q₂ *ᵥ sUnc A Q₂ b zBar, sUnc_lift_feasible A b hzBar hCQ hIneq, rfl⟩, ?_⟩
  rintro _ ⟨z, ⟨hzC, _⟩, rfl⟩
  have hker : z - zBar ∈ LinearMap.ker C.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.coe_mulVecLin, Matrix.mulVec_sub, hzC, hzBar, sub_self]
  obtain ⟨s, hs⟩ := LinearMap.mem_range.mp (hKer.symm ▸ hker)
  rw [show z = zBar + Q₂ *ᵥ s from by change Q₂ *ᵥ s = z - zBar at hs; rw [hs, add_sub_cancel],
    ← elimClsCost_eq_pclsCost_lift, ← elimClsCost_eq_pclsCost_lift]
  exact elimClsCost_sUnc_le hGram b zBar s
/-- Under the QR equality-elimination assumptions `Q₁ᵀ * Q₁ = 1`, `Q₁ᵀ * Q₂ = 0`,
`Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1`, `IsUnit R₁`, and `Cᵀ = Q₁ * R₁`, the range of `Q₂.mulVecLin` equals
`ker C.mulVecLin`. -/
theorem range_qTwo_eq_ker_of_qr {C : Matrix (Fin n_e) (Fin ℓ) ℝ}
    {Q₁ : Matrix (Fin ℓ) (Fin n_e) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁) :
    LinearMap.range Q₂.mulVecLin = LinearMap.ker C.mulVecLin := by
  ext z; rw [LinearMap.mem_range, LinearMap.mem_ker, Matrix.coe_mulVecLin, Matrix.coe_mulVecLin,
    mulVec_eq_iff_exists_zOfS hQ₁ hQ₁₂ hproj hR₁ hCT 0 z]
  simp only [zOfS_def, zBar_zero, add_zero, eq_comm]
/-- **QR-eliminated `IsPCLSOpt` optimality of `zBar Q₁ R₁ e + Q₂ *ᵥ sUnc`.** Directly combines
`isPCLSOpt_zOfS_iff` with `elimClsCost_sUnc_le`. -/
theorem isPCLSOpt_sUnc_lift_of_qr {A : Matrix (Fin n_c) (Fin ℓ) ℝ}
    {C : Matrix (Fin n_e) (Fin ℓ) ℝ} {G : Matrix (Fin n_i) (Fin ℓ) ℝ}
    {Q₁ : Matrix (Fin ℓ) (Fin n_e) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)) (b : Fin n_c → ℝ) {e : Fin n_e → ℝ} {g : Fin n_i → ℝ}
    (hIneq : (G * Q₂) *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e) ≤ g - G *ᵥ zBar Q₁ R₁ e) :
    IsPCLSOpt A b C e G g (zBar Q₁ R₁ e + Q₂ *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e)) := by
  rw [show zBar Q₁ R₁ e + Q₂ *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e) =
      zOfS Q₁ Q₂ R₁ e (sUnc A Q₂ b (zBar Q₁ R₁ e)) from by rw [zOfS_def, add_comm],
    isPCLSOpt_zOfS_iff hQ₁ hQ₁₂ hproj hR₁ hCT, isReducedCLSOpt_def]
  exact ⟨fun i ↦ hIneq i, fun s' _ ↦ by
    simpa only [← elimClsCost_eq_pclsCost] using elimClsCost_sUnc_le hGram b _ s'⟩
/-- **`IsLeast` optimality of `zBar Q₁ R₁ e + Q₂ *ᵥ sUnc` under QR equality elimination.**
Connects `range_qTwo_eq_ker_of_qr` and `isLeast_pclsCost_sUnc_lift` to `IsPCLSFeasible`. -/
theorem isLeast_pclsCost_sUnc_lift_of_qr {A : Matrix (Fin n_c) (Fin ℓ) ℝ}
    {C : Matrix (Fin n_e) (Fin ℓ) ℝ} {G : Matrix (Fin n_i) (Fin ℓ) ℝ}
    {Q₁ : Matrix (Fin ℓ) (Fin n_e) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    {R₁ : Matrix (Fin n_e) (Fin n_e) ℝ} (hQ₁ : Q₁ᵀ * Q₁ = 1) (hQ₁₂ : Q₁ᵀ * Q₂ = 0)
    (hproj : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ = 1) (hR₁ : IsUnit R₁) (hCT : Cᵀ = Q₁ * R₁)
    (hGram : IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)) (b : Fin n_c → ℝ) {e : Fin n_e → ℝ} {g : Fin n_i → ℝ}
    (hIneq : (G * Q₂) *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e) ≤ g - G *ᵥ zBar Q₁ R₁ e) :
    IsLeast (pclsCost A b '' {z : Fin ℓ → ℝ | IsPCLSFeasible C e G g z})
      (pclsCost A b (zBar Q₁ R₁ e + Q₂ *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e))) := by
  rw [show {z : Fin ℓ → ℝ | IsPCLSFeasible C e G g z} = {z : Fin ℓ → ℝ | C *ᵥ z = e ∧ G *ᵥ z ≤ g}
    from by ext z; simp [isPCLSFeasible_iff, Pi.le_def]]
  exact isLeast_pclsCost_sUnc_lift hGram b (mulVec_zBar hQ₁ hR₁ hCT e)
    (range_qTwo_eq_ker_of_qr hQ₁ hQ₁₂ hproj hR₁ hCT) hIneq

/-- **End-to-end QR equality elimination and `sUnc` optimality from `exists_qr_eq_elim`.**
Whenever `n_e ≤ ℓ` and `C.rank = n_e`, `exists_qr_eq_elim` yields `Q, R₁` such that
`zBar Q₁ R₁ e + Q₂ *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e)` is both `IsPCLSOpt` and `IsLeast` whenever
`Q₂ᵀ * Aᵀ * A * Q₂` is invertible and `sUnc` satisfies the reduced inequalities. -/
theorem exists_qr_isPCLSOpt_sUnc_lift (hne : n_e ≤ ℓ) {C : Matrix (Fin n_e) (Fin ℓ) ℝ}
    (hrank : C.rank = n_e) (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (b : Fin n_c → ℝ)
    (e : Fin n_e → ℝ) (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (g : Fin n_i → ℝ) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin ℓ) ℝ, ∃ R₁ : Matrix (Fin n_e) (Fin n_e) ℝ,
      let Q₁ : Matrix (Fin ℓ) (Fin n_e) ℝ := Q.submatrix id (Fin.castLE hne)
      let Q₂ : Matrix (Fin ℓ) (Fin (ℓ - n_e)) ℝ :=
        Q.submatrix id (fun t : Fin (ℓ - n_e) ↦ ⟨n_e + t.1, by omega⟩)
      R₁.IsUpperTriangular ∧ (∀ j : Fin n_e, 0 < R₁ j j) ∧ IsUnit R₁ ∧ Cᵀ = Q₁ * R₁ ∧
        (IsUnit (Q₂ᵀ * Aᵀ * A * Q₂) →
          (G * Q₂) *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e) ≤ g - G *ᵥ zBar Q₁ R₁ e →
          IsPCLSOpt A b C e G g (zBar Q₁ R₁ e + Q₂ *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e)) ∧
            IsLeast (pclsCost A b '' {z : Fin ℓ → ℝ | IsPCLSFeasible C e G g z})
              (pclsCost A b (zBar Q₁ R₁ e + Q₂ *ᵥ sUnc A Q₂ b (zBar Q₁ R₁ e)))) := by
  obtain ⟨Q, hQ, R₁, htri, hpos, hR₁, -, hCT, hQ₁u, -, hQ₁₂, hproj, -, -⟩ :=
    exists_qr_eq_elim hne hrank
  have hQ₁ : (Q.submatrix id (Fin.castLE hne))ᵀ * Q.submatrix id (Fin.castLE hne) = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.isUnitaryCols_iff.mp hQ₁u
  exact ⟨Q, hQ, R₁, htri, hpos, hR₁, hCT, fun hGram hIneq ↦
    ⟨isPCLSOpt_sUnc_lift_of_qr hQ₁ hQ₁₂ hproj hR₁ hCT hGram b hIneq,
      isLeast_pclsCost_sUnc_lift_of_qr hQ₁ hQ₁₂ hproj hR₁ hCT hGram b hIneq⟩⟩

/-- Counterexample to the literal formula in `\eqref{eq:unconstrained_sol}` (`arXiv:2012.10423v1`,
L309): on `n_c = ℓ = 3`, `n_e = 1`, `n = 2` satisfying `C.rank = 1`, `Q₂.IsUnitaryCols`,
`LinearMap.range Q₂.mulVecLin = LinearMap.ker C.mulVecLin`, `C *ᵥ zBar = e`, and
`IsUnit (Q₂ᵀ * Aᵀ * A * Q₂)`, `(Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ *ᵥ (Q₂ᵀ *ᵥ (b - A *ᵥ zBar))` strictly fails
to minimize `elimClsCost A Q₂ b zBar`, whereas `sUnc` achieves zero residual. -/
theorem exists_counterexample_unconstrained_sol_missing_transpose :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 1) (Fin 3) ℝ)
      (Q₂ : Matrix (Fin 3) (Fin 2) ℝ) (b zBar : Fin 3 → ℝ) (e : Fin 1 → ℝ),
      C.rank = 1 ∧ Q₂.IsUnitaryCols ∧
        LinearMap.range Q₂.mulVecLin = LinearMap.ker C.mulVecLin ∧
        C *ᵥ zBar = e ∧ IsUnit (Q₂ᵀ * Aᵀ * A * Q₂) ∧
        elimClsCost A Q₂ b zBar (sUnc A Q₂ b zBar) <
          elimClsCost A Q₂ b zBar ((Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ *ᵥ (Q₂ᵀ *ᵥ (b - A *ᵥ zBar))) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of ![![(1 : ℝ), 0, 0]]
  let Q₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 0], ![0, 1]]
  let b : Fin 3 → ℝ := ![0, 4, 9]; let zBar : Fin 3 → ℝ := 0; let e : Fin 1 → ℝ := 0
  have hQ₂ : Q₂.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Q₂, Matrix.mul_apply, Fin.sum_univ_three]
  have hC_rank : C.rank = 1 := by
    rw [Matrix.rank, LinearMap.range_eq_top.mpr fun y ↦ ⟨![y 0, 0, 0], by
      ext i; fin_cases i; simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three]⟩, finrank_top]
    simp
  have hKer : LinearMap.range Q₂.mulVecLin = LinearMap.ker C.mulVecLin := by
    ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.coe_mulVecLin]; refine ⟨?_, ?_⟩
    · rintro ⟨s, rfl⟩; ext i; fin_cases i
      simp [C, Q₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    · intro hx; have hx0 : x 0 = 0 := by
        simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hx 0
      exact ⟨![x 1, x 2], by
        ext j; fin_cases j <;> simp [Q₂, hx0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hGramEq : Q₂ᵀ * Aᵀ * A * Q₂ = Matrix.diagonal ![(4 : ℝ), 9] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q₂, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hInv : (Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ = Matrix.diagonal ![(4 : ℝ)⁻¹, 9⁻¹] := by
    rw [hGramEq]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hsUnc : sUnc A Q₂ b zBar = ![2, 3] := by
    rw [sUnc_def, hInv]; ext i; fin_cases i <;>
      simp [A, Q₂, b, zBar, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two] <;>
      norm_num
  have hsPaper : (Q₂ᵀ * Aᵀ * A * Q₂)⁻¹ *ᵥ (Q₂ᵀ *ᵥ (b - A *ᵥ zBar)) = ![1, 1] := by
    rw [hInv]; ext i; fin_cases i <;>
      simp [A, Q₂, b, zBar, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  refine ⟨A, C, Q₂, b, zBar, e, hC_rank, hQ₂, hKer, by simp [zBar, e], ?_, ?_⟩
  · rw [hGramEq, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, Fin.prod_univ_two]; norm_num
  · rw [hsUnc, hsPaper, elimClsCost_def, elimClsCost_def, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [A, Q₂, b, zBar, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num

end AffineBasisAndUnconstrained

/-! ### 2. Reduced constrained least-squares problem and exact optimality recovery -/

section ReducedCLS
variable {n_c n_e n_i ℓ n m : ℕ}

/-- Affine anchor `z₀ = zBar + Q₂ *ᵥ φ₀` in the full variable space (`\eqref{eq:v-star}`, L322). -/
def basePoint (zBar : Fin ℓ → ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ) : Fin ℓ → ℝ :=
  zBar + Q₂ *ᵥ φ₀
/-- Definitional formula for `basePoint`. -/
theorem basePoint_def (zBar : Fin ℓ → ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ) :
    basePoint zBar Q₂ φ₀ = zBar + Q₂ *ᵥ φ₀ := rfl
@[simp, grind =]
theorem basePoint_apply (zBar : Fin ℓ → ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ)
    (i : Fin ℓ) : basePoint zBar Q₂ φ₀ i = zBar i + (Q₂ *ᵥ φ₀) i := rfl

/-- Reduced CLS objective `(1 / 2) * ‖(A * Q₂ * Φ) *ᵥ v - (b - A *ᵥ z₀)‖₂²`
(`\eqref{eq:pCLS-cost-r-v}`). -/
noncomputable def reducedClsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) : ℝ :=
  pclsCost (A * Q₂ * Φ) (b - A *ᵥ z₀) v
/-- Definitional formula for `reducedClsCost`. -/
theorem reducedClsCost_def (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    reducedClsCost A Q₂ Φ b z₀ v =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((A * Q₂ * Φ) *ᵥ v - (b - A *ᵥ z₀))‖ ^ 2 := by
  rw [reducedClsCost, pclsCost_def]
/-- `reducedClsCost` is everywhere nonnegative. -/
theorem reducedClsCost_nonneg (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    0 ≤ reducedClsCost A Q₂ Φ b z₀ v := pclsCost_nonneg _ _ _

/-- Reduced inequality feasibility `(G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀`
(`\eqref{eq:pCLS-ineq-r-v}`). -/
def IsReducedFeasible (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ) (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) : Prop :=
  (G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀
/-- Definitional characterization of `IsReducedFeasible`. -/
theorem isReducedFeasible_def (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ) (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    IsReducedFeasible G Q₂ Φ g z₀ v ↔ (G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀ := Iff.rfl
@[simp, grind =]
theorem isReducedFeasible_iff {G : Matrix (Fin n_i) (Fin ℓ) ℝ} {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ}
    {Φ : Matrix (Fin n) (Fin m) ℝ} {g : Fin n_i → ℝ} {z₀ : Fin ℓ → ℝ} {v : Fin m → ℝ} :
    IsReducedFeasible G Q₂ Φ g z₀ v ↔ (G * Q₂ * Φ) *ᵥ v ≤ g - G *ᵥ z₀ := Iff.rfl

/-- Full-space lift `z^* = Q₂ *ᵥ (Φ *ᵥ v) + z₀` of a reduced candidate `v`
(`\eqref{eq:zstar-r}`). -/
def liftReducedSol (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) : Fin ℓ → ℝ := Q₂ *ᵥ (Φ *ᵥ v) + z₀
/-- Definitional formula for `liftReducedSol`. -/
theorem liftReducedSol_def (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) : liftReducedSol Q₂ Φ z₀ v = Q₂ *ᵥ (Φ *ᵥ v) + z₀ := rfl
@[simp, grind =]
theorem liftReducedSol_apply (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) (i : Fin ℓ) :
    liftReducedSol Q₂ Φ z₀ v i = (Q₂ *ᵥ (Φ *ᵥ v)) i + z₀ i := rfl
@[simp, grind =]
theorem liftReducedSol_zero (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (z₀ : Fin ℓ → ℝ) : liftReducedSol Q₂ Φ z₀ 0 = z₀ := by simp [liftReducedSol_def]
/-- Substituting `z₀ = basePoint zBar Q₂ φ₀` into `liftReducedSol` yields
`zBar + Q₂ *ᵥ basisLift φ₀ Φ v`. -/
theorem liftReducedSol_basePoint (zBar : Fin ℓ → ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    liftReducedSol Q₂ Φ (basePoint zBar Q₂ φ₀) v = zBar + Q₂ *ᵥ basisLift φ₀ Φ v := by
  rw [liftReducedSol_def, basePoint_def, basisLift_def, Matrix.mulVec_add]; abel
@[simp, grind =]
theorem reducedClsCost_eq_pclsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    reducedClsCost A Q₂ Φ b z₀ v = pclsCost A b (liftReducedSol Q₂ Φ z₀ v) := by
  rw [reducedClsCost_def, pclsCost_def, liftReducedSol_def, show (A * Q₂ * Φ) *ᵥ v - (b - A *ᵥ z₀) =
    A *ᵥ (Q₂ *ᵥ (Φ *ᵥ v) + z₀) - b from by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; abel]
/-- At `z₀ = basePoint zBar Q₂ φ₀`, `reducedClsCost` equals `elimClsCost` at `basisLift φ₀ Φ v`. -/
theorem reducedClsCost_eq_elimClsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n_c → ℝ) (zBar : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ φ₀) v =
      elimClsCost A Q₂ b zBar (basisLift φ₀ Φ v) := by
  rw [reducedClsCost_eq_pclsCost, liftReducedSol_basePoint, elimClsCost_eq_pclsCost_lift]
/-- **Equality constraint preservation (`\eqref{eq:zstar-r}`).** If `C *ᵥ zBar = e` and
`C * Q₂ = 0`, then `liftReducedSol Q₂ Φ (basePoint zBar Q₂ φ₀) v` satisfies `C *ᵥ z^* = e`. -/
theorem mulVec_liftReducedSol_eq_of_ker {C : Matrix (Fin n_e) (Fin ℓ) ℝ}
    {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ} {e : Fin n_e → ℝ} {zBar : Fin ℓ → ℝ}
    (hzBar : C *ᵥ zBar = e) (hCQ : C * Q₂ = 0) (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m → ℝ) : C *ᵥ liftReducedSol Q₂ Φ (basePoint zBar Q₂ φ₀) v = e := by
  rw [liftReducedSol_basePoint, Matrix.mulVec_add, Matrix.mulVec_mulVec, hCQ, Matrix.zero_mulVec,
    add_zero, hzBar]
private lemma add_mulVec_le_iff (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (M : Matrix (Fin ℓ) (Fin n) ℝ)
    (v : Fin n → ℝ) (z₀ : Fin ℓ → ℝ) (g : Fin n_i → ℝ) :
    (G * M) *ᵥ v ≤ g - G *ᵥ z₀ ↔ G *ᵥ (M *ᵥ v + z₀) ≤ g := by
  constructor <;> intro h i <;> have hi := h i <;> simp only [Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply] at hi ⊢ <;> linarith
/-- **Inequality feasibility equivalence (`\eqref{eq:pCLS-ineq-r-v}` ↔ `\eqref{eq:pCLS-ineq}`).**
`IsReducedFeasible G Q₂ Φ g z₀ v` holds if and only if `G *ᵥ liftReducedSol Q₂ Φ z₀ v ≤ g`. -/
theorem isReducedFeasible_iff_mulVec_liftReducedSol_le (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ) (g : Fin n_i → ℝ)
    (z₀ : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    IsReducedFeasible G Q₂ Φ g z₀ v ↔ G *ᵥ liftReducedSol Q₂ Φ z₀ v ≤ g := by
  rw [isReducedFeasible_iff, liftReducedSol_def, ← Matrix.mulVec_mulVec]; exact add_mulVec_le_iff ..
/-- At `z₀ = basePoint zBar Q₂ φ₀`, `IsReducedFeasible` is equivalent to
`(G * Q₂) *ᵥ basisLift φ₀ Φ v ≤ g - G *ᵥ zBar`. -/
theorem isReducedFeasible_basePoint_iff (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (g : Fin n_i → ℝ) (zBar : Fin ℓ → ℝ) (v : Fin m → ℝ) :
    IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v ↔
      (G * Q₂) *ᵥ basisLift φ₀ Φ v ≤ g - G *ᵥ zBar := by
  rw [isReducedFeasible_iff_mulVec_liftReducedSol_le, liftReducedSol_basePoint, add_comm]
  exact (add_mulVec_le_iff G Q₂ (basisLift φ₀ Φ v) zBar g).symm

/-- **Optimal-value monotonicity (`opt_full ≤ opt_reduced`).** Whenever `\eqref{eq:v-star}` is
feasible, `sInf` of `\eqref{eq:pCLS-r}` is at most `sInf` of `\eqref{eq:v-star}`. -/
theorem sInf_elimClsCost_le_sInf_reducedClsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (g : Fin n_i → ℝ) (zBar : Fin ℓ → ℝ)
    (hFeas : {v : Fin m → ℝ | IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v}.Nonempty) :
    sInf (elimClsCost A Q₂ b zBar '' {s : Fin n → ℝ | (G * Q₂) *ᵥ s ≤ g - G *ᵥ zBar}) ≤
      sInf (reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ φ₀) ''
        {v : Fin m → ℝ | IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v}) := by
  have hBdd : BddBelow (elimClsCost A Q₂ b zBar '' {s | (G * Q₂) *ᵥ s ≤ g - G *ᵥ zBar}) :=
    ⟨0, by rintro _ ⟨s, _, rfl⟩; rw [elimClsCost_eq_pclsCost_lift]; exact pclsCost_nonneg _ _ _⟩
  refine le_csInf (hFeas.image _) ?_; rintro _ ⟨v, hv, rfl⟩; rw [reducedClsCost_eq_elimClsCost]
  exact csInf_le hBdd ⟨basisLift φ₀ Φ v, (isReducedFeasible_basePoint_iff G Q₂ φ₀ Φ g zBar v).mp hv,
    rfl⟩

/-- Full-space `z` monotonicity: when `C *ᵥ zBar = e`, `C * Q₂ = 0`, and `\eqref{eq:v-star}` is
feasible, `sInf` of `\eqref{eq:pCLS}` is at most `sInf` of `\eqref{eq:v-star}`. -/
theorem sInf_pclsCost_le_sInf_reducedClsCost (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    {C : Matrix (Fin n_e) (Fin ℓ) ℝ} (G : Matrix (Fin n_i) (Fin ℓ) ℝ)
    {Q₂ : Matrix (Fin ℓ) (Fin n) ℝ} (φ₀ : Fin n → ℝ) (Φ : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n_c → ℝ) {e : Fin n_e → ℝ} (g : Fin n_i → ℝ) {zBar : Fin ℓ → ℝ}
    (hzBar : C *ᵥ zBar = e) (hCQ : C * Q₂ = 0)
    (hFeas : {v : Fin m → ℝ | IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v}.Nonempty) :
    sInf (pclsCost A b '' {z : Fin ℓ → ℝ | C *ᵥ z = e ∧ G *ᵥ z ≤ g}) ≤
      sInf (reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ φ₀) ''
        {v : Fin m → ℝ | IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v}) := by
  have hBdd : BddBelow (pclsCost A b '' {z : Fin ℓ → ℝ | C *ᵥ z = e ∧ G *ᵥ z ≤ g}) :=
    ⟨0, by rintro _ ⟨z, _, rfl⟩; exact pclsCost_nonneg A b z⟩
  refine le_csInf (hFeas.image _) ?_; rintro _ ⟨v, hv, rfl⟩; rw [reducedClsCost_eq_pclsCost]
  exact csInf_le hBdd ⟨liftReducedSol Q₂ Φ (basePoint zBar Q₂ φ₀) v,
    ⟨mulVec_liftReducedSol_eq_of_ker hzBar hCQ φ₀ Φ v,
      (isReducedFeasible_iff_mulVec_liftReducedSol_le G Q₂ Φ g _ v).mp hv⟩, rfl⟩

/-- **Exact optimality recovery on `φ₀ + range Φ.mulVec`.** If a constrained minimizer `sStar` of
`\eqref{eq:pCLS-r}` satisfies `sStar - φ₀ ∈ Set.range Φ.mulVec`, then there exists a reduced
constrained minimizer `vStar` of `\eqref{eq:v-star}` with `basisLift φ₀ Φ vStar = sStar`,
`liftReducedSol Q₂ Φ (basePoint zBar Q₂ φ₀) vStar = zBar + Q₂ *ᵥ sStar`, and zero optimality gap. -/
theorem exists_isLeast_reducedClsCost_of_mem_affine_range (A : Matrix (Fin n_c) (Fin ℓ) ℝ)
    (G : Matrix (Fin n_i) (Fin ℓ) ℝ) (Q₂ : Matrix (Fin ℓ) (Fin n) ℝ) (φ₀ : Fin n → ℝ)
    (Φ : Matrix (Fin n) (Fin m) ℝ) (b : Fin n_c → ℝ) (g : Fin n_i → ℝ) (zBar : Fin ℓ → ℝ)
    {sStar : Fin n → ℝ} (hsFeas : (G * Q₂) *ᵥ sStar ≤ g - G *ᵥ zBar)
    (hsMin : ∀ s : Fin n → ℝ, (G * Q₂) *ᵥ s ≤ g - G *ᵥ zBar →
      elimClsCost A Q₂ b zBar sStar ≤ elimClsCost A Q₂ b zBar s)
    (hRange : sStar - φ₀ ∈ Set.range Φ.mulVec) :
    ∃ vStar : Fin m → ℝ, basisLift φ₀ Φ vStar = sStar ∧
      liftReducedSol Q₂ Φ (basePoint zBar Q₂ φ₀) vStar = zBar + Q₂ *ᵥ sStar ∧
      IsLeast (reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ φ₀) ''
        {v : Fin m → ℝ | IsReducedFeasible G Q₂ Φ g (basePoint zBar Q₂ φ₀) v})
        (elimClsCost A Q₂ b zBar sStar) ∧
      reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ φ₀) vStar = elimClsCost A Q₂ b zBar sStar := by
  obtain ⟨vStar, hvStar⟩ := hRange
  have hLift : basisLift φ₀ Φ vStar = sStar := by rw [basisLift_def, hvStar, add_sub_cancel]
  have hCost : reducedClsCost A Q₂ Φ b (basePoint zBar Q₂ φ₀) vStar =
      elimClsCost A Q₂ b zBar sStar := by rw [reducedClsCost_eq_elimClsCost, hLift]
  exact ⟨vStar, hLift, by rw [liftReducedSol_basePoint, hLift],
    ⟨⟨vStar, (isReducedFeasible_basePoint_iff G Q₂ φ₀ Φ g zBar vStar).mpr (hLift ▸ hsFeas), hCost⟩,
      fun _ ⟨v, hv, h⟩ ↦ h ▸ (reducedClsCost_eq_elimClsCost _ _ _ _ _ _ _).symm ▸
        hsMin (basisLift φ₀ Φ v) ((isReducedFeasible_basePoint_iff G Q₂ φ₀ Φ g zBar v).mp hv)⟩,
    hCost⟩

end ReducedCLS

/-! ### 3. PCA / economy-SVD choice of basis and Mirsky–Eckart–Young optimality -/

section PCAChoiceOfBasis
variable {M n m : ℕ}

/-- Empirical mean `(M : ℝ)⁻¹ • ∑ i, sStar i` of `M` sample vectors
(`\eqref{eq:PCA-basis-phi0}`, L336). -/
noncomputable def sampleMean (sStar : Fin M → Fin n → ℝ) : Fin n → ℝ :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, sStar i
/-- Definitional formula for `sampleMean`. -/
theorem sampleMean_def (sStar : Fin M → Fin n → ℝ) :
    sampleMean sStar = (M : ℝ)⁻¹ • ∑ i : Fin M, sStar i := rfl
@[simp, grind =]
theorem sampleMean_apply (sStar : Fin M → Fin n → ℝ) (j : Fin n) :
    sampleMean sStar j = (M : ℝ)⁻¹ * ∑ i : Fin M, sStar i j := by
  simp [sampleMean_def, Finset.sum_apply]
/-- Centered sample matrix `S ∈ ℝ^{M × n}` with `i`-th row `sStar i - sampleMean sStar` (L337). -/
noncomputable def centeredSampleMatrix (sStar : Fin M → Fin n → ℝ) : Matrix (Fin M) (Fin n) ℝ :=
  Matrix.of fun i j ↦ sStar i j - sampleMean sStar j
/-- Definitional formula for `centeredSampleMatrix`. -/
theorem centeredSampleMatrix_def (sStar : Fin M → Fin n → ℝ) :
    centeredSampleMatrix sStar = Matrix.of fun i j ↦ sStar i j - sampleMean sStar j := rfl
@[simp, grind =]
theorem centeredSampleMatrix_apply (sStar : Fin M → Fin n → ℝ) (i : Fin M) (j : Fin n) :
    centeredSampleMatrix sStar i j = sStar i j - sampleMean sStar j := rfl
/-- For `0 < M`, the centered samples sum to zero. -/
theorem sum_sub_sampleMean_eq_zero (hM : 0 < M) (sStar : Fin M → Fin n → ℝ) :
    ∑ i : Fin M, (sStar i - sampleMean sStar) = 0 := by
  ext j; simp only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sampleMean_apply]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul, sub_self]
/-- **Exact Steiner centering decomposition.** For `0 < M` and every `c : Fin n → ℝ`,
`∑ i, ‖sStar i - c‖₂² = ∑ i, ‖sStar i - sampleMean sStar‖₂² + M * ‖sampleMean sStar - c‖₂²`. -/
theorem sum_norm_sub_sq_eq_add_mul_norm_sampleMean_sub_sq (hM : 0 < M)
    (sStar : Fin M → Fin n → ℝ) (c : Fin n → ℝ) :
    ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - c)‖ ^ 2 =
      ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar)‖ ^ 2 +
        (M : ℝ) * ‖WithLp.toLp 2 (sampleMean sStar - c)‖ ^ 2 := by
  let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (sampleMean sStar - c)
  have hexp (i : Fin M) : ‖WithLp.toLp 2 (sStar i - c)‖ ^ 2 =
      ‖WithLp.toLp 2 (sStar i - sampleMean sStar)‖ ^ 2 +
        2 * ⟪WithLp.toLp 2 (sStar i - sampleMean sStar), d⟫_ℝ + ‖d‖ ^ 2 := by
    rw [show WithLp.toLp 2 (sStar i - c) = WithLp.toLp 2 (sStar i - sampleMean sStar) + d from
      by ext j; simp [d], norm_add_sq_real]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner]
  rw [show ∑ i : Fin M, WithLp.toLp 2 (sStar i - sampleMean sStar) = 0 from by
      ext j; simpa [Finset.sum_apply] using congrFun (sum_sub_sampleMean_eq_zero hM sStar) j,
    inner_zero_left, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
/-- **Sample mean centering optimality.** For `0 < M`, `φ₀ = sampleMean sStar` minimizes
`∑ i, ‖sStar i - c‖₂²` over all constant vectors `c : Fin n → ℝ`. -/
theorem sum_norm_sub_sampleMean_sq_le (hM : 0 < M) (sStar : Fin M → Fin n → ℝ) (c : Fin n → ℝ) :
    ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar)‖ ^ 2 ≤
      ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - c)‖ ^ 2 := by
  rw [sum_norm_sub_sq_eq_add_mul_norm_sampleMean_sub_sq hM sStar c]
  exact le_add_of_nonneg_right (by positivity)
/-- **Strict uniqueness of the sample mean.** For `0 < M` and `c ≠ sampleMean sStar`,
`∑ i, ‖sStar i - sampleMean sStar‖₂² < ∑ i, ‖sStar i - c‖₂²`. -/
theorem sum_norm_sub_sampleMean_sq_lt (hM : 0 < M) (sStar : Fin M → Fin n → ℝ) {c : Fin n → ℝ}
    (hc : c ≠ sampleMean sStar) :
    ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar)‖ ^ 2 <
      ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - c)‖ ^ 2 := by
  rw [sum_norm_sub_sq_eq_add_mul_norm_sampleMean_sub_sq hM sStar c]
  have hne : WithLp.toLp 2 (sampleMean sStar - c) ≠ 0 :=
    fun h0 ↦ hc (sub_eq_zero.mp (by simpa using congrArg WithLp.ofLp h0)).symm
  linarith [mul_pos (Nat.cast_pos.mpr hM) (sq_pos_of_pos (norm_pos_iff.mpr hne))]

/-- Leading `m`-column orthonormal slice `V₁ = V.submatrix id (Fin.castLE hm)` of an orthogonal
right singular matrix `V : Matrix.unitaryGroup (Fin n) ℝ` (`\eqref{eq:PCA-basis}`). -/
def svdLeadingBasis (V : Matrix.unitaryGroup (Fin n) ℝ) (hm : m ≤ n) : Matrix (Fin n) (Fin m) ℝ :=
  (V : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hm)
/-- Definitional formula for `svdLeadingBasis`. -/
theorem svdLeadingBasis_def (V : Matrix.unitaryGroup (Fin n) ℝ) (hm : m ≤ n) :
    svdLeadingBasis V hm = (V : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE hm) := rfl
@[simp, grind =]
theorem svdLeadingBasis_apply (V : Matrix.unitaryGroup (Fin n) ℝ) (hm : m ≤ n) (j : Fin n)
    (k : Fin m) : svdLeadingBasis V hm j k = (V : Matrix (Fin n) (Fin n) ℝ) j (Fin.castLE hm k) :=
  rfl
/-- `svdLeadingBasis V hm` has orthonormal columns (`IsUnitaryCols`). -/
theorem isUnitaryCols_svdLeadingBasis (V : Matrix.unitaryGroup (Fin n) ℝ) (hm : m ≤ n) :
    (svdLeadingBasis V hm).IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]; ext a b
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, svdLeadingBasis_def, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.castLE_inj] using
    congrFun (congrFun (by simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp V.2 : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * V = 1)
      (Fin.castLE hm a)) (Fin.castLE hm b)
@[simp, grind =]
theorem transpose_svdLeadingBasis_mul_self (V : Matrix.unitaryGroup (Fin n) ℝ) (hm : m ≤ n) :
    (svdLeadingBasis V hm)ᵀ * svdLeadingBasis V hm = 1 := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isUnitaryCols_iff.mp (isUnitaryCols_svdLeadingBasis V hm)
/-- `svdLeadingBasis V hm` has full column rank `m`. -/
theorem rank_svdLeadingBasis (V : Matrix.unitaryGroup (Fin n) ℝ) (hm : m ≤ n) :
    (svdLeadingBasis V hm).rank = m := by
  simpa using (isUnitaryCols_svdLeadingBasis V hm).rank_eq_card
/-- Canonical `m`-column PCA basis extracted from `centeredSampleMatrix sStar` via
`Matrix.exists_unitary_full_svd` (`\eqref{eq:PCA-basis}`). -/
noncomputable def pcaBasis (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) : Matrix (Fin n) (Fin m) ℝ :=
  svdLeadingBasis (centeredSampleMatrix sStar).exists_unitary_full_svd.choose_spec.choose hm
/-- Definitional formula for `pcaBasis`. -/
theorem pcaBasis_def (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) :
    pcaBasis sStar hm =
      svdLeadingBasis (centeredSampleMatrix sStar).exists_unitary_full_svd.choose_spec.choose hm :=
  rfl
/-- `pcaBasis sStar hm` arises as `svdLeadingBasis V hm` for a full unitary SVD `(U, σ, V)` of
`centeredSampleMatrix sStar`. -/
theorem exists_isUnitaryFullSVD_pcaBasis (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) :
    ∃ (U : Matrix.unitaryGroup (Fin M) ℝ) (V : Matrix.unitaryGroup (Fin n) ℝ)
      (σ : Fin (min M n) → ℝ),
      (centeredSampleMatrix sStar).IsUnitaryFullSVD U σ V ∧
        pcaBasis sStar hm = svdLeadingBasis V hm :=
  let h := (centeredSampleMatrix sStar).exists_unitary_full_svd
  ⟨_, _, _, h.choose_spec.choose_spec.choose_spec.1, rfl⟩
/-- `pcaBasis sStar hm` has orthonormal columns (`Φᵀ * Φ = 1`). -/
theorem isUnitaryCols_pcaBasis (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) :
    (pcaBasis sStar hm).IsUnitaryCols := isUnitaryCols_svdLeadingBasis _ hm
@[simp, grind =]
theorem transpose_pcaBasis_mul_self (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) :
    (pcaBasis sStar hm)ᵀ * pcaBasis sStar hm = 1 := transpose_svdLeadingBasis_mul_self _ hm
/-- `pcaBasis sStar hm` has full column rank `m`. -/
theorem rank_pcaBasis (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) : (pcaBasis sStar hm).rank = m :=
  rank_svdLeadingBasis _ hm

/-- **Economy-size SVD and principal-component coordinates (`\eqref{eq:svd-W}`, L338–345).**
When `n ≤ M`, any full unitary SVD `(U, σ, V)` of `S : Matrix (Fin M) (Fin n) ℝ` restricts to an
orthonormal-column `U_econ : Matrix (Fin M) (Fin n) ℝ` and ordered nonnegative diagonal `σ_econ`
satisfying `S = U_econ * diagonal σ_econ * Vᵀ`, with projections onto `svdLeadingBasis V hm` given
by `U_econ i (Fin.castLE hm k) * σ_econ (Fin.castLE hm k)`. -/
theorem exists_economy_svd_of_le {S : Matrix (Fin M) (Fin n) ℝ}
    {U : Matrix.unitaryGroup (Fin M) ℝ} {σ : Fin (min M n) → ℝ}
    {V : Matrix.unitaryGroup (Fin n) ℝ}
    (hSVD : S.IsUnitaryFullSVD U σ V) (hnM : n ≤ M) (hm : m ≤ n) :
    let U_econ := (U : Matrix (Fin M) (Fin M) ℝ).submatrix id (Fin.castLE hnM)
    let σ_econ : Fin n → ℝ := fun j ↦ σ (Fin.cast (min_eq_right hnM).symm j)
    U_econ.IsUnitaryCols ∧ (∀ j, 0 ≤ σ_econ j) ∧ Antitone σ_econ ∧
      S = U_econ * Matrix.diagonal σ_econ * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
      ∀ (i : Fin M) (k : Fin m),
        (S * svdLeadingBasis V hm) i k =
          U_econ i (Fin.castLE hm k) * σ_econ (Fin.castLE hm k) := by
  intro U_econ σ_econ; obtain ⟨hσ, hanti, hS⟩ := (Matrix.isUnitaryFullSVD_def S U σ V).mp hSVD
  have hFactor : (U : Matrix (Fin M) (Fin M) ℝ) * Matrix.rectDiagMatrix σ =
      U_econ * Matrix.diagonal σ_econ := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal,
      Finset.sum_eq_single_of_mem (Fin.castLE hnM j) (Finset.mem_univ _)]
    · simp only [Matrix.rectDiagMatrix_apply, Fin.val_castLE, dite_true, U_econ, σ_econ]; rfl
    · intro r _ hr; simp [Matrix.rectDiagMatrix_apply,
        show (r : ℕ) ≠ (j : ℕ) from fun h ↦ hr (Fin.ext h)]
  have hS_econ : S = U_econ * Matrix.diagonal σ_econ * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    change S = ((U : Matrix (Fin M) (Fin M) ℝ) * Matrix.rectDiagMatrix σ) * _ at hS
    rw [hS, hFactor, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨isUnitaryCols_svdLeadingBasis U hnM, fun _ ↦ hσ _, fun _ _ h ↦ hanti h, hS_econ,
    fun i k ↦ ?_⟩
  have hVV : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * svdLeadingBasis V hm =
      Matrix.of fun (j : Fin n) (c : Fin m) ↦ if j = Fin.castLE hm c then (1 : ℝ) else 0 := by
    ext j c; simpa only [svdLeadingBasis_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.of_apply] using
      congrFun (congrFun (by simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp V.2 : (V : Matrix (Fin n) (Fin n) ℝ)ᵀ * V = 1) j)
        (Fin.castLE hm c)
  rw [hS_econ, Matrix.mul_assoc, hVV, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (Fin.castLE hm k) (Finset.mem_univ _)]
  · simp [Matrix.mul_diagonal]
  · intro j _ hj; simp [hj]

/-- Matrix packaging `M` sample coordinate vectors `c : Fin M → Fin m → ℝ` as rows. -/
def coordMatrix (c : Fin M → Fin m → ℝ) : Matrix (Fin M) (Fin m) ℝ := Matrix.of fun i k ↦ c i k
/-- Definitional formula for `coordMatrix`. -/
theorem coordMatrix_def (c : Fin M → Fin m → ℝ) : coordMatrix c = Matrix.of fun i k ↦ c i k := rfl
@[simp, grind =]
theorem coordMatrix_apply (c : Fin M → Fin m → ℝ) (i : Fin M) (k : Fin m) :
    coordMatrix c i k = c i k := rfl
/-- Any outer product `D * Φ'ᵀ` with `m` inner columns has matrix rank at most `m`. -/
theorem rank_mul_transpose_le (D : Matrix (Fin M) (Fin m) ℝ) (Φ' : Matrix (Fin n) (Fin m) ℝ) :
    (D * Φ'ᵀ).rank ≤ m :=
  (Matrix.rank_mul_le_left D Φ'ᵀ).trans (by simpa using D.rank_le_card_width)
private lemma sum_filter_card_fin_eq (f : ℕ → ℝ) :
    (∑ j ∈ Finset.univ.filter
        (fun j : Fin (min (Fintype.card (Fin n)) (Fintype.card (Fin M))) ↦ m ≤ (j : ℕ)), f j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n M) ↦ m ≤ (j : ℕ)), f j := by
  have hcard : min (Fintype.card (Fin n)) (Fintype.card (Fin M)) = min n M := by simp
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hcard j) (fun _ hj ↦ by simpa using hj)
    (fun _ _ _ _ hab ↦ Fin.cast_injective hcard hab)
    (fun b hb ↦ ⟨Fin.cast hcard.symm b, by simpa using hb, by ext; rfl⟩) fun _ _ ↦ rfl
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_sum_sq (X : Matrix (Fin M) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin M, ∑ j : Fin n, (X i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]; norm_num

open scoped Matrix.Norms.Frobenius in
/-- **Sample reconstruction error as squared Frobenius norm.** For any `m`-column basis `Φ'` and
sample coordinates `c : Fin M → Fin m → ℝ`, the sum of squared Euclidean reconstruction residuals
equals `‖centeredSampleMatrix sStar - coordMatrix c * Φ'ᵀ‖_F ^ 2`. -/
theorem sum_norm_sample_recon_sq_eq_frobenius_sq (sStar : Fin M → Fin n → ℝ)
    (Φ' : Matrix (Fin n) (Fin m) ℝ) (c : Fin M → Fin m → ℝ) :
    ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar - Φ' *ᵥ c i)‖ ^ 2 =
      ‖centeredSampleMatrix sStar - coordMatrix c * Φ'ᵀ‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, show (sStar i - sampleMean sStar - Φ' *ᵥ c i) j =
      (centeredSampleMatrix sStar - coordMatrix c * Φ'ᵀ) i j from by
    simp only [Pi.sub_apply, centeredSampleMatrix_apply, Matrix.sub_apply, Matrix.mul_apply,
      coordMatrix_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]

/-- **Universal Eckart–Young PCA lower bound.** For every `m`-column matrix `Φ'` and coordinate
family `c : Fin M → Fin m → ℝ`, the centered sample reconstruction error is at least
`∑_{j ≥ m} σ_j(centeredSampleMatrix sStar) ^ 2`. -/
theorem sum_sq_singularValues_le_sample_recon_sq (sStar : Fin M → Fin n → ℝ)
    (Φ' : Matrix (Fin n) (Fin m) ℝ) (c : Fin M → Fin m → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (min n M) ↦ m ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (centeredSampleMatrix sStar)).singularValues j) ^ 2 ≤
      ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar - Φ' *ᵥ c i)‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  rw [sum_norm_sample_recon_sq_eq_frobenius_sq]
  have h := Matrix.sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le
    (centeredSampleMatrix sStar) (rank_mul_transpose_le (coordMatrix c) Φ')
  rwa [sum_filter_card_fin_eq
    (fun k ↦ ((Matrix.toEuclideanLin (centeredSampleMatrix sStar)).singularValues k) ^ 2)] at h

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace_transpose_mul (X : Matrix (Fin M) (Fin n) ℝ) :
    ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [frobenius_norm_sq_eq_sum_sq, Matrix.trace, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.diag_apply, Matrix.mul_apply, sq]

open scoped Matrix.Norms.Frobenius in
/-- **Exact Frobenius attainment for any full unitary SVD leading slice.** For any matrix
`S : Matrix (Fin M) (Fin n) ℝ`, any full unitary SVD `(U, σ, V)` of `S`, and `hm : m ≤ n`, setting
`V₁ := svdLeadingBasis V hm` yields
`‖S - (S * V₁) * V₁ᵀ‖_F ^ 2 = ∑_{j ≥ m} σ_j(S) ^ 2 = ‖S - S.truncatedSVD m‖_F ^ 2`. -/
theorem frobenius_norm_sub_mul_svdLeadingBasis_sq {S : Matrix (Fin M) (Fin n) ℝ}
    {U : Matrix.unitaryGroup (Fin M) ℝ} {σ : Fin (min M n) → ℝ}
    {V : Matrix.unitaryGroup (Fin n) ℝ}
    (hSVD : S.IsUnitaryFullSVD U σ V) (hm : m ≤ n) :
    ‖S - (S * svdLeadingBasis V hm) * (svdLeadingBasis V hm)ᵀ‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n M) ↦ m ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin S).singularValues j) ^ 2 ∧
      ‖S - (S * svdLeadingBasis V hm) * (svdLeadingBasis V hm)ᵀ‖ ^ 2 =
        ‖S - S.truncatedSVD m‖ ^ 2 := by
  have htrunc := S.frobenius_norm_sub_truncatedSVD_sq m
  rw [sum_filter_card_fin_eq (fun k ↦ ((Matrix.toEuclideanLin S).singularValues k) ^ 2)] at htrunc
  suffices hmain : ‖S - (S * svdLeadingBasis V hm) * (svdLeadingBasis V hm)ᵀ‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n M) ↦ m ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin S).singularValues j) ^ 2 from ⟨hmain, hmain.trans htrunc.symm⟩
  have hσ_eq := Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD
  obtain ⟨_, _, hS⟩ := (Matrix.isUnitaryFullSVD_def S U σ V).mp hSVD
  let Umat : Matrix (Fin M) (Fin M) ℝ := U; let Vmat : Matrix (Fin n) (Fin n) ℝ := V
  let V₁ := svdLeadingBasis V hm; let Sdiag := Matrix.rectDiagMatrix σ
  let Q : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal fun j : Fin n ↦ if m ≤ (j : ℕ) then (1 : ℝ) else 0
  have hVV : Vmatᵀ * Vmat = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have hS' : S = Umat * Sdiag * Vmatᵀ := by
    change S = (Umat * Sdiag) * Vmatᴴ at hS; simpa using hS
  have hVTV₁ : Vmatᵀ * V₁ =
      Matrix.of fun (j : Fin n) (k : Fin m) ↦ if j = Fin.castLE hm k then (1 : ℝ) else 0 := by
    ext j k; simpa only [V₁, svdLeadingBasis_def, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply, Matrix.of_apply] using
      congrFun (congrFun hVV j) (Fin.castLE hm k)
  have hProj : 1 - (Vmatᵀ * V₁) * (Vmatᵀ * V₁)ᵀ = Q := by
    ext j j'; rw [hVTV₁]; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Q, Matrix.diagonal_apply]
    rcases eq_or_ne j j' with rfl | hne
    · simp only [↓reduceIte]; by_cases hlt : (j : ℕ) < m
      · rw [Finset.sum_eq_single_of_mem ⟨j, hlt⟩ (Finset.mem_univ _) fun k _ hk ↦ by
          simp [show j ≠ Fin.castLE hm k from fun h ↦ hk (Fin.ext (congrArg Fin.val h).symm)]]
        simp [not_le_of_gt hlt]
      · rw [Finset.sum_eq_zero fun k _ ↦ by
            simp [show j ≠ Fin.castLE hm k from fun h ↦ hlt (h ▸ k.2)],
          sub_zero, ite_eq_left (not_lt.mp hlt)]
    · simp only [hne, ↓reduceIte, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hjk : j = Fin.castLE hm k
        · simp [show j' ≠ Fin.castLE hm k from fun h ↦ hne (hjk.trans h.symm)]
        · simp [hjk]
  have hDiff : S - (S * V₁) * V₁ᵀ = Umat * (Sdiag * Q) * Vmatᵀ := by
    rw [show (S * V₁) * V₁ᵀ = Umat * Sdiag * ((Vmatᵀ * V₁) * (Vmatᵀ * V₁)ᵀ) * Vmatᵀ from by
        rw [hS']; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          show Vmat * Vmatᵀ = 1 from by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.2,
          Matrix.mul_one],
      show S = (Umat * Sdiag) * (1 : Matrix (Fin n) (Fin n) ℝ) * Vmatᵀ from by
        rw [hS', Matrix.mul_one], ← Matrix.sub_mul, ← Matrix.mul_sub, hProj,
      Matrix.mul_assoc Umat Sdiag Q]
  have hGram : (Umat * (Sdiag * Q) * Vmatᵀ)ᵀ * (Umat * (Sdiag * Q) * Vmatᵀ) =
      Vmat * ((Sdiag * Q)ᵀ * (Sdiag * Q)) * Vmatᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Umatᵀ Umat, show Umatᵀ * Umat = 1 from by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2,
      Matrix.one_mul]
  rw [hDiff, frobenius_norm_sq_eq_trace_transpose_mul, hGram, Matrix.trace_mul_cycle, hVV,
    Matrix.one_mul, ← frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_sum_sq]
  have hRowSum (i : Fin M) : ∑ j : Fin n, ((Sdiag * Q) i j) ^ 2 =
      if (i : ℕ) < min n M ∧ m ≤ (i : ℕ) then
        ((Matrix.toEuclideanLin S).singularValues i) ^ 2 else 0 := by
    by_cases hin : (i : ℕ) < n
    · rw [Finset.sum_eq_single_of_mem ⟨i, hin⟩ (Finset.mem_univ _) fun j _ hj ↦ by
          simp [Sdiag, Q, Matrix.mul_diagonal, Matrix.rectDiagMatrix_apply,
            show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]]
      simp only [Sdiag, Q, Matrix.mul_diagonal, Matrix.rectDiagMatrix_apply, dite_true]
      by_cases hmle : m ≤ (i : ℕ)
      · rw [ite_eq_left hmle, mul_one, ite_eq_left ⟨Nat.lt_min.mpr ⟨hin, i.2⟩, hmle⟩,
          hσ_eq ⟨i, Nat.lt_min.mpr ⟨i.2, hin⟩⟩]
      · rw [ite_eq_right hmle, mul_zero, zero_pow two_ne_zero, ite_eq_right fun h ↦ hmle h.2]
    · rw [ite_eq_right fun h : (i : ℕ) < min n M ∧ m ≤ (i : ℕ) ↦ hin (Nat.lt_min.mp h.1).1]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Sdiag, Q, Matrix.mul_diagonal,
        Matrix.rectDiagMatrix_apply, show (i : ℕ) ≠ (j : ℕ) from fun h ↦ hin (h ▸ j.2)]
  simp_rw [hRowSum, ← Finset.sum_filter]
  exact Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_filter.mp hi).2.1⟩)
    (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (congrArg (Fin.val : Fin (min n M) → ℕ) hab))
    (fun j hj ↦ ⟨⟨j, (Nat.lt_min.mp j.2).2⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, j.2, (Finset.mem_filter.mp hj).2⟩, by ext; rfl⟩) fun _ _ ↦ rfl

/-- Optimal PCA sample coordinates `c_i = Φᵀ *ᵥ (sStar i - sampleMean sStar)` along `pcaBasis`. -/
noncomputable def pcaCoords (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) (i : Fin M) : Fin m → ℝ :=
  (pcaBasis sStar hm)ᵀ *ᵥ (sStar i - sampleMean sStar)
/-- Definitional formula for `pcaCoords`. -/
theorem pcaCoords_def (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) (i : Fin M) :
    pcaCoords sStar hm i = (pcaBasis sStar hm)ᵀ *ᵥ (sStar i - sampleMean sStar) := rfl
/-- Packaging `pcaCoords` into `coordMatrix` gives
`centeredSampleMatrix sStar * pcaBasis sStar hm`. -/
theorem coordMatrix_pcaCoords_eq (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) :
    coordMatrix (pcaCoords sStar hm) = centeredSampleMatrix sStar * pcaBasis sStar hm := by
  ext i k; simp only [coordMatrix_apply, pcaCoords_def, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.sub_apply, Matrix.mul_apply, centeredSampleMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Exact PCA variance attainment.** With `φ₀ = sampleMean sStar`, `Φ = pcaBasis sStar hm`, and
`c = pcaCoords sStar hm`, the sample reconstruction error equals the tail singular-value energy
`∑_{j ≥ m} σ_j(centeredSampleMatrix sStar) ^ 2`. -/
theorem sum_norm_pca_recon_sq_eq_sum_sq_singularValues (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n) :
    ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar -
        pcaBasis sStar hm *ᵥ pcaCoords sStar hm i)‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n M) ↦ m ≤ (j : ℕ)),
        ((Matrix.toEuclideanLin (centeredSampleMatrix sStar)).singularValues j) ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨U, V, σ, hSVD, hBasis⟩ := exists_isUnitaryFullSVD_pcaBasis sStar hm
  rw [sum_norm_sample_recon_sq_eq_frobenius_sq, coordMatrix_pcaCoords_eq, hBasis]
  exact (frobenius_norm_sub_mul_svdLeadingBasis_sq hSVD hm).1

/-- **Joint global PCA optimality over all centers, `m`-bases, and coordinates.** For `0 < M` and
`hm : m ≤ n`, `(sampleMean sStar, pcaBasis sStar hm, pcaCoords sStar hm)` minimizes
`∑ i, ‖sStar i - φ₀' - Φ' *ᵥ c i‖₂²` over every center `φ₀' : Fin n → ℝ`, every `m`-column matrix
`Φ' : Matrix (Fin n) (Fin m) ℝ`, and every coordinate assignment `c : Fin M → Fin m → ℝ`. -/
theorem pca_recon_le_of_any_basis_and_center (hM : 0 < M) (sStar : Fin M → Fin n → ℝ) (hm : m ≤ n)
    (φ₀' : Fin n → ℝ) (Φ' : Matrix (Fin n) (Fin m) ℝ) (c : Fin M → Fin m → ℝ) :
    ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar -
        pcaBasis sStar hm *ᵥ pcaCoords sStar hm i)‖ ^ 2 ≤
      ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ c i)‖ ^ 2 := by
  let cMean := sampleMean c; let cC := fun i ↦ c i - cMean; let y := fun i ↦ sStar i - Φ' *ᵥ cC i
  have hyMean : sampleMean y = sampleMean sStar := by
    have hsumPhi : ∑ i : Fin M, Φ' *ᵥ cC i = 0 := by
      rw [show ∑ i : Fin M, Φ' *ᵥ cC i = Φ' *ᵥ ∑ i : Fin M, cC i from
        (map_sum Φ'.mulVecLin cC Finset.univ).symm, sum_sub_sampleMean_eq_zero hM c,
        Matrix.mulVec_zero]
    ext j; simp only [y, sampleMean_apply, Pi.sub_apply, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin M, (Φ' *ᵥ cC i) j) = 0 from by
      simpa [Finset.sum_apply] using congrFun hsumPhi j, sub_zero]
  calc ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar -
          pcaBasis sStar hm *ᵥ pcaCoords sStar hm i)‖ ^ 2
      = ∑ j ∈ Finset.univ.filter (fun j : Fin (min n M) ↦ m ≤ (j : ℕ)),
          ((Matrix.toEuclideanLin (centeredSampleMatrix sStar)).singularValues j) ^ 2 :=
        sum_norm_pca_recon_sq_eq_sum_sq_singularValues sStar hm
    _ ≤ ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - sampleMean sStar - Φ' *ᵥ cC i)‖ ^ 2 :=
        sum_sq_singularValues_le_sample_recon_sq sStar Φ' cC
    _ = ∑ i : Fin M, ‖WithLp.toLp 2 (y i - sampleMean y)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
        rw [hyMean, show sStar i - sampleMean sStar - Φ' *ᵥ cC i = y i - sampleMean sStar from
          by dsimp [y]; abel]
    _ ≤ ∑ i : Fin M, ‖WithLp.toLp 2 (y i - (φ₀' + Φ' *ᵥ cMean))‖ ^ 2 :=
        sum_norm_sub_sampleMean_sq_le hM y (φ₀' + Φ' *ᵥ cMean)
    _ = ∑ i : Fin M, ‖WithLp.toLp 2 (sStar i - φ₀' - Φ' *ᵥ c i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show y i - (φ₀' + Φ' *ᵥ cMean) =
          sStar i - φ₀' - Φ' *ᵥ c i from by dsimp [y, cC]; rw [Matrix.mulVec_sub]; abel]

end PCAChoiceOfBasis

end Papers.arxiv_2012_10423
