module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.GreedySketching
public import Papers.arxiv_2012_13087.SpecialCasesMethods
public import Papers.arxiv_2012_13087.SpectralBounds

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Papers.arxiv_2012_13087.ObjectiveDecay
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Section 6 Spectral Bounds and Remaining Errata Counterexamples

Completes Section 6 of `arXiv:2012.13087v1` (`sample.tex` L651–654, L807, L819–828) with:

1. Explicit `GCS` spectral bounds for `spectralProblem` (`spectralProblem_gcs_spectral_bounds`)
   and a `2 × 2` counterexample refuting the L807 `GCS` claim `λ_2 = τ / m` when `τ < m`
   (`spectralProblem_gcs_lambda2_counterexample`).
2. Explicit `GS` and `GCS` spectral bounds for `cdPdProblem` (`CD-PD`,
   `cdPdProblem_gs_gcs_spectral_bounds_of_diag_one`) and `cdLsProblem` (`CD-LS`,
   `cdLsProblem_gs_gcs_spectral_bounds`, using the true column count `q = n`), together with
   a `3 × 2` counterexample refuting the L813 / L825 `q = m` (`(τ / m) λ_max`) upper bound
   (`cdLsProblem_m_gt_n_gs_counterexample`).
3. Explicit `k = 2` counterexample refuting the unnormalized sum `\tilde{x}_k = ∑_{l=0}^{k-1} x_l`
   in Theorem 13 (`th:ssd3`, `th_ssd3_unnormalized_sum_counterexample`).
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder

section Section6BoundsAndErrata

private lemma eigenbasis_orthonormal_dots {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i j : Fin n) :
    ((hM.eigenvectorBasis i).ofLp ⬝ᵥ (hM.eigenvectorBasis j).ofLp) = if i = j then 1 else 0 := by
  have hinner := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
  exact hinner

private lemma maxEigenvalueReal_le_of_dot_le {n : ℕ} [Nonempty (Fin n)]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hquad : ∀ v : Fin n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    maxEigenvalueReal M ≤ c := by
  classical
  rw [maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty (Fin n)›]
  rcases hM.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨k, hk⟩
  have hvv := eigenbasis_orthonormal_dots hM k k
  simp only [↓reduceIte] at hvv
  have hq : (hM.eigenvectorBasis k).ofLp ⬝ᵥ (M *ᵥ (hM.eigenvectorBasis k).ofLp) =
      hM.eigenvalues k := by
    rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  have hle : hM.eigenvalues k ≤ c := by
    simpa only [hq, hvv, mul_one] using hquad (hM.eigenvectorBasis k).ofLp
  exact le_trans (by convert hk.symm.le) hle

/-- Explicit `GCS` spectral bounds for `spectralProblem`: `λ_1^+ = 1 / qBar` (uniform `1 / n`)
and `λ_2 = μ_2 = 1` (repaired L807 for `GCS`). -/
theorem spectralProblem_gcs_spectral_bounds {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b t : Fin n → ℝ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (τ₁ τ₂ : ℕ) (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ n)
    (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ n) (x : Fin n → ℝ)
    {μ : PMF (Fin n)} (hsupp : ∀ i : Fin n, i ∉ (spectralProblem hA b t).gcsSet θ τ₁ τ₂
      hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    let P := spectralProblem hA b t
    let xStar := A⁻¹ *ᵥ b
    let r := P.errTransform x xStar
    (θ * (1 / (P.qBar τ₁ x : ℝ)) + (1 - θ) * (1 / (P.qBar τ₂ x : ℝ))) * (r ⬝ᵥ r) ≤
        2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
      (1 / (n : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
      2 * P.expectedObj (fun i ↦ (μ i).toReal) x ≤ r ⬝ᵥ r := by
  intro P xStar r
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hxStar : P.A *ᵥ xStar = P.b := by
    rw [(spectralProblem_def hA b t).1, (spectralProblem_def hA b t).2.1]
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, one_mulVec]
  have htop : ∀ v : Fin n → ℝ, v ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := fun v ↦
    ⟨v, by
      rw [mulVecLin_apply, (spectralProblem_def hA b t).2.2.2.1, (spectralProblem_def hA b t).1,
        hA.isHermitian.isSymm.eq, Matrix.nonsing_inv_mul A hAdet, one_mulVec]⟩
  have hgcs := P.gcs_spectral_bounds (spectralProblem_exactness hA b t) hθ₀ hθ₁ τ₁ τ₂
    hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le hxStar (htop _) (htop _) hsupp
  have heig := spectralProblem_totalT_eigs hA b t
  have hμ := spectralProblem_globalMu hA b t
  rw [heig.1, hμ.2] at hgcs
  have hr_nn : 0 ≤ r ⬝ᵥ r := by simpa only [star_trivial] using dotProduct_self_star_nonneg r
  exact ⟨hgcs.1, (mul_le_mul_of_nonneg_right hgcs.2.2 hr_nn).trans hgcs.1,
    by simpa only [one_mul] using hgcs.2.1⟩

/-- **Counterexample to the L807 `GCS` upper bound `λ_2 = τ / m` for `spectralProblem`**:
On `n = 2`, `A = I_2`, `b = t = 0`, `τ = 1` (`τ₁ = 1, τ₂ = 2, θ = 1/2`), and `x = u_1`,
`gcsUniformRule` selects index `1` deterministically, giving
`2 E[f_i(x)] = 1 > 1/2 = (τ/n) ‖r‖^2`. -/
theorem spectralProblem_gcs_lambda2_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) (b t x : Fin 2 → ℝ),
      let P := spectralProblem hA b t
      let rule := P.gcsUniformRule (1 / 2) (by norm_num) (by norm_num)
        1 2 le_rfl (by decide) (by decide) le_rfl
      let r := P.errTransform x P.optSol
      ((1 : ℝ) / 2) * (r ⬝ᵥ r) < 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA : A.PosDef := Matrix.PosDef.one
  let x : Fin 2 → ℝ := (hA.isHermitian.eigenvectorBasis 1).ofLp
  refine ⟨A, hA, 0, 0, x, ?_⟩
  dsimp only
  set P := spectralProblem hA 0 0
  set rule := P.gcsUniformRule (1 / 2) (by norm_num) (by norm_num)
    1 2 le_rfl (by decide) (by decide) le_rfl
  have hev : ∀ i : Fin 2, hA.isHermitian.eigenvalues i = 1 := fun i ↦ by
    have h1 := hA.isHermitian.mulVec_eigenvectorBasis i
    simp only [A, one_mulVec] at h1
    have hdot := congrArg (· ⬝ᵥ (hA.isHermitian.eigenvectorBasis i).ofLp) h1
    have hnorm := eigenbasis_orthonormal_dots hA.isHermitian i i
    simp only [↓reduceIte] at hnorm
    rw [smul_dotProduct, smul_eq_mul, hnorm, mul_one] at hdot
    exact hdot.symm
  have hobj : ∀ i : Fin 2, P.sketchObj i x = if i = 0 then 0 else 1 / 2 := fun i ↦ by
    rw [spectralProblem_sketchObj]
    dsimp only [x]
    have hd := eigenbasis_orthonormal_dots hA.isHermitian i 1
    rw [hev i, dotProduct_zero, sub_zero, div_one, one_mul, hd]
    fin_cases i <;> norm_num
  have hgs1 : P.gsObj 1 le_rfl (by decide) x = 1 / 4 := by
    rw [P.gsObj_one (by decide) x, Fin.sum_univ_two, hobj 0, hobj 1]; norm_num
  have hgs2 : P.gsObj 2 (by decide) le_rfl x = 1 / 2 := by
    rw [P.gsObj_self (by decide) x]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [hobj i]; split_ifs <;> norm_num) ?_
    have hle := Finset.le_sup' (f := fun i ↦ P.sketchObj i x) (Finset.mem_univ (1 : Fin 2))
    rw [hobj 1] at hle
    exact le_trans (by norm_num) hle
  have hset : P.gcsSet (1 / 2) 1 2 le_rfl (by decide) (by decide) le_rfl x = {1} := by
    ext i
    rw [P.mem_gcsSet_iff, P.gcsThreshold_apply, hgs1, hgs2, hobj i]
    fin_cases i <;> norm_num
  have hexp : 2 * P.expectedObj (fun i ↦ (rule x i).toReal) x = 1 := by
    rw [SketchProblem.expectedObj_def, Fin.sum_univ_two]
    simp only [rule, P.gcsUniformRule_apply, hset, hobj]
    norm_num
  have hr : P.errTransform x P.optSol ⬝ᵥ P.errTransform x P.optSol = 1 := by
    have hopt : P.optSol = 0 := (P.eq_optSol_iff.mpr ⟨by
      rw [(spectralProblem_def hA 0 0).1, (spectralProblem_def hA 0 0).2.1, mulVec_zero],
      ⟨0, by rw [(spectralProblem_def hA 0 0).2.2.1]; simp⟩⟩).symm
    rw [hopt, SketchProblem.errTransform_def, sub_zero]
    have hH1 : matrixHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [matrixHalf_def, CFC.sqrt_one]
    rw [(spectralProblem_def hA 0 0).2.2.2.1, hH1, one_mulVec]
    simpa [x] using eigenbasis_orthonormal_dots hA.isHermitian 1 1
  rw [hexp, hr]; norm_num

/-- Explicit `GS` and `GCS` spectral bounds for unit-diagonal `CD-PD` (`sample.tex` L819–822). -/
theorem cdPdProblem_gs_gcs_spectral_bounds_of_diag_one {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b t : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef) (hdiag : ∀ i, A i i = 1)
    {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ n) (x : Fin n → ℝ)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {τ₁ τ₂ : ℕ} (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ n) (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ n)
    {μ : PMF (Fin n)} (hsupp : ∀ i : Fin n, i ∉ (cdPdProblem hA b t G hG).gcsSet θ τ₁ τ₂
      hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    let P := cdPdProblem hA b t G hG
    let T := matrixInvHalf G * (A * A) * matrixInvHalf G
    let μ2 := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ matNormSq G⁻¹ (A *ᵥ Pi.single i 1))
    let r := P.errTransform x (A⁻¹ *ᵥ b)
    ((minPosEigenvalue T / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
      (minPosEigenvalue T / (n : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
      2 * P.gsObj τ hτ_pos hτ_le x ≤
        min μ2 ((τ : ℝ) * maxEigenvalueReal T / (n : ℝ)) * (r ⬝ᵥ r)) ∧
    ((minPosEigenvalue T / (n : ℝ)) * (r ⬝ᵥ r) ≤
        2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
      2 * P.expectedObj (fun i ↦ (μ i).toReal) x ≤ μ2 * (r ⬝ᵥ r)) := by
  intro P T μ2 r
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hxStar : P.A *ᵥ (A⁻¹ *ᵥ b) = P.b := by
    rw [(cdPdProblem_def hA b t G hG).1, (cdPdProblem_def hA b t G hG).2.1,
      mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, one_mulVec]
  have htop : ∀ v : Fin n → ℝ, v ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := fun v ↦
    ⟨A⁻¹ *ᵥ (G *ᵥ v), by
      rw [mulVecLin_apply, (cdPdProblem_def hA b t G hG).2.2.2.1, (cdPdProblem_def hA b t G hG).1,
        hA.isHermitian.isSymm.eq, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A hAdet, Matrix.mul_one,
        mulVec_mulVec, Matrix.nonsing_inv_mul G hGdet, one_mulVec]⟩
  have hEx := cdPdProblem_exactness hA b t G hG
  have hgs := P.gsObj_spectral_bounds hEx τ hτ_pos hτ_le hxStar (x := x) (htop _) (htop _)
  have hgsu := P.gsObj_uniform_spectral_bounds hEx τ hτ_pos hτ_le hxStar (x := x)
    (htop _) (htop _)
  have hgcs := P.gcs_spectral_bounds hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    hxStar (x := x) (htop _) (htop _) hsupp
  rw [cdPdProblem_totalT_of_diag_one hA b t G hG hdiag,
    cdPdProblem_globalMu2_of_diag_one hA b t G hG hdiag] at hgs hgsu hgcs
  have hr_nn : 0 ≤ r ⬝ᵥ r := by simpa only [star_trivial] using dotProduct_self_star_nonneg r
  exact ⟨⟨hgs.1, hgsu.1, hgs.2⟩,
    ⟨(mul_le_mul_of_nonneg_right hgcs.2.2 hr_nn).trans hgcs.1, hgcs.2.1⟩⟩

/-- Explicit `GS` and `GCS` spectral bounds for `CD-LS` (`sample.tex` L825–827), using the true
column count `q = n` (`1 / n` and `τ / n`). -/
theorem cdLsProblem_gs_gcs_spectral_bounds {m n : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (t : Fin n → ℝ) (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef)
    (hATA : (Aᵀ * A).PosDef) (hcons : ∃ x, A *ᵥ x = b) (hrows : ∀ r, A.row r ≠ 0)
    {τ : ℕ} (hτ_pos : 1 ≤ τ) (hτ_le : τ ≤ n) (x : Fin n → ℝ)
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {τ₁ τ₂ : ℕ} (hτ₁_pos : 1 ≤ τ₁) (hτ₁_le : τ₁ ≤ n) (hτ₂_pos : 1 ≤ τ₂) (hτ₂_le : τ₂ ≤ n)
    {μ : PMF (Fin n)} (hsupp : ∀ i : Fin n, i ∉ (cdLsProblem A b t G hG hATA hcons hrows).gcsSet
      θ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le x → μ i = 0) :
    let P := cdLsProblem A b t G hG hATA hcons hrows
    let D := diagonal (fun i : Fin n ↦ (A.col i ⬝ᵥ A.col i)⁻¹)
    let T := matrixInvHalf G * (Aᵀ * A) * D * (Aᵀ * A) * matrixInvHalf G
    let μ2 := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ matNormSq G⁻¹ (Aᵀ *ᵥ A.col i) / (A.col i ⬝ᵥ A.col i))
    let r := P.errTransform x P.optSol
    ((minPosEigenvalue T / (P.qBar τ x : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
      (minPosEigenvalue T / (n : ℝ)) * (r ⬝ᵥ r) ≤ 2 * P.gsObj τ hτ_pos hτ_le x ∧
      2 * P.gsObj τ hτ_pos hτ_le x ≤
        min μ2 ((τ : ℝ) * maxEigenvalueReal T / (n : ℝ)) * (r ⬝ᵥ r)) ∧
    ((minPosEigenvalue T / (n : ℝ)) * (r ⬝ᵥ r) ≤
        2 * P.expectedObj (fun i ↦ (μ i).toReal) x ∧
      2 * P.expectedObj (fun i ↦ (μ i).toReal) x ≤ μ2 * (r ⬝ᵥ r)) := by
  intro P D T μ2 r
  have hATAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA.isUnit
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have htop : ∀ v : Fin n → ℝ, v ∈ LinearMap.range (P.G⁻¹ * P.Aᵀ).mulVecLin := fun v ↦
    ⟨A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (G *ᵥ v)), by
      rw [mulVecLin_apply, (cdLsProblem_def A b t G hG hATA hcons hrows).2.2.2.1,
        (cdLsProblem_def A b t G hG hATA hcons hrows).1]
      have h1 : Aᵀ *ᵥ (A *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (G *ᵥ v))) = G *ᵥ v := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_nonsing_inv (Aᵀ * A) hATAdet, one_mulVec]
      rw [← mulVec_mulVec, h1, mulVec_mulVec, Matrix.nonsing_inv_mul G hGdet, one_mulVec]⟩
  have hEx := cdLsProblem_exactness A b t G hG hATA hcons hrows
  have hgs := P.gsObj_spectral_bounds hEx τ hτ_pos hτ_le P.A_mulVec_optSol (x := x)
    (htop _) (htop _)
  have hgsu := P.gsObj_uniform_spectral_bounds hEx τ hτ_pos hτ_le P.A_mulVec_optSol (x := x)
    (htop _) (htop _)
  have hgcs := P.gcs_spectral_bounds hEx hθ₀ hθ₁ τ₁ τ₂ hτ₁_pos hτ₁_le hτ₂_pos hτ₂_le
    P.A_mulVec_optSol (x := x) (htop _) (htop _) hsupp
  rw [cdLsProblem_totalT A b t G hG hATA hcons hrows,
    cdLsProblem_globalMu2 A b t G hG hATA hcons hrows] at hgs hgsu hgcs
  have hr_nn : 0 ≤ r ⬝ᵥ r := by simpa only [star_trivial] using dotProduct_self_star_nonneg r
  exact ⟨⟨hgs.1, hgsu.1, hgs.2⟩,
    ⟨(mul_le_mul_of_nonneg_right hgcs.2.2 hr_nn).trans hgcs.1, hgcs.2.1⟩⟩

/-- **Counterexample to the L813 / L825 `q = m` (`(τ / m) λ_max`) upper bound in `CD-LS`**:
On the `3 × 2` matrix `A = ![![1, 0], ![0, 1], ![1, 0]]`, `b = 0`, `t = 0`, `G = 1`, `τ = 1`, and
`x = ![1, 0]`, `Aᵀ * A = diag(2, 1) ≻ 0` and `totalT = diag(2, 1)`, so
`min μ_2 ((τ / 3) * λ_max(totalT)) * ‖r‖^2 = 2 / 3 < 1 = 2 * P.gsObj 1 ... x`. -/
theorem cdLsProblem_m_gt_n_gs_counterexample :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (t : Fin 2 → ℝ)
      (G : Matrix (Fin 2) (Fin 2) ℝ) (hG : G.PosDef) (hATA : (Aᵀ * A).PosDef)
      (hcons : ∃ x, A *ᵥ x = b) (hrows : ∀ r, A.row r ≠ 0) (x : Fin 2 → ℝ),
      let P := cdLsProblem A b t G hG hATA hcons hrows
      let r := P.errTransform x P.optSol
      min P.globalMu2 (((1 : ℝ) / (3 : ℝ)) * maxEigenvalueReal P.totalT) * (r ⬝ᵥ r) <
        2 * P.gsObj 1 le_rfl (by decide) x := by
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 0]]
  have hATA_eq : Aᵀ * A = diagonal ![2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_three]
  have hATA : (Aᵀ * A).PosDef := by
    rw [hATA_eq]; exact Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hcons : ∃ x : Fin 2 → ℝ, A *ᵥ x = 0 := ⟨0, by simp⟩
  have hrows : ∀ r : Fin 3, A.row r ≠ 0 := fun r h ↦ by
    fin_cases r <;> [have := congrFun h 0; have := congrFun h 1; have := congrFun h 0] <;>
      norm_num [A, Matrix.row_apply] at this
  refine ⟨A, 0, 0, 1, Matrix.PosDef.one, hATA, hcons, hrows, ![1, 0], ?_⟩
  dsimp only
  set P := cdLsProblem A 0 0 1 Matrix.PosDef.one hATA hcons hrows
  have hcol0 : A.col 0 = ![1, 0, 1] := by ext r; fin_cases r <;> simp [A, Matrix.col_apply]
  have hcol1 : A.col 1 = ![0, 1, 0] := by ext r; fin_cases r <;> simp [A, Matrix.col_apply]
  have hd0 : A.col 0 ⬝ᵥ A.col 0 = 2 := by
    rw [hcol0]; simp [dotProduct, Fin.sum_univ_three]; norm_num
  have hd1 : A.col 1 ⬝ᵥ A.col 1 = 1 := by rw [hcol1]; simp [dotProduct, Fin.sum_univ_three]
  have hinvHalf1 : matrixInvHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [matrixInvHalf_def, CFC.sqrt_one, inv_one]
  have hT_eq : P.totalT = diagonal ![2, 1] := by
    rw [cdLsProblem_totalT, hATA_eq, hinvHalf1, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagonal_apply, hd0, hd1]
  have hT_herm : P.totalT.IsHermitian := by
    rw [hT_eq]; exact (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num).isHermitian
  have hmaxT : maxEigenvalueReal P.totalT ≤ 2 := maxEigenvalueReal_le_of_dot_le hT_herm fun v ↦ by
    rw [hT_eq]; simp [dotProduct, mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hμ2 : P.globalMu2 = 2 := by
    rw [cdLsProblem_globalMu2]
    have hle : ∀ i : Fin 2, matNormSq 1⁻¹ (Aᵀ *ᵥ A.col i) / (A.col i ⬝ᵥ A.col i) ≤ 2 :=
      Fin.forall_fin_two.mpr ⟨by
        rw [hd0, hcol0]; simp [matNormSq_one, dotProduct, A]; norm_num,
        by rw [hd1, hcol1]; simp [matNormSq_one, dotProduct, A]⟩
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ hle i)
      ((le_of_eq ?_).trans (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2))))
    rw [hd0, hcol0]; simp [matNormSq_one, dotProduct, A]; norm_num
  have hopt : P.optSol = 0 := (P.eq_optSol_iff.mpr ⟨by
    rw [(cdLsProblem_def A 0 0 1 Matrix.PosDef.one hATA hcons hrows).1,
      (cdLsProblem_def A 0 0 1 Matrix.PosDef.one hATA hcons hrows).2.1, mulVec_zero],
    ⟨0, by rw [(cdLsProblem_def A 0 0 1 Matrix.PosDef.one hATA hcons hrows).2.2.1]; simp⟩⟩).symm
  have hr : P.errTransform ![1, 0] P.optSol ⬝ᵥ P.errTransform ![1, 0] P.optSol = 1 := by
    have hH1 : matrixHalf (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [matrixHalf_def, CFC.sqrt_one]
    rw [hopt, SketchProblem.errTransform_def, sub_zero,
      (cdLsProblem_def A 0 0 1 Matrix.PosDef.one hATA hcons hrows).2.2.2.1, hH1, one_mulVec]
    simp [dotProduct]
  have hf0 : P.sketchObj 0 ![1, 0] = 1 := by
    rw [cdLsProblem_sketchObj, hd0, hcol0]
    simp [A, dotProduct, Fin.sum_univ_three]; norm_num
  have hf1 : P.sketchObj 1 ![1, 0] = 0 := by
    rw [cdLsProblem_sketchObj, hd1, hcol1]
    simp [A, dotProduct, Fin.sum_univ_three]
  have hgs : 2 * P.gsObj 1 le_rfl (by decide) ![1, 0] = 1 := by
    rw [P.gsObj_one (by decide) ![1, 0], Fin.sum_univ_two, hf0, hf1]; norm_num
  rw [hr, mul_one, hgs, hμ2]
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- **Counterexample for the unnormalized sum in Theorem 13 (`th:ssd3`)**:
at `k = 2` on `A = G = B = S₀ = 1`, `ω = 1`, `x₀ = ![1]`, `1 / 4 < 1 / 2`. -/
theorem th_ssd3_unnormalized_sum_counterexample :
    ∃ (P : SketchProblem 1 1 1 1) (pDist : PMF (Fin 1)) (ω : ℝ) (x₀ : Fin 1 → ℝ),
      P.Exactness ∧ 0 < ω ∧ ω < 2 ∧ 0 < P.globalMu2 ∧
      let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
      P.globalMu2 * matNormSq P.G (x₀ - P.optSol) / (2 * ω * (2 : ℝ) * (2 - ω)) <
        ∫ x, P.expectedObj (fun i ↦ (pDist i).toReal) (∑ l ∈ Finset.range 2, x l) ∂μ := by
  classical
  let P : SketchProblem 1 1 1 1 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1, S := fun _ ↦ 1, G_posDef := Matrix.PosDef.one,
      B_posDef := Matrix.PosDef.one, consistent := ⟨0, by simp⟩,
      no_zero_rows := fun r h ↦ by have := congrFun h r; simp [Matrix.row_apply] at this }
  have hH : P.sketchProjH 0 = 1 := by
    rw [SketchProblem.sketchProjH_def]
    simp [P, symmPinv_def, covariancePseudoInverse_of_posDef Matrix.PosDef.one]
  have hT : P.sketchT 0 = 1 := by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def, hH]
    simp [P, matrixInvHalf_def, CFC.sqrt_one]
  have hμ2 : P.globalMu2 = 1 := P.globalMu2_eq_one_of_G_eq_B rfl ⟨0, by rw [hT]; exact one_ne_zero⟩
  have hopt : P.optSol = 0 := (P.eq_optSol_iff.mpr ⟨by simp [P], ⟨0, by simp [P]⟩⟩).symm
  let pDist : PMF (Fin 1) := PMF.pure 0
  have hp0 : (pDist 0).toReal = 1 := by
    rw [show pDist = PMF.pure 0 from rfl, PMF.pure_apply]; simp
  refine ⟨P, pDist, 1, ![1],
    Or.inl (by rw [SketchProblem.sumH_def, Fin.sum_univ_one, hH]; exact Matrix.PosDef.one),
    zero_lt_one, one_lt_two, by rw [hμ2]; exact zero_lt_one, ?_⟩
  dsimp only
  set μ := P.ssdTrajLaw 1 ![1] (fun _ ↦ pDist) measurable_const
  have hstep0 : P.ssdStep 1 0 ![1] = 0 := by
    rw [SketchProblem.ssdStep_def, ssdStepsize_eq_one_of_G_eq_B P rfl 0, mul_one, one_smul,
      show P.sketchGradG 0 ![1] = ![1] by
        rw [SketchProblem.sketchGradG_def, SketchProblem.sketchGrad_def, hH]
        ext j; fin_cases j; simp [P], sub_self]
  let φ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → ℝ := fun y z ↦
    P.expectedObj (fun i ↦ (pDist i).toReal) (y + z)
  have hφ_meas : Measurable φ.uncurry := by
    simp only [φ, SketchProblem.expectedObj_def, Fin.sum_univ_one, hp0, one_mul,
      SketchProblem.sketchObj_def, hH, matNormSq_def, mulVec, dotProduct]
    exact (show Continuous fun q : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ _ by fun_prop).measurable
  have hint_eq : ∫ x, P.expectedObj (fun i ↦ (pDist i).toReal) (∑ l ∈ Finset.range 2, x l) ∂μ =
      1 / 2 := by
    rw [show (fun x : ℕ → Fin 1 → ℝ ↦ P.expectedObj (fun i ↦ (pDist i).toReal)
        (∑ l ∈ Finset.range 2, x l)) = fun x ↦ φ (x 0) (x 1) by
          ext x; simp [φ, Finset.sum_range_succ],
      P.integral_pair_succ_ssdTrajLaw 1 ![1] (fun _ ↦ pDist) measurable_const 0 hφ_meas,
      P.integral_zero_ssdTrajLaw 1 ![1] (fun _ ↦ pDist) measurable_const
        (fun y ↦ ∑ i : Fin 1, (pDist i).toReal * φ y (P.ssdStep 1 i y)),
      Fin.sum_univ_one, hp0, one_mul, hstep0]
    simp [φ, SketchProblem.expectedObj_def, SketchProblem.sketchObj_def, hH, hp0, P,
      matNormSq_def, dotProduct]
  rw [hint_eq, hμ2, hopt, sub_zero, show matNormSq P.G (![1] : Fin 1 → ℝ) = 1 by
    simp [P, matNormSq_def, dotProduct]]
  norm_num

end Section6BoundsAndErrata

end Papers.arxiv_2012_13087
