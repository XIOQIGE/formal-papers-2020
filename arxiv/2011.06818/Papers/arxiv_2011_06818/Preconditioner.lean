module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davod Khojasteh Salkuyeh, "A new iterative
   method for solving a class of two-by-two block complex linear systems", arXiv:2011.06818v2,
   https://arxiv.org/abs/2011.06818. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.RestartedGMRES
public import Papers.arxiv_2011_06818.ASSS
public import Papers.arxiv_2011_06818.GlobalCG
public import Papers.arxiv_2011_06818.InexactASSS
public import Papers.arxiv_2011_06818.RealReformulation

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# The ASSS Preconditioner, Global-CG Coupling, Restarted GMRES, and End-to-End Convergence

Formalization of Global-CG inexact ASSS (`iasssGlobalCGStep`) from Section 3, the ASSS
preconditioner `𝒫_α` and restarted GMRES(`ℓ`) convergence analysis from Section 4 of Davod
Khojasteh Salkuyeh, *"A new iterative method for solving a class of two-by-two block complex
linear systems"* (`arXiv:2011.06818v2`, Calcolo 2021), and the end-to-end equivalence bridging
the optimal control/KKT systems to ASSS and GMRES convergence under standard Lean axioms:

1. **Global-CG inexact ASSS**: `iasssGlobalCGStep` and exact recovery
   `iasssGlobalCGStep_eq_asssStep_of_card_le` in `≤ Fintype.card I` inner CG iterations.
2. **Positive realness and restarted GMRES(`ℓ`) convergence**: `symmPart_matB`,
   `posDef_symmPart_matB`, `isStrictlyAccretive_matB`, `minEigenvalue_matM_eq`,
   `norm_sub_restartedGmresIterate_matB_le`, and `tendsto_restartedGmresIterate_matB`.
3. **ASSS preconditioner `𝒫_α` and spectrum**: `asssPrecond`, `asssRemainder`,
   `inv_asssPrecond_eq`, `asssPrecond_sub_asssRemainder`, `inv_asssPrecond_mul_asssRemainder`,
   `inv_asssPrecond_mul_matB`, eigenvalue clustering inside `{z ∈ ℂ | ‖z - 1‖ < 1}`, similarity
   contraction `norm_sub_restartedGmresIterate_asssPrecond_le`, and Algorithm 3 sweep solvers
   `asssPrecondApply` and `asssPrecondApplyGlobalCG`.
4. **End-to-end OCP/KKT-to-ASSS bridge and `Fin 2` witness**:
   `matB_mulVec_asssRealVec_iff_complexTwoBlock`, `tendsto_asssStep_to_ocpMinimizer`, and
   `exists_asssPrecond_fin_two_witness`.

## Source correspondence

- `ASSS-Rev.tex` (`arXiv:2011.06818v2`):
  - Section 3 (`ASSS-Rev.tex:552-597`): `iasssGlobalCGStep`,
    `iasssGlobalCGStep_eq_asssStep_of_card_le`.
  - Section 4 (`ASSS-Rev.tex:601-650`): `symmPart_matB`, `posDef_symmPart_matB`,
    `isStrictlyAccretive_matB`, `tendsto_restartedGmresIterate_matB`, `asssPrecond`,
    `asssRemainder`, `inv_asssPrecond_eq`, `asssPrecond_sub_asssRemainder`,
    `inv_asssPrecond_mul_asssRemainder`, `inv_asssPrecond_mul_matB`,
    `norm_sub_one_le_asssZeta_of_mem_spectrum`, `norm_sub_one_le_asssGamma_of_mem_spectrum`,
    `asssPrecondApply`, `asssPrecondApply_eq_inv_mulVec`, `asssPrecondApplyGlobalCG`,
    `asssPrecondApplyGlobalCG_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2011_06818

noncomputable section PreconditionerSection

open Filter Matrix Polynomial Topology
open scoped Kronecker Matrix MatrixOrder ENNReal NNReal

section Helpers

private lemma inv_mulVec_cancel_left {J : Type*} [Fintype J] [DecidableEq J] {A : Matrix J J ℝ}
    (hA : IsUnit A) (v : J → ℝ) : A *ᵥ (A⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), one_mulVec]

private lemma inv_commute_of_commute {J : Type*} [Fintype J] [DecidableEq J]
    {A B : Matrix J J ℝ} (hA : IsUnit A) (hcomm : A * B = B * A) : A⁻¹ * B = B * A⁻¹ := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  calc A⁻¹ * B = A⁻¹ * B * (A * A⁻¹) := by rw [Matrix.mul_nonsing_inv A hdet, Matrix.mul_one]
    _ = A⁻¹ * (B * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (A⁻¹ * A) * B * A⁻¹ := by rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = B * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

/-- Symmetry of `matM M` for symmetric `M`. -/
theorem isSymm_matM {J : Type*} (M : Matrix J J ℝ) (hM : M.IsSymm) : (matM M).IsSymm := by
  rw [matM_def]; exact isSymm_one.kronecker hM

end Helpers

/-! ### 1. Global-CG Inexact ASSS Exact Recovery -/

section GlobalCGIASSS

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One step of inexact ASSS using `jM` and `jK` preconditioned global CG iterations. -/
def iasssGlobalCGStep (M K : Matrix I I ℝ) (ν ω α : ℝ) (PM PK : Matrix I I ℝ) (jM jK : ℕ)
    (b x : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  iasssStep M K ν ω (globalCGSolve4 (α • 1 + M) PM jM)
    (globalCGSolve4 (α • 1 + etaParam ν ω • K) PK jK) b x

/-- Definitional expansion of `iasssGlobalCGStep`. -/
theorem iasssGlobalCGStep_def (M K : Matrix I I ℝ) (ν ω α : ℝ) (PM PK : Matrix I I ℝ) (jM jK : ℕ)
    (b x : Fin 4 × I → ℝ) :
    iasssGlobalCGStep M K ν ω α PM PK jM jK b x =
      iasssStep M K ν ω (globalCGSolve4 (α • 1 + M) PM jM)
        (globalCGSolve4 (α • 1 + etaParam ν ω • K) PK jK) b x := rfl

/-- When both global CG loops run `≥ Fintype.card I` steps, `iasssGlobalCGStep = asssStep`. -/
theorem iasssGlobalCGStep_eq_asssStep_of_card_le {M K PM PK : Matrix I I ℝ}
    (hM : M.PosSemidef) (hK : K.PosSemidef) (hPM : PM.PosDef) (hPK : PK.PosDef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) {jM jK : ℕ}
    (hjM : Fintype.card I ≤ jM) (hjK : Fintype.card I ≤ jK) (b x : Fin 4 × I → ℝ) :
    iasssGlobalCGStep M K ν ω α PM PK jM jK b x = asssStep M K ν ω α b x := by
  have hAM : (α • (1 : Matrix I I ℝ) + M).PosDef := (PosDef.one.smul hα).add_posSemidef hM
  have hAK : (α • (1 : Matrix I I ℝ) + etaParam ν ω • K).PosDef :=
    (PosDef.one.smul hα).add_posSemidef (hK.smul (etaParam_nonneg ν ω))
  have hsolveM : globalCGSolve4 (α • 1 + M) PM jM =
      fun r ↦ (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M)⁻¹ *ᵥ r := funext fun r ↦ by
    rw [globalCGSolve4_eq_one_kronecker_inv hAM hPM hjM r, ← alpha_add_matM_eq_one_kronecker]
  have hsolveK : globalCGSolve4 (α • 1 + etaParam ν ω • K) PK jK =
      fun r ↦ (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω)⁻¹ *ᵥ r := funext fun r ↦ by
    rw [globalCGSolve4_eq_one_kronecker_inv hAK hPK hjK r, ← alpha_add_matK_eq_one_kronecker]
  rw [iasssGlobalCGStep_def, hsolveM, hsolveK]
  exact iasssStep_eq_asssStep_of_exact hM hK hν hα ω b x

end GlobalCGIASSS

/-! ### 2. Positive Realness of `ℬ`, Restarted GMRES, `𝒫_α`, and Sweep Application -/

section PreconditionerAndGMRES

open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma toEuclideanLin_inv_cancel {J : Type*} [Fintype J] [DecidableEq J]
    {A : Matrix J J ℝ} (hA : IsUnit A) (y : EuclideanSpace ℝ J) :
    A⁻¹.toEuclideanLin (A.toEuclideanLin y) = y := by
  have hdet := A.isUnit_iff_isUnit_det.mp hA
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    nonsing_inv_mul A hdet, toLpLin_one, LinearMap.id_apply]

omit [DecidableEq I] in
private lemma exists_unit_minEigenvector_matM [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsSymm) :
    ∃ w : Fin 4 × I → ℝ, w ⬝ᵥ w = 1 ∧ matM M *ᵥ w = hM.minEigenvalue • w := by
  obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_minEigenvalue
  let w : Fin 4 × I → ℝ := fun p ↦ if p.1 = 0 then v p.2 else 0
  refine ⟨w, by simpa [dotProduct, w, Fintype.sum_prod_type] using hv1, ?_⟩
  ext ⟨a, i⟩; simp only [matM_def, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply]
  by_cases ha : a = 0
  · subst ha; simp only [w, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    have heig_i := congr_fun heig i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at heig_i; rw [← heig_i]; simp
  · simp [w, ha]

/-- Symmetric part `(1 / 2) (ℬ + ℬᵀ) = ℳ` of `matB`. -/
theorem symmPart_matB {M K : Matrix I I ℝ} (hM : M.IsSymm) (hK : K.IsSymm) (ν ω : ℝ) :
    (1 / 2 : ℝ) • (matB M K ν ω + (matB M K ν ω)ᵀ) = matM M := by
  rw [add_comm, transpose_matB_add_matB hM hK, smul_smul]; norm_num

/-- Positive definiteness of the symmetric part of `matB` for SPD `M` and symmetric `K`. -/
theorem posDef_symmPart_matB {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm) (ν ω : ℝ) :
    ((1 / 2 : ℝ) • (matB M K ν ω + (matB M K ν ω)ᵀ)).PosDef := by
  rw [symmPart_matB hM.isHermitian.isSymm hK ν ω]; exact posDef_matM hM

/-- Strict accretivity (positive realness) of `matB` for SPD `M` and symmetric `K`. -/
theorem isStrictlyAccretive_matB {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.IsSymm) (ν ω : ℝ) :
    (matB M K ν ω).IsStrictlyAccretive ∧
      ∀ x : Fin 4 × I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (matB M K ν ω *ᵥ x) := by
  have hpos : ∀ x : Fin 4 × I → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (matB M K ν ω *ᵥ x) := fun x hx ↦ by
    rw [dotProduct_matB_mulVec hM.isHermitian.isSymm hK]
    simpa [star_trivial] using (posDef_matM hM).dotProduct_mulVec_pos hx
  refine ⟨Matrix.isStrictlyAccretive_iff.mpr fun v hv ↦ ?_, hpos⟩
  rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact hpos v.ofLp (fun h0 ↦ hv (WithLp.ofLp_injective 2 h0))

omit [DecidableEq I] in
/-- Exact equality `λ_min(ℳ) = λ_min(M)` for symmetric `M` on `[Nonempty I]`. -/
theorem minEigenvalue_matM_eq [Nonempty I] {M : Matrix I I ℝ} (hM : M.IsSymm) :
    (isSymm_matM M hM).minEigenvalue = hM.minEigenvalue := by
  classical
  refine le_antisymm ?_ ((isSymm_matM M hM).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · obtain ⟨w, hw1, hMw⟩ := exists_unit_minEigenvector_matM hM
    exact ((isSymm_matM M hM).eigenvalue_mem_Icc_of_mulVec_eq_smul
      (fun h0 ↦ by simp [h0] at hw1) hMw).1
  · have hblock : c ⬝ᵥ (matM M *ᵥ c) =
        ∑ r : Fin 4, (fun i ↦ c (r, i)) ⬝ᵥ (M *ᵥ fun i ↦ c (r, i)) := by
      simpa [matM_def, star_trivial] using Matrix.star_dotProduct_one_kronecker_mulVec M c
    have hdot_sum : c ⬝ᵥ c = ∑ r : Fin 4, (fun i ↦ c (r, i)) ⬝ᵥ (fun i ↦ c (r, i)) := by
      simp [dotProduct, Fintype.sum_prod_type]
    rw [hblock, hdot_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ hM.minEigenvalue_mul_dotProduct_le _

/-- Restarted GMRES(`ℓ`) contraction for `ℬ x = b` for every `ℓ ≥ 1` with SPD `M`, symmetric `K`. -/
theorem norm_sub_restartedGmresIterate_matB_le [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.IsSymm) (ν ω : ℝ) (b x₀ : EuclideanSpace ℝ (Fin 4 × I))
    {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    ‖b - (matB M K ν ω).toEuclideanLin ((matB M K ν ω).restartedGmresIterate b x₀ l k)‖ ≤
      Real.sqrt (1 - hM.isHermitian.isSymm.minEigenvalue ^ 2 / ‖matB M K ν ω‖ ^ 2) ^ k *
        ‖b - (matB M K ν ω).toEuclideanLin x₀‖ := by
  have h := Matrix.norm_sub_restartedGmresIterate_le_of_posDef_symmPart
    (posDef_symmPart_matB hM hK ν ω) b x₀ hl k
  have hmin : ((posDef_symmPart_matB hM hK ν ω).isHermitian.isSymm).minEigenvalue =
      hM.isHermitian.isSymm.minEigenvalue := by
    have hs : (1 / 2 : ℝ) • (matB M K ν ω + (matB M K ν ω)ᵀ) = matM M :=
      symmPart_matB hM.isHermitian.isSymm hK ν ω
    rw [← minEigenvalue_matM_eq hM.isHermitian.isSymm]; congr 1
  rwa [hmin] at h

/-- **Convergence of restarted GMRES(`ℓ`) to `ℬ⁻¹ b`** for every `ℓ ≥ 1`. -/
theorem tendsto_restartedGmresIterate_matB [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.IsSymm) (ν ω : ℝ) (b x₀ : EuclideanSpace ℝ (Fin 4 × I))
    {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun k ↦ (matB M K ν ω).restartedGmresIterate b x₀ l k) atTop
      (nhds ((matB M K ν ω)⁻¹.toEuclideanLin b)) := by
  have hB : IsUnit (matB M K ν ω) := isUnit_matB hM hK ν ω
  let μ := hM.isHermitian.isSymm.minEigenvalue; have hμ_pos : 0 < μ := hM.isSymm_minEigenvalue_pos
  have hμ_le : μ ≤ ‖matB M K ν ω‖ := by
    obtain ⟨w, hw_dot, hMw⟩ := exists_unit_minEigenvector_matM hM.isHermitian.isSymm
    let x : EuclideanSpace ℝ (Fin 4 × I) := WithLp.toLp 2 w
    have hx_norm : ‖x‖ = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simpa [dotProduct, sq] using hw_dot
      nlinarith [norm_nonneg x]
    have hdot : w ⬝ᵥ (matB M K ν ω *ᵥ w) = μ := by
      rw [dotProduct_matB_mulVec hM.isHermitian.isSymm hK, hMw, dotProduct_smul, smul_eq_mul,
        hw_dot, mul_one]
    have hle : ‖w ⬝ᵥ (matB M K ν ω *ᵥ w)‖ ≤ ‖matB M K ν ω‖ * ‖x‖ ^ 2 := by
      rw [show w ⬝ᵥ (matB M K ν ω *ᵥ w) = inner ℝ x ((matB M K ν ω).toEuclideanLin x) by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl]
      calc ‖inner ℝ x ((matB M K ν ω).toEuclideanLin x)‖
          ≤ ‖x‖ * ‖(matB M K ν ω).toEuclideanLin x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖matB M K ν ω‖ * ‖x‖) := mul_le_mul_of_nonneg_left
            ((matB M K ν ω).l2_opNorm_mulVec x) (norm_nonneg x)
        _ = ‖matB M K ν ω‖ * ‖x‖ ^ 2 := by ring
    rw [hdot, hx_norm, one_pow, mul_one] at hle; exact (le_abs_self μ).trans hle
  let ρ := Real.sqrt (1 - μ ^ 2 / ‖matB M K ν ω‖ ^ 2)
  have hρ_lt : ρ < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]
    linarith [div_pos (sq_pos_of_pos hμ_pos) (sq_pos_of_pos (hμ_pos.trans_le hμ_le))]
  have hpow_lim : Tendsto (fun k ↦ ρ ^ k * ‖b - (matB M K ν ω).toEuclideanLin x₀‖) atTop (nhds 0) :=
    by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hρ_lt).mul_const
        ‖b - (matB M K ν ω).toEuclideanLin x₀‖
  have hres0 : Tendsto (fun k ↦ ‖b - (matB M K ν ω).toEuclideanLin
      ((matB M K ν ω).restartedGmresIterate b x₀ l k)‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_sub_restartedGmresIterate_matB_le hM hK ν ω b x₀ hl k)
  have hbound : ∀ (Binv : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) (y : EuclideanSpace ℝ (Fin 4 × I)),
      Binv.toEuclideanLin ((matB M K ν ω).toEuclideanLin y) = y →
      ‖y - Binv.toEuclideanLin b‖ ≤ ‖Binv‖ * ‖b - (matB M K ν ω).toEuclideanLin y‖ := by
    intro Binv y hy
    rw [show y - Binv.toEuclideanLin b =
        -(Binv.toEuclideanLin (b - (matB M K ν ω).toEuclideanLin y))
      by rw [map_sub, hy]; abel, norm_neg]
    change ‖Binv.toLpLin 2 2 (b - (matB M K ν ω).toEuclideanLin y)‖ ≤ _
    rw [Matrix.toLpLin_apply]; exact Binv.l2_opNorm_mulVec _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using hres0.const_mul ‖(matB M K ν ω)⁻¹‖)
    (fun _ ↦ norm_nonneg _) (fun k ↦ hbound (matB M K ν ω)⁻¹ _ (toEuclideanLin_inv_cancel hB _))

/-- Invertibility and explicit formula `(I + 𝒢)⁻¹ = (1/2) (I - 𝒢)` for `ν > 0`. -/
theorem inv_one_add_matG {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    IsUnit ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω) ∧
      ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω)⁻¹ =
        (1 / 2 : ℝ) • (1 - matG ν ω) := by
  have hprod : ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω) *
      ((1 / 2 : ℝ) • (1 - matG ν ω)) = 1 := by
    rw [Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one, matG_mul_self hν]
    have hsub : (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) - matG ν ω + (matG ν ω - -1) =
        (2 : ℝ) • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) := by
      ext p q; by_cases hpq : p = q; · simp [hpq]; ring
      · simp [hpq]
    rw [hsub, smul_smul]; norm_num
  exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hprod⟩, Matrix.inv_eq_right_inv hprod⟩

/-- The ASSS preconditioner `𝒫_α = α⁻¹ (I + 𝒢)⁻¹ (α I + ℳ) 𝒢 (α I + 𝒦)`. -/
def asssPrecond (M K : Matrix I I ℝ) (ν ω α : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  α⁻¹ • ((1 + matG ν ω)⁻¹ * (α • 1 + matM M) * matG ν ω * (α • 1 + matK K ν ω))

/-- Definitional expansion of `asssPrecond`. -/
theorem asssPrecond_def (M K : Matrix I I ℝ) (ν ω α : ℝ) :
    asssPrecond M K ν ω α =
      α⁻¹ • ((1 + matG ν ω)⁻¹ * (α • 1 + matM M) * matG ν ω * (α • 1 + matK K ν ω)) := rfl

/-- The ASSS remainder matrix `𝒬_α = α⁻¹ (I + 𝒢)⁻¹ (α 𝒢 - ℳ) (α I - 𝒢 𝒦)`. -/
def asssRemainder (M K : Matrix I I ℝ) (ν ω α : ℝ) : Matrix (Fin 4 × I) (Fin 4 × I) ℝ :=
  α⁻¹ • ((1 + matG ν ω)⁻¹ * (α • matG ν ω - matM M) * (α • 1 - matG ν ω * matK K ν ω))

/-- Definitional expansion of `asssRemainder`. -/
theorem asssRemainder_def (M K : Matrix I I ℝ) (ν ω α : ℝ) :
    asssRemainder M K ν ω α =
      α⁻¹ • ((1 + matG ν ω)⁻¹ * (α • matG ν ω - matM M) * (α • 1 - matG ν ω * matK K ν ω)) := rfl

/-- Invertibility and explicit inverse formulas for `𝒫_α`. -/
theorem inv_asssPrecond_eq {M K : Matrix I I ℝ} (hM : M.PosSemidef) (hK : K.PosSemidef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    IsUnit (asssPrecond M K ν ω α) ∧
      (asssPrecond M K ν ω α)⁻¹ =
        α • ((α • 1 + matK K ν ω)⁻¹ * (matG ν ω)⁻¹ * (α • 1 + matM M)⁻¹ * (1 + matG ν ω)) ∧
      (asssPrecond M K ν ω α)⁻¹ =
        -(α • ((α • 1 + matK K ν ω)⁻¹ * matG ν ω * (α • 1 + matM M)⁻¹ * (1 + matG ν ω))) := by
  have h1G := (inv_one_add_matG (I := I) hν ω).1
  have hM_det := (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M).isUnit_iff_isUnit_det.mp
    (isUnit_alpha_add_matM hM hα)
  have hK_det := (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matK K ν ω).isUnit_iff_isUnit_det.mp
    (isUnit_alpha_add_matK hK hα ν ω)
  have hG_det := (matG (I := I) ν ω).isUnit_iff_isUnit_det.mp (isUnit_matG hν ω)
  have h1G_det := ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω).isUnit_iff_isUnit_det.mp h1G
  let Qinv := α • ((α • 1 + matK K ν ω)⁻¹ * (matG ν ω)⁻¹ * (α • 1 + matM M)⁻¹ *
    ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω))
  have hprod : asssPrecond M K ν ω α * Qinv = 1 := by
    rw [asssPrecond_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne',
      one_smul]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (α • 1 + matK K ν ω) (α • 1 + matK K ν ω)⁻¹,
      Matrix.mul_nonsing_inv _ hK_det, Matrix.one_mul,
      ← Matrix.mul_assoc (matG ν ω) (matG ν ω)⁻¹, Matrix.mul_nonsing_inv _ hG_det, Matrix.one_mul,
      ← Matrix.mul_assoc (α • 1 + matM M) (α • 1 + matM M)⁻¹, Matrix.mul_nonsing_inv _ hM_det,
      Matrix.one_mul, Matrix.nonsing_inv_mul _ h1G_det]
  have hinv1 : (asssPrecond M K ν ω α)⁻¹ = Qinv := Matrix.inv_eq_right_inv hprod
  have hinv2 : Qinv = -(α • ((α • 1 + matK K ν ω)⁻¹ * matG ν ω * (α • 1 + matM M)⁻¹ *
      (1 + matG ν ω))) := by
    simp only [Qinv, inv_matG hν ω, Matrix.mul_neg, Matrix.neg_mul, smul_neg]
  exact ⟨isUnit_iff_exists_inv.mpr ⟨Qinv, hprod⟩, hinv1, hinv1.trans hinv2⟩

/-- Splitting identity `𝒫_α - 𝒬_α = ℬ`. -/
theorem asssPrecond_sub_asssRemainder (M K : Matrix I I ℝ) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (ω : ℝ) : asssPrecond M K ν ω α - asssRemainder M K ν ω α = matB M K ν ω := by
  have h1G_det := ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω).isUnit_iff_isUnit_det.mp
    (inv_one_add_matG (I := I) hν ω).1
  rw [asssPrecond_def, asssRemainder_def, ← smul_sub,
    Matrix.mul_assoc ((1 + matG ν ω)⁻¹) (α • 1 + matM M),
    Matrix.mul_assoc ((1 + matG ν ω)⁻¹) ((α • 1 + matM M) * matG ν ω),
    Matrix.mul_assoc ((1 + matG ν ω)⁻¹) (α • matG ν ω - matM M), ← Matrix.mul_sub]
  have hdiff : ((α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M) * matG ν ω) *
        (α • 1 + matK K ν ω) -
      (α • matG ν ω - matM M) * (α • 1 - matG ν ω * matK K ν ω) =
      α • ((1 + matG ν ω) * matM M + (matG ν ω - 1) * matK K ν ω) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc, matG_mul_self hν,
      neg_one_mul, matM_mul_matG]
    ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]; ring
  rw [hdiff, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, Matrix.mul_add,
    ← Matrix.mul_assoc ((1 + matG ν ω)⁻¹) (1 + matG ν ω), Matrix.nonsing_inv_mul _ h1G_det,
    Matrix.one_mul]
  have hG_sub : ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω)⁻¹ *
      (matG ν ω - 1) = matG ν ω := by
    have hmul : ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω) * matG ν ω =
        matG ν ω - 1 := by rw [Matrix.add_mul, Matrix.one_mul, matG_mul_self hν]; abel
    rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1G_det, Matrix.one_mul]
  rw [← Matrix.mul_assoc ((1 + matG ν ω)⁻¹) (matG ν ω - 1), hG_sub, matB_def]

/-- Iteration-matrix factorization `𝒫_α⁻¹ 𝒬_α = 𝒯_α`. -/
theorem inv_asssPrecond_mul_asssRemainder {M K : Matrix I I ℝ} (hM : M.PosSemidef)
    (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    (asssPrecond M K ν ω α)⁻¹ * asssRemainder M K ν ω α = asssIterMatrix M K ν ω α := by
  have h1G_det := ((1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matG ν ω).isUnit_iff_isUnit_det.mp
    (inv_one_add_matG (I := I) hν ω).1
  have hM_comm : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M) * matG ν ω =
      matG ν ω * (α • 1 + matM M) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, matM_mul_matG]
  have hMinv_comm := inv_commute_of_commute (isUnit_alpha_add_matM hM hα) hM_comm
  have hMinv_comm_M : (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) + matM M)⁻¹ *
      (α • 1 + matG ν ω * matM M) =
      (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹ := by
    refine inv_commute_of_commute (isUnit_alpha_add_matM hM hα) ?_
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, ← Matrix.mul_assoc, matM_mul_matG]
    rw [Matrix.mul_assoc (matG ν ω)]; ext p q; simp only [Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  rw [(inv_asssPrecond_eq hM hK hν hα ω).2.1, asssRemainder_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_inv_cancel₀ hα.ne', one_smul]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (1 + matG ν ω) (1 + matG ν ω)⁻¹, Matrix.mul_nonsing_inv _ h1G_det,
    Matrix.one_mul]
  have hG_mid : (matG ν ω)⁻¹ * ((α • 1 + matM M)⁻¹ * ((α • matG ν ω - matM M) *
      (α • 1 - matG ν ω * matK K ν ω))) =
      (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹ * (α • 1 - matG ν ω * matK K ν ω) := by
    calc (matG ν ω)⁻¹ * ((α • 1 + matM M)⁻¹ * ((α • matG ν ω - matM M) *
          (α • 1 - matG ν ω * matK K ν ω)))
        = (-(matG ν ω) * (α • 1 + matM M)⁻¹) *
            ((α • matG ν ω - matM M) * (α • 1 - matG ν ω * matK K ν ω)) := by
          rw [inv_matG hν ω, Matrix.mul_assoc]
      _ = (α • 1 + matM M)⁻¹ * (-(matG ν ω) * (α • matG ν ω - matM M)) *
            (α • 1 - matG ν ω * matK K ν ω) := by
          rw [Matrix.neg_mul, ← hMinv_comm, ← Matrix.mul_neg]; simp only [Matrix.mul_assoc]
      _ = (α • 1 + matM M)⁻¹ * (α • 1 + matG ν ω * matM M) * (α • 1 - matG ν ω * matK K ν ω) := by
          congr 2; rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_smul, matG_mul_self hν, smul_neg,
            neg_sub, sub_neg_eq_add, add_comm]
      _ = (α • 1 + matG ν ω * matM M) * (α • 1 + matM M)⁻¹ * (α • 1 - matG ν ω * matK K ν ω) := by
          rw [hMinv_comm_M]
  rw [hG_mid, asssIterMatrix_def]; simp only [Matrix.mul_assoc]

/-- Preconditioned operator identity `𝒫_α⁻¹ ℬ = I - 𝒯_α`. -/
theorem inv_asssPrecond_mul_matB {M K : Matrix I I ℝ} (hM : M.PosSemidef) (hK : K.PosSemidef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    (asssPrecond M K ν ω α)⁻¹ * matB M K ν ω = 1 - asssIterMatrix M K ν ω α := by
  have hP := (inv_asssPrecond_eq hM hK hν hα ω).1
  rw [← asssPrecond_sub_asssRemainder M K hν hα ω, Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ ((asssPrecond M K ν ω α).isUnit_iff_isUnit_det.mp hP),
    inv_asssPrecond_mul_asssRemainder hM hK hν hα ω]

private lemma norm_sub_one_le_of_spectralRadius_le {M K : Matrix I I ℝ} (hM : M.PosSemidef)
    (hK : K.PosSemidef) {ν α r : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hrho : spectralRadius ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) ≤ ENNReal.ofReal r)
    {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (((asssPrecond M K ν ω α)⁻¹ * matB M K ν ω).map Complex.ofReal)) :
    ‖lam - 1‖ ≤ r ∧ ‖lam - 1‖ < 1 ∧ 0 < lam.re := by
  have hmap : (((asssPrecond M K ν ω α)⁻¹ * matB M K ν ω).map Complex.ofReal) =
      1 - (asssIterMatrix M K ν ω α).map Complex.ofReal := by
    rw [inv_asssPrecond_mul_matB hM hK hν hα ω]; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hmap, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hlam
  have h1 : 1 - lam ∈ spectrum ℂ ((asssIterMatrix M K ν ω α).map Complex.ofReal) := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]; intro hunit; apply hlam
    rw [show lam • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℂ) -
        (1 - (asssIterMatrix M K ν ω α).map Complex.ofReal) =
        -((1 - lam) • 1 - (asssIterMatrix M K ν ω α).map Complex.ofReal) by
      rw [sub_smul, one_smul]; abel]
    exact hunit.neg
  have hle_enn : (‖1 - lam‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r :=
    (le_of_not_gt <| mt spectrum.mem_resolventSet_of_spectralRadius_lt h1).trans hrho
  rw [ENNReal.ofReal_eq_coe_nnreal hr0, ENNReal.coe_le_coe] at hle_enn
  have hle : ‖lam - 1‖ ≤ r := by rw [norm_sub_rev]; exact_mod_cast hle_enn
  have hlt : ‖lam - 1‖ < 1 := hle.trans_lt hr1
  have habs : |lam.re - 1| ≤ ‖lam - 1‖ := by
    simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (lam - 1)
  exact ⟨hle, hlt, by linarith [(abs_lt.mp (habs.trans_lt hlt)).1]⟩

/-- **Eigenvalue clustering of `𝒫_α⁻¹ ℬ` inside `{z ∈ ℂ | ‖z - 1‖ ≤ ζ(M, α) < 1}`**. -/
theorem norm_sub_one_le_asssZeta_of_mem_spectrum [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (((asssPrecond M K ν ω α)⁻¹ * matB M K ν ω).map Complex.ofReal)) :
    ‖lam - 1‖ ≤ asssZeta M α ∧ ‖lam - 1‖ < 1 ∧ 0 < lam.re :=
  norm_sub_one_le_of_spectralRadius_le hM.posSemidef hK hν hα ω
    (asssZeta_nonneg hM.posSemidef hα) (asssZeta_lt_one hM hα)
    (spectralRadius_asssIterMatrix_le_zeta_of_posSemidef hM hK hν hα ω).1 hlam

/-- **Eigenvalue clustering of `𝒫_α⁻¹ ℬ` with product bound `γ(α) < 1`** for SPD `M, K`. -/
theorem norm_sub_one_le_asssGamma_of_mem_spectrum [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosDef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (((asssPrecond M K ν ω α)⁻¹ * matB M K ν ω).map Complex.ofReal)) :
    ‖lam - 1‖ ≤ asssGamma M K ν ω α ∧ ‖lam - 1‖ < 1 ∧ 0 < lam.re := by
  have hr0 : 0 ≤ asssGamma M K ν ω α := by
    rw [asssGamma_def]
    exact mul_nonneg (asssZeta_nonneg hM.posSemidef hα)
      (asssZeta_nonneg (hK.posSemidef.smul (etaParam_nonneg ν ω)) hα)
  exact norm_sub_one_le_of_spectralRadius_le hM.posSemidef hK.posSemidef hν hα ω hr0
    (asssGamma_lt_one hM hK hν hα ω) (spectralRadius_asssIterMatrix_le_gamma hM hK hν hα ω) hlam

/-- Similarity identity `(α I + 𝒦)(𝒫_α⁻¹ ℬ)(α I + 𝒦)⁻¹ = I - ℛ_α 𝒮_α`. -/
theorem conj_inv_asssPrecond_mul_matB {M K : Matrix I I ℝ} (hM : M.PosSemidef) (hK : K.PosSemidef)
    {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) :
    (α • 1 + matK K ν ω) * ((asssPrecond M K ν ω α)⁻¹ * matB M K ν ω) *
        (α • 1 + matK K ν ω)⁻¹ = 1 - asssR M ν ω α * asssS K ν ω α := by
  have hK_det := (α • (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) +
    matK K ν ω).isUnit_iff_isUnit_det.mp (isUnit_alpha_add_matK hK hα ν ω)
  rw [inv_asssPrecond_mul_matB hM hK hν hα ω, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ hK_det, asssIterMatrix_conj M hK ν ω hα]

/-- Restarted GMRES(`ℓ`) contraction for `(α I + 𝒦)(𝒫_α⁻¹ ℬ)(α I + 𝒦)⁻¹ = I - ℛ_α 𝒮_α`. -/
theorem norm_sub_restartedGmresIterate_asssPrecond_le [Nonempty I] {M K : Matrix I I ℝ}
    (hM : M.PosDef) (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin 4 × I)) {l : ℕ} (hl : 1 ≤ l) (k : ℕ) :
    let P_sim := (1 : Matrix (Fin 4 × I) (Fin 4 × I) ℝ) - asssR M ν ω α * asssS K ν ω α
    ‖b - P_sim.toEuclideanLin (P_sim.restartedGmresIterate b x₀ l k)‖ ≤
      (2 * Real.sqrt (asssZeta M α) / (1 + asssZeta M α)) ^ k *
        ‖b - P_sim.toEuclideanLin x₀‖ := by
  intro P_sim
  have hnorm : ‖P_sim - 1‖ ≤ asssZeta M α := by
    rw [show P_sim - 1 = -(asssR M ν ω α * asssS K ν ω α) by simp [P_sim], norm_neg]
    exact (norm_mul_le _ _).trans (by
      rw [l2_opNorm_asssR_eq hM.posSemidef hν hα ω, l2_opNorm_asssS_eq hK hν hα ω]
      exact (mul_le_mul_of_nonneg_left (asssZeta_smul_posSemidef_le_one hK hα ν ω)
        (asssZeta_nonneg hM.posSemidef hα)).trans (le_of_eq (mul_one _)))
  exact Matrix.norm_sub_restartedGmresIterate_le_of_l2_opNorm_sub_one_le
    (asssZeta_lt_one hM hα) hnorm b x₀ hl k

/-- Four-sweep exact application of the ASSS preconditioner `𝒫_α⁻¹ r`. -/
def asssPrecondApply (M K : Matrix I I ℝ) (ν ω α : ℝ) (r : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  let v := -(α • ((1 + matG ν ω) *ᵥ r)); let w := (α • 1 + matM M)⁻¹ *ᵥ v
  (α • 1 + matK K ν ω)⁻¹ *ᵥ (matG ν ω *ᵥ w)

/-- Definitional expansion of `asssPrecondApply`. -/
theorem asssPrecondApply_def (M K : Matrix I I ℝ) (ν ω α : ℝ) (r : Fin 4 × I → ℝ) :
    asssPrecondApply M K ν ω α r =
      (α • 1 + matK K ν ω)⁻¹ *ᵥ
        (matG ν ω *ᵥ ((α • 1 + matM M)⁻¹ *ᵥ (-(α • ((1 + matG ν ω) *ᵥ r))))) := rfl

/-- Exactness `asssPrecondApply = 𝒫_α⁻¹ r` and `𝒫_α (asssPrecondApply r) = r`. -/
theorem asssPrecondApply_eq_inv_mulVec {M K : Matrix I I ℝ} (hM : M.PosSemidef)
    (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α) (ω : ℝ) (r : Fin 4 × I → ℝ) :
    asssPrecondApply M K ν ω α r = (asssPrecond M K ν ω α)⁻¹ *ᵥ r ∧
      asssPrecond M K ν ω α *ᵥ asssPrecondApply M K ν ω α r = r := by
  have h1 : asssPrecondApply M K ν ω α r = (asssPrecond M K ν ω α)⁻¹ *ᵥ r := by
    rw [asssPrecondApply_def, (inv_asssPrecond_eq hM hK hν hα ω).2.2]
    simp only [mulVec_neg, mulVec_smul, neg_mulVec, smul_mulVec, ← mulVec_mulVec]
  exact ⟨h1, by rw [h1, inv_mulVec_cancel_left (inv_asssPrecond_eq hM hK hν hα ω).1]⟩

/-- Four-sweep preconditioner application using `jM` and `jK` preconditioned global CG steps. -/
def asssPrecondApplyGlobalCG (M K PM PK : Matrix I I ℝ) (ν ω α : ℝ) (jM jK : ℕ)
    (r : Fin 4 × I → ℝ) : Fin 4 × I → ℝ :=
  let v := -(α • ((1 + matG ν ω) *ᵥ r)); let w := globalCGSolve4 (α • 1 + M) PM jM v
  globalCGSolve4 (α • 1 + etaParam ν ω • K) PK jK (matG ν ω *ᵥ w)

/-- Definitional expansion of `asssPrecondApplyGlobalCG`. -/
theorem asssPrecondApplyGlobalCG_def (M K PM PK : Matrix I I ℝ) (ν ω α : ℝ) (jM jK : ℕ)
    (r : Fin 4 × I → ℝ) :
    asssPrecondApplyGlobalCG M K PM PK ν ω α jM jK r =
      globalCGSolve4 (α • 1 + etaParam ν ω • K) PK jK
        (matG ν ω *ᵥ globalCGSolve4 (α • 1 + M) PM jM (-(α • ((1 + matG ν ω) *ᵥ r)))) := rfl

/-- Exact agreement `asssPrecondApplyGlobalCG = asssPrecondApply` when `jM, jK ≥ Fintype.card I`. -/
theorem asssPrecondApplyGlobalCG_eq {M K PM PK : Matrix I I ℝ} (hM : M.PosSemidef)
    (hK : K.PosSemidef) (hPM : PM.PosDef) (hPK : PK.PosDef) {ν α : ℝ} (hα : 0 < α) (ω : ℝ)
    {jM jK : ℕ} (hjM : Fintype.card I ≤ jM) (hjK : Fintype.card I ≤ jK) (r : Fin 4 × I → ℝ) :
    asssPrecondApplyGlobalCG M K PM PK ν ω α jM jK r = asssPrecondApply M K ν ω α r := by
  have hAM : (α • (1 : Matrix I I ℝ) + M).PosDef := (PosDef.one.smul hα).add_posSemidef hM
  have hAK : (α • (1 : Matrix I I ℝ) + etaParam ν ω • K).PosDef :=
    (PosDef.one.smul hα).add_posSemidef (hK.smul (etaParam_nonneg ν ω))
  have hM' : ∀ u, globalCGSolve4 (α • 1 + M) PM jM u = (α • 1 + matM M)⁻¹ *ᵥ u := fun u ↦ by
    rw [globalCGSolve4_eq_one_kronecker_inv hAM hPM hjM u, ← alpha_add_matM_eq_one_kronecker]
  have hK' : ∀ u, globalCGSolve4 (α • 1 + etaParam ν ω • K) PK jK u =
      (α • 1 + matK K ν ω)⁻¹ *ᵥ u := fun u ↦ by
    rw [globalCGSolve4_eq_one_kronecker_inv hAK hPK hjK u, ← alpha_add_matK_eq_one_kronecker]
  rw [asssPrecondApplyGlobalCG_def, asssPrecondApply_def, hM', hK']

end PreconditionerAndGMRES

/-! ### 3. End-to-End OCP / KKT / `4 × 4` Real System Bridge to ASSS and GMRES -/

section EndToEndBridge

variable {I : Type*}

/-- Exact equivalence between the preconditioned transformed real system `ℬ x = 𝒢₁⁻¹ b̂` and the
`2 × 2` complex block linear system. -/
theorem matB_mulVec_asssRealVec_iff_complexTwoBlock [Fintype I] [DecidableEq I]
    (M K : Matrix I I ℝ) {ν : ℝ} (hν : 0 < ν) (ω : ℝ) (y_bar_d y_bar q_bar : I → ℂ) :
    matB M K ν ω *ᵥ asssRealVec y_bar q_bar = (matG1 ν ω)⁻¹ *ᵥ asssRealRhs M y_bar_d ↔
      complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar q_bar = complexTwoBlockRhs M y_bar_d := by
  rw [matB_mulVec_iff_asssRealMatrix M K hν ω, asssRealSystem_iff_complexTwoBlock]

/-- **End-to-end convergence theorem**: for SPD `M`, SPSD symmetric `K`, `ν > 0`, `α > 0`, and
`ℓ ≥ 1`, both the ASSS iteration `asssStep` and restarted GMRES(`ℓ`) on `ℬ x = 𝒢₁⁻¹ b̂` converge
to the exact unique optimal control minimizer `(y_bar, u_bar)` and Lagrange multiplier `p_bar`. -/
theorem tendsto_asssStep_to_ocpMinimizer [Fintype I] [DecidableEq I] [Nonempty I]
    {M K : Matrix I I ℝ} (hM : M.PosDef) (hK : K.PosSemidef) {ν α : ℝ} (hν : 0 < ν)
    (hα : 0 < α) (ω : ℝ) (y_bar_d : I → ℂ) (x₀ : Fin 4 × I → ℝ) {l : ℕ} (hl : 1 ≤ l) :
    let b := (matG1 ν ω)⁻¹ *ᵥ asssRealRhs M y_bar_d
    let xStar := (matB M K ν ω)⁻¹ *ᵥ b
    let y_bar : I → ℂ := fun i ↦ ⟨xStar (0, i), xStar (1, i)⟩
    let q_bar : I → ℂ := fun i ↦ ⟨xStar (2, i), xStar (3, i)⟩
    let p_bar : I → ℂ := (Real.sqrt ν : ℂ) • q_bar
    let u_bar : I → ℂ := ((ν⁻¹ : ℝ) : ℂ) • p_bar
    Tendsto (fun k ↦ (asssStep M K ν ω α b)^[k] x₀) atTop (nhds xStar) ∧
      Tendsto (fun k ↦ (matB M K ν ω).restartedGmresIterate
        (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) l k) atTop (nhds (WithLp.toLp 2 xStar)) ∧
      IsOcpMinimizer M K ν ω y_bar_d y_bar u_bar ∧
      kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d ∧
      complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar q_bar = complexTwoBlockRhs M y_bar_d ∧
      asssRealMatrix M K ν ω *ᵥ xStar = asssRealRhs M y_bar_d := by
  intro b xStar y_bar q_bar p_bar u_bar
  have hKs := hK.isHermitian.isSymm
  have hB : IsUnit (matB M K ν ω) := isUnit_matB hM hKs ν ω
  have hBx : matB M K ν ω *ᵥ xStar = b := inv_mulVec_cancel_left hB b
  have hxVec : asssRealVec y_bar q_bar = xStar := asssRealVec_surjective xStar
  have hC2 : complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar q_bar =
      complexTwoBlockRhs M y_bar_d :=
    (matB_mulVec_asssRealVec_iff_complexTwoBlock M K hν ω y_bar_d y_bar q_bar).mp
      (by rwa [hxVec])
  have hC2' : complexTwoBlockMatrix M K ν ω *ᵥ Sum.elim y_bar (((Real.sqrt ν : ℂ)⁻¹) • p_bar) =
      complexTwoBlockRhs M y_bar_d := by
    have hs0 : (Real.sqrt ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hν).ne'
    have hpq : ((Real.sqrt ν : ℂ)⁻¹) • p_bar = q_bar := by
      change ((Real.sqrt ν : ℂ)⁻¹) • (Real.sqrt ν : ℂ) • q_bar = q_bar
      rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
    rwa [hpq]
  have hKKT : kktMatrix M K ν ω *ᵥ kktVec y_bar u_bar p_bar = kktRhs M y_bar_d :=
    (kktSystem_iff_complexTwoBlock hM hν ω y_bar_d y_bar u_bar p_bar).mpr ⟨rfl, hC2'⟩
  have hOpt : IsOcpMinimizer M K ν ω y_bar_d y_bar u_bar :=
    (isMinimizer_iff_kktSystem hM hKs hν ω y_bar_d y_bar u_bar).mpr ⟨p_bar, hKKT⟩
  have hA4 : asssRealMatrix M K ν ω *ᵥ xStar = asssRealRhs M y_bar_d := by
    rw [← hxVec]; exact (asssRealSystem_iff_complexTwoBlock M K ν ω y_bar_d y_bar q_bar).mpr hC2
  have hGmr : Tendsto (fun k ↦ (matB M K ν ω).restartedGmresIterate
      (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) l k) atTop (nhds (WithLp.toLp 2 xStar)) := by
    have heuc : (matB M K ν ω)⁻¹.toEuclideanLin (WithLp.toLp 2 b) = WithLp.toLp 2 xStar := by
      change (matB M K ν ω)⁻¹.toLpLin 2 2 (WithLp.toLp 2 b) = WithLp.toLp 2 xStar
      rw [Matrix.toLpLin_apply]
    simpa [heuc] using
      tendsto_restartedGmresIterate_matB hM hKs ν ω (WithLp.toLp 2 b) (WithLp.toLp 2 x₀) hl
  exact ⟨tendsto_asssStep_iterate_of_posSemidef hM hK hν hα ω b x₀, hGmr, hOpt, hKKT, hC2, hA4⟩

end EndToEndBridge

/-! ### 4. Non-Degenerate `Fin 2` Witness Combining Inexact ASSS, Global CG, and `𝒫_α` -/

section FinTwoWitness

open scoped Matrix.Norms.L2Operator

/-- Concrete non-diagonal `Fin 2` SPD witness verifying all main theorems jointly. -/
theorem exists_asssPrecond_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![4, 1], ![1, 4] ]
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![ ![2, -1], ![-1, 2] ]
    let α := asssOptAlpha M (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
    M.PosDef ∧ K.PosDef ∧ M 0 1 ≠ 0 ∧ K 0 1 ≠ 0 ∧ 0 < α ∧
      (α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + M).l2CondNumber < M.l2CondNumber ∧
      (∀ b x : Fin 4 × Fin 2 → ℝ,
        iasssGlobalCGStep M K 1 1 α 1 1 2 2 b x = asssStep M K 1 1 α b x) ∧
      (∀ b x₀ : EuclideanSpace ℝ (Fin 4 × Fin 2),
        Tendsto (fun k ↦ (matB M K 1 1).restartedGmresIterate b x₀ 1 k) atTop
          (nhds ((matB M K 1 1)⁻¹.toEuclideanLin b))) ∧
      asssPrecond M K 1 1 α - asssRemainder M K 1 1 α = matB M K 1 1 ∧
      (asssPrecond M K 1 1 α)⁻¹ * matB M K 1 1 = 1 - asssIterMatrix M K 1 1 α ∧
      (∀ r : Fin 4 × Fin 2 → ℝ,
        asssPrecond M K 1 1 α *ᵥ asssPrecondApply M K 1 1 α r = r ∧
          asssPrecondApplyGlobalCG M K 1 1 1 1 α 2 2 r = asssPrecondApply M K 1 1 α r) ∧
      (∀ lam ∈ spectrum ℂ (((asssPrecond M K 1 1 α)⁻¹ * matB M K 1 1).map Complex.ofReal),
        ‖lam - 1‖ ≤ asssGamma M K 1 1 α ∧ ‖lam - 1‖ < 1 ∧ 0 < lam.re) := by
  intro M K α
  have hMs : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hKs : K.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hM : M.PosDef := (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hMs, fun x hx ↦ by
    have hq : star x ⬝ᵥ (M *ᵥ x) = 3 * (x 0) ^ 2 + 3 * (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp [M, star_trivial, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]; by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]⟩
  have hK : K.PosDef := (Matrix.posDef_iff_dotProduct_mulVec).mpr ⟨hKs, fun x hx ↦ by
    have hq : star x ⬝ᵥ (K *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 - x 1) ^ 2 := by
      simp [K, star_trivial, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]; by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
      nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 - x 1)]
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 0 - x 1)]⟩
  have hα : 0 < α := asssOptAlpha_pos hM
  have hlt_eig : hM.isHermitian.isSymm.minEigenvalue < hM.isHermitian.isSymm.maxEigenvalue := by
    let u₀ : Fin 2 → ℝ := ![1, -1]; let u₁ : Fin 2 → ℝ := ![1, 1]
    have hu0 : u₀ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [u₀] at this
    have hu1 : u₁ ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [u₁] at this
    have he0 : M *ᵥ u₀ = (3 : ℝ) • u₀ := by
      ext i; fin_cases i <;> simp [M, u₀, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    have he1 : M *ᵥ u₁ = (5 : ℝ) • u₁ := by
      ext i; fin_cases i <;> simp [M, u₁, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    linarith [(hM.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hu0 he0).1,
      (hM.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hu1 he1).2]
  exact ⟨hM, hK, by simp [M], by simp [K], hα, l2CondNumber_smul_one_add_lt hM hlt_eig hα,
    fun b x ↦ iasssGlobalCGStep_eq_asssStep_of_card_le hM.posSemidef hK.posSemidef PosDef.one
      PosDef.one one_pos hα 1 (by simp) (by simp) b x,
    fun b x₀ ↦ tendsto_restartedGmresIterate_matB hM hK.isHermitian.isSymm 1 1 b x₀ le_rfl,
    asssPrecond_sub_asssRemainder M K one_pos hα 1,
    inv_asssPrecond_mul_matB hM.posSemidef hK.posSemidef one_pos hα 1,
    fun r ↦ ⟨(asssPrecondApply_eq_inv_mulVec hM.posSemidef hK.posSemidef one_pos hα 1 r).2,
      asssPrecondApplyGlobalCG_eq hM.posSemidef hK.posSemidef PosDef.one PosDef.one hα 1
        (by simp) (by simp) r⟩,
    fun _ hlam ↦ norm_sub_one_le_asssGamma_of_mem_spectrum hM hK one_pos hα 1 hlam⟩

end FinTwoWitness

end PreconditionerSection

end Papers.arxiv_2011_06818
