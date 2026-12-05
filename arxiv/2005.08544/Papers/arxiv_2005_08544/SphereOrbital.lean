module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.SphereSmooth

import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Chirality, Orbital Operator, and Trautman Dirac Expression on the Round Two-Sphere

This module formalizes the spinor operators on smooth functions on the round two-sphere `S² ⊂ ℝ³`
for Section 3.3 (`L602-625`) of Walter D. van Suijlekom, *Gromov--Hausdorff convergence of state
spaces for spectral truncations* (`arXiv:2005.08544v1`):

- Pauli matrices `pauliMat`, chirality `Γ = x · σ` (`sphereChiralityMat`, `sphereChirality`),
  and orbital commutator matrix `sphereOrbitalCommMat`.
- Embedding of continuous spinors into `SphereSpinorH` (`toSpinorH`) and pointwise matrix action
  (`matMulSmooth`).
- Orbital operator `B = ∑_{j < k} σ_j σ_k ⊗ X_{jk}` (`sphereOrbitalOnSmooth`), its symmetry
  (`inner_sphereOrbitalOnSmooth_eq`), anticommutation `(B - 1) Γ = -Γ (B - 1)`
  (`sphereOrbitalOnSmooth_anticomm_chirality`), and Casimir identity
  `B² - B = -(X_{01}² + X_{02}² + X_{12}²)` (`sphereOrbitalOnSmooth_sq_sub_self`).
- Trautman's smooth Dirac expression `D_{S²} = i Γ (B - 1)` (`sphereDiracOnSmooth`), its symmetry
  (`inner_sphereDiracOnSmooth_eq`), Leibniz commutator with smooth functions
  (`sphereDiracOnSmooth_smul_func`), and the explicit eq. (7) non-symmetry counterexample for the
  unshifted expression `Γ B` (`unshiftedSphereDirac`, `unshiftedSphereDirac_not_symmetric`).
- Smooth polynomial spinor Hilbert basis `sphereDiracBasis` diagonalizing `D_{S²}` with real
  eigenvalues `±(d + 1)` (`SphereDiracIdx`, `sphereDiracEigenval`, `sphereDiracBasisSmooth`).

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.3 (`arXiv:2005.08544`):
  - Eq. (7) (`L609`): `unshiftedSphereDirac`, `unshiftedSphereDirac_not_symmetric`.
  - `[Tra92]` (`L606`): `sphereOrbitalOnSmooth`, `sphereDiracOnSmooth`,
    `sphereOrbitalOnSmooth_anticomm_chirality`, `inner_sphereDiracOnSmooth_eq`,
    `sphereDiracOnSmooth_smul_func`, `sphereDiracBasis`, `sphereDiracEigenval`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. Pauli Matrices, Chirality `Γ`, and Spinor Embeddings -/

section ChiralityAndEmbedding

/-- The three Pauli matrices `σ_0, σ_1, σ_2` from `TauCeti.pauli`. -/
def pauliMat (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli (Pi.single a 1)

theorem pauliMat_zero : pauliMat 0 = !![0, 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, TauCeti.pauli_apply]

theorem pauliMat_one : pauliMat 1 = !![0, -Complex.I; Complex.I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, TauCeti.pauli_apply]

theorem pauliMat_two : pauliMat 2 = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, TauCeti.pauli_apply]

theorem isHermitian_pauliMat (a : Fin 3) : (pauliMat a).IsHermitian :=
  TauCeti.isHermitian_pauli _

theorem pauliMat_mul_self (a : Fin 3) : pauliMat a * pauliMat a = 1 := by
  rw [pauliMat, TauCeti.pauli_mul_self]
  have hdot : (Pi.single a (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single a 1 = 1 := by
    fin_cases a <;> simp [dotProduct, Fin.sum_univ_three]
  rw [hdot, Complex.ofReal_one, one_smul]

theorem pauliMat_01 : pauliMat 0 * pauliMat 1 = Complex.I • pauliMat 2 := by
  rw [pauliMat_zero, pauliMat_one, pauliMat_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliMat_02 : pauliMat 0 * pauliMat 2 = (-Complex.I) • pauliMat 1 := by
  rw [pauliMat_zero, pauliMat_one, pauliMat_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliMat_12 : pauliMat 1 * pauliMat 2 = Complex.I • pauliMat 0 := by
  rw [pauliMat_zero, pauliMat_one, pauliMat_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The chirality matrix-valued function `Γ(x) = x · σ = ∑_a x_a σ_a` on `S²` (`L611`). -/
def sphereChiralityMat : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x ↦ TauCeti.pauli (fun a ↦ (x : SphereAmbient) a),
    continuous_matrix fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp only [TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      all_goals fun_prop⟩

theorem sphereChiralityMat_apply (x : SphereSpace) :
    sphereChiralityMat x = ∑ a : Fin 3, ((x : SphereAmbient) a : ℂ) • pauliMat a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphereChiralityMat, TauCeti.pauli_apply, Fin.sum_univ_three, pauliMat_zero, pauliMat_one,
      pauliMat_two]
  ring

theorem sphereChiralityMat_conjTranspose (x : SphereSpace) :
    (sphereChiralityMat x)ᴴ = sphereChiralityMat x :=
  TauCeti.isHermitian_pauli _

theorem sphereChiralityMat_mul_self (x : SphereSpace) :
    sphereChiralityMat x * sphereChiralityMat x = 1 := by
  change TauCeti.pauli (fun a ↦ (x : SphereAmbient) a) *
    TauCeti.pauli (fun a ↦ (x : SphereAmbient) a) = 1
  rw [TauCeti.pauli_mul_self]
  have hnorm : (fun a ↦ (x : SphereAmbient) a) ⬝ᵥ (fun a ↦ (x : SphereAmbient) a) = 1 := by
    have h1 : ‖(x : SphereAmbient)‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere x]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using h1
  rw [hnorm, Complex.ofReal_one, one_smul]

/-- The bounded chirality operator `Γ = x · σ` on `SphereSpinorH`. -/
def sphereChirality : SphereSpinorH →L[ℂ] SphereSpinorH :=
  matrixFuncSpinorOp sphereChiralityMat

theorem sphereChirality_star : star sphereChirality = sphereChirality := by
  rw [sphereChirality, matrixFuncSpinorOp_star]
  congr 1; ext x i j
  exact congrFun (congrFun (sphereChiralityMat_conjTranspose x) i) j

theorem isSelfAdjoint_sphereChirality : IsSelfAdjoint sphereChirality :=
  sphereChirality_star

theorem sphereChirality_mul_self : sphereChirality * sphereChirality = 1 := by
  rw [sphereChirality, ← matrixFuncSpinorOp_mul]
  convert matrixFuncSpinorOp_one
  ext x i j
  exact congrFun (congrFun (sphereChiralityMat_mul_self x) i) j

@[simp]
theorem sphereChirality_apply_apply (ψ : SphereSpinorH) :
    sphereChirality (sphereChirality ψ) = ψ := by
  simpa [mul_apply_eq_comp] using
    congrArg (fun T : SphereSpinorH →L[ℂ] SphereSpinorH ↦ T ψ) sphereChirality_mul_self

theorem norm_sphereChirality_apply (ψ : SphereSpinorH) :
    ‖sphereChirality ψ‖ = ‖ψ‖ := by
  have hsq : ‖sphereChirality ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 : ((‖sphereChirality ψ‖ : ℂ) ^ 2) = ⟪sphereChirality ψ, sphereChirality ψ⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sphereChirality ψ)).symm
    have h2 : ((‖ψ‖ : ℂ) ^ 2) = ⟪ψ, ψ⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ψ).symm
    have h3 : ⟪sphereChirality ψ, sphereChirality ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        sphereChirality_star, sphereChirality_apply_apply]
    have h4 : ((‖sphereChirality ψ‖ ^ 2 : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h1.trans (h3.trans h2.symm)
    exact Complex.ofReal_injective h4
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem norm_sphereChirality_comp (A : SphereSpinorH →L[ℂ] SphereSpinorH) :
    ‖sphereChirality.comp A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ψ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, norm_sphereChirality_apply]
    exact A.le_opNorm ψ
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
    rw [← norm_sphereChirality_apply (A ψ)]
    exact (sphereChirality.comp A).le_opNorm ψ

/-- The orbital commutator matrix `∑_{j < k} σ_j σ_k ⊗ X_{jk}(f)` for `f : C(S², ℂ)`. -/
def sphereOrbitalCommMat (f : C(SphereSpace, ℂ)) : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x ↦ sphereRotDeriv 0 1 f x • (pauliMat 0 * pauliMat 1) +
      sphereRotDeriv 0 2 f x • (pauliMat 0 * pauliMat 2) +
      sphereRotDeriv 1 2 f x • (pauliMat 1 * pauliMat 2),
    (((sphereRotDeriv 0 1 f).continuous.smul continuous_const).add
      ((sphereRotDeriv 0 2 f).continuous.smul continuous_const)).add
      ((sphereRotDeriv 1 2 f).continuous.smul continuous_const)⟩

@[simp]
theorem sphereOrbitalCommMat_apply (f : C(SphereSpace, ℂ)) (x : SphereSpace) :
    sphereOrbitalCommMat f x =
      sphereRotDeriv 0 1 f x • (pauliMat 0 * pauliMat 1) +
      sphereRotDeriv 0 2 f x • (pauliMat 0 * pauliMat 2) +
      sphereRotDeriv 1 2 f x • (pauliMat 1 * pauliMat 2) := by rfl

/-- Embedding of continuous spinors `Fin 2 → C(S², ℂ)` into `SphereSpinorH = ℂ² ⊗ L²(S²)`. -/
def toSpinorH : (Fin 2 → C(SphereSpace, ℂ)) →ₗ[ℂ] SphereSpinorH where
  toFun ψ := WithLp.toLp 2 fun i : Fin 2 ↦ ContinuousMap.toLp 2 sphereMeasure ℂ (ψ i)
  map_add' _ _ := PiLp.ext fun _ ↦ by simp
  map_smul' _ _ := PiLp.ext fun _ ↦ by simp

@[simp]
theorem toSpinorH_apply (ψ : Fin 2 → C(SphereSpace, ℂ)) (i : Fin 2) :
    toSpinorH ψ i = ContinuousMap.toLp 2 sphereMeasure ℂ (ψ i) := by rfl

theorem toSpinorH_injective : Function.Injective toSpinorH := by
  intro ψ φ h; funext i
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) sphereMeasure (congrArg (fun v ↦ v i) h)

theorem inner_toSpinorH (ψ φ : Fin 2 → C(SphereSpace, ℂ)) :
    ⟪toSpinorH ψ, toSpinorH φ⟫_ℂ =
      ∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) * φ i x ∂sphereMeasure := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toSpinorH_apply, toSpinorH_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℂ) (ψ i),
    ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℂ) (φ i)] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

/-- Pointwise matrix-function action on continuous spinors `Fin 2 → C(S², ℂ)`. -/
def matMulSmooth (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (ψ : Fin 2 → C(SphereSpace, ℂ)) : Fin 2 → C(SphereSpace, ℂ) :=
  fun i ↦ ⟨fun x ↦ ∑ j : Fin 2, M x i j * ψ j x, by
    simp only [Fin.sum_univ_two]
    exact (((continuous_apply (0 : Fin 2)).comp ((continuous_apply i).comp M.continuous)).mul
        (ψ 0).continuous).add
      (((continuous_apply (1 : Fin 2)).comp ((continuous_apply i).comp M.continuous)).mul
        (ψ 1).continuous)⟩

@[simp]
theorem matMulSmooth_apply (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (ψ : Fin 2 → C(SphereSpace, ℂ)) (i : Fin 2) (x : SphereSpace) :
    matMulSmooth M ψ i x = ∑ j : Fin 2, M x i j * ψ j x := by rfl

theorem toSpinorH_matMulSmooth (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (ψ : Fin 2 → C(SphereSpace, ℂ)) :
    toSpinorH (matMulSmooth M ψ) = matrixFuncSpinorOp M (toSpinorH ψ) := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℂ)
      (matMulSmooth M ψ i),
    matrixFuncSpinorOp_ae M (toSpinorH ψ),
    ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℂ) (ψ 0),
    ContinuousMap.coeFn_toLp (p := 2) (μ := sphereMeasure) (𝕜 := ℂ) (ψ 1)] with x h1 h2 h0 h1'
  rw [toSpinorH_apply, h1, h2 i, matMulSmooth_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toSpinorH_apply, h0, h1']

theorem toSpinorH_func_mul (f : C(SphereSpace, ℂ)) (ψ : Fin 2 → C(SphereSpace, ℂ)) :
    toSpinorH (fun i ↦ f * ψ i) = sphereOpMul f (toSpinorH ψ) := by
  rw [sphereOpMul_eq_matrixFuncSpinorOp, ← toSpinorH_matMulSmooth]
  congr 1; funext i; ext x
  fin_cases i <;> simp [Fin.sum_univ_two]

theorem matMulSmooth_sphereChiralityMat_zero (ψ : Fin 2 → C(SphereSpace, ℂ)) :
    matMulSmooth sphereChiralityMat ψ 0 =
      sphereCoord 2 * ψ 0 + (sphereCoord 0 - Complex.I • sphereCoord 1) * ψ 1 := by
  ext x
  simp [matMulSmooth_apply, Fin.sum_univ_two, sphereChiralityMat, TauCeti.pauli_apply, mul_comm]

theorem matMulSmooth_sphereChiralityMat_one (ψ : Fin 2 → C(SphereSpace, ℂ)) :
    matMulSmooth sphereChiralityMat ψ 1 =
      (sphereCoord 0 + Complex.I • sphereCoord 1) * ψ 0 - sphereCoord 2 * ψ 1 := by
  ext x
  simp [matMulSmooth_apply, Fin.sum_univ_two, sphereChiralityMat, TauCeti.pauli_apply]
  ring

theorem matMulSmooth_sphereChiralityMat_mem_smooth {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (i : Fin 2) :
    matMulSmooth sphereChiralityMat ψ i ∈ sphereSmoothSubmodule := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [matMulSmooth_sphereChiralityMat_zero]
    exact sphereSmoothSubmodule.add_mem
      (mul_mem_sphereSmoothSubmodule (sphereCoord_mem_sphereSmoothSubmodule 2) (hψ 0))
      (mul_mem_sphereSmoothSubmodule
        (sphereSmoothSubmodule.sub_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
          (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)))
        (hψ 1))
  · rw [matMulSmooth_sphereChiralityMat_one]
    exact sphereSmoothSubmodule.sub_mem
      (mul_mem_sphereSmoothSubmodule
        (sphereSmoothSubmodule.add_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
          (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)))
        (hψ 0))
      (mul_mem_sphereSmoothSubmodule (sphereCoord_mem_sphereSmoothSubmodule 2) (hψ 1))

end ChiralityAndEmbedding

/-! ### 2. Orbital Operator `B`, Trautman Dirac Expression, and Eq. (7) Counterexample -/

section OrbitalAndDiracOnSmooth

/-- The orbital operator `B = ∑_{j < k} σ_j σ_k ⊗ X_{jk}` on continuous spinors. -/
def sphereOrbitalOnSmooth (ψ : Fin 2 → C(SphereSpace, ℂ)) : Fin 2 → C(SphereSpace, ℂ) :=
  fun i ↦
    ∑ j : Fin 2,
      ((pauliMat 0 * pauliMat 1) i j • sphereRotDeriv 0 1 (ψ j) +
       (pauliMat 0 * pauliMat 2) i j • sphereRotDeriv 0 2 (ψ j) +
       (pauliMat 1 * pauliMat 2) i j • sphereRotDeriv 1 2 (ψ j))

theorem sphereOrbitalOnSmooth_zero_coord (ψ : Fin 2 → C(SphereSpace, ℂ)) :
    sphereOrbitalOnSmooth ψ 0 =
      Complex.I • sphereRotDeriv 0 1 (ψ 0) - sphereRotDeriv 0 2 (ψ 1) +
        Complex.I • sphereRotDeriv 1 2 (ψ 1) := by
  ext x
  simp only [sphereOrbitalOnSmooth, pauliMat_01, pauliMat_02, pauliMat_12]
  simp [Fin.sum_univ_two, pauliMat_zero, pauliMat_one, pauliMat_two]
  ring

theorem sphereOrbitalOnSmooth_one_coord (ψ : Fin 2 → C(SphereSpace, ℂ)) :
    sphereOrbitalOnSmooth ψ 1 =
      sphereRotDeriv 0 2 (ψ 0) + Complex.I • sphereRotDeriv 1 2 (ψ 0) -
        Complex.I • sphereRotDeriv 0 1 (ψ 1) := by
  ext x
  simp only [sphereOrbitalOnSmooth, pauliMat_01, pauliMat_02, pauliMat_12]
  simp [Fin.sum_univ_two, pauliMat_zero, pauliMat_one, pauliMat_two]
  ring

theorem sphereOrbitalOnSmooth_mem_smooth {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (i : Fin 2) :
    sphereOrbitalOnSmooth ψ i ∈ sphereSmoothSubmodule := by
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  refine sphereSmoothSubmodule.add_mem (sphereSmoothSubmodule.add_mem ?_ ?_) ?_
  · exact sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 0 1 (hψ j))
  · exact sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 0 2 (hψ j))
  · exact sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 1 2 (hψ j))

theorem sphereOrbitalOnSmooth_add {ψ φ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (hφ : ∀ i, φ i ∈ sphereSmoothSubmodule) :
    sphereOrbitalOnSmooth (ψ + φ) = sphereOrbitalOnSmooth ψ + sphereOrbitalOnSmooth φ := by
  funext i; ext x
  simp only [sphereOrbitalOnSmooth, Pi.add_apply, sphereRotDeriv_add _ _ (hψ _) (hφ _),
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

theorem sphereOrbitalOnSmooth_smul (c : ℂ) {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) :
    sphereOrbitalOnSmooth (c • ψ) = c • sphereOrbitalOnSmooth ψ := by
  funext i; ext x
  simp only [sphereOrbitalOnSmooth, Pi.smul_apply, sphereRotDeriv_smul _ _ c (hψ _),
    ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, Fin.sum_univ_two]
  ring

/-- Symmetry of the orbital operator `B` on smooth spinors. -/
theorem inner_sphereOrbitalOnSmooth_eq {ψ φ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (hφ : ∀ i, φ i ∈ sphereSmoothSubmodule) :
    ⟪toSpinorH (sphereOrbitalOnSmooth ψ), toSpinorH φ⟫_ℂ =
      ⟪toSpinorH ψ, toSpinorH (sphereOrbitalOnSmooth φ)⟫_ℂ := by
  have hterm (a b : Fin 3) (c : Fin 2 → Fin 2 → ℂ)
      (hskew : ∀ i j, starRingEnd ℂ (c i j) = -(c j i)) :
      ∑ i : Fin 2, ∫ x, starRingEnd ℂ (∑ j : Fin 2, c i j *
          sphereRotDeriv a b (ψ j) x) * φ i x ∂sphereMeasure =
      ∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) *
          (∑ j : Fin 2, c i j * sphereRotDeriv a b (φ j) x) ∂sphereMeasure := by
    have hL :
        ∑ i : Fin 2, ∫ x, starRingEnd ℂ (∑ j : Fin 2, c i j *
            sphereRotDeriv a b (ψ j) x) * φ i x ∂sphereMeasure =
        ∑ i : Fin 2, ∑ j : Fin 2, starRingEnd ℂ (c i j) *
            ∫ x, sphereRotDeriv a b (star (ψ j)) x * φ i x ∂sphereMeasure := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfn : (fun x : SphereSpace ↦
            starRingEnd ℂ (∑ j : Fin 2, c i j * sphereRotDeriv a b (ψ j) x) * φ i x) =
          fun x ↦ ∑ j : Fin 2, starRingEnd ℂ (c i j) *
            (sphereRotDeriv a b (star (ψ j)) x * φ i x) := by
        funext x
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, mul_assoc, sphereRotDeriv_star a b (hψ j), ContinuousMap.star_apply]
        rfl
      rw [hfn, integral_finsetSum
        (f := fun j x ↦ starRingEnd ℂ (c i j) * (sphereRotDeriv a b (star (ψ j)) x * φ i x))
        Finset.univ fun j _ ↦
        (continuous_const.mul ((sphereRotDeriv a b (star (ψ j))).continuous.mul
          (φ i).continuous)).integrable_of_hasCompactSupport (.of_compactSpace _)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hR :
        ∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) *
            (∑ j : Fin 2, c i j * sphereRotDeriv a b (φ j) x) ∂sphereMeasure =
        ∑ i : Fin 2, ∑ j : Fin 2, c i j *
            ∫ x, starRingEnd ℂ (ψ i x) * sphereRotDeriv a b (φ j) x ∂sphereMeasure := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfn : (fun x : SphereSpace ↦
            starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, c i j * sphereRotDeriv a b (φ j) x)) =
          fun x ↦ ∑ j : Fin 2, c i j *
            (starRingEnd ℂ (ψ i x) * sphereRotDeriv a b (φ j) x) := by
        funext x; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfn, integral_finsetSum
        (f := fun j x ↦ c i j * (starRingEnd ℂ (ψ i x) * sphereRotDeriv a b (φ j) x))
        Finset.univ fun j _ ↦
        (continuous_const.mul ((Complex.continuous_conj.comp (ψ i).continuous).mul
          (sphereRotDeriv a b (φ j)).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _)]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sphereRotDeriv_mul a b (star_mem_sphereSmoothSubmodule (hψ j)) (hφ i)]
    have hstar_fn : (fun x : SphereSpace ↦ star (ψ j) x * sphereRotDeriv a b (φ i) x) =
        fun x ↦ starRingEnd ℂ (ψ j x) * sphereRotDeriv a b (φ i) x := rfl
    rw [hskew i j, hstar_fn]; ring
  set M01 : Fin 2 → Fin 2 → ℂ := fun i j ↦ (pauliMat 0 * pauliMat 1) i j
  set M02 : Fin 2 → Fin 2 → ℂ := fun i j ↦ (pauliMat 0 * pauliMat 2) i j
  set M12 : Fin 2 → Fin 2 → ℂ := fun i j ↦ (pauliMat 1 * pauliMat 2) i j
  have hskew01 : ∀ i j, starRingEnd ℂ (M01 i j) = -(M01 j i) := fun i j ↦ by
    have h : (pauliMat 0 * pauliMat 1)ᴴ = -(pauliMat 0 * pauliMat 1) := by
      rw [pauliMat_01, Matrix.conjTranspose_smul, (isHermitian_pauliMat 2).eq]; simp
    simpa [M01, Matrix.conjTranspose_apply] using congrFun (congrFun h j) i
  have hskew02 : ∀ i j, starRingEnd ℂ (M02 i j) = -(M02 j i) := fun i j ↦ by
    have h : (pauliMat 0 * pauliMat 2)ᴴ = -(pauliMat 0 * pauliMat 2) := by
      rw [pauliMat_02, Matrix.conjTranspose_smul, (isHermitian_pauliMat 1).eq]; simp
    simpa [M02, Matrix.conjTranspose_apply] using congrFun (congrFun h j) i
  have hskew12 : ∀ i j, starRingEnd ℂ (M12 i j) = -(M12 j i) := fun i j ↦ by
    have h : (pauliMat 1 * pauliMat 2)ᴴ = -(pauliMat 1 * pauliMat 2) := by
      rw [pauliMat_12, Matrix.conjTranspose_smul, (isHermitian_pauliMat 0).eq]; simp
    simpa [M12, Matrix.conjTranspose_apply] using congrFun (congrFun h j) i
  rw [inner_toSpinorH, inner_toSpinorH]
  have hsplitL :
      ∑ i : Fin 2, ∫ x, starRingEnd ℂ (sphereOrbitalOnSmooth ψ i x) * φ i x ∂sphereMeasure =
      (∑ i : Fin 2, ∫ x, starRingEnd ℂ (∑ j : Fin 2, M01 i j *
          sphereRotDeriv 0 1 (ψ j) x) * φ i x ∂sphereMeasure) +
      (∑ i : Fin 2, ∫ x, starRingEnd ℂ (∑ j : Fin 2, M02 i j *
          sphereRotDeriv 0 2 (ψ j) x) * φ i x ∂sphereMeasure) +
      (∑ i : Fin 2, ∫ x, starRingEnd ℂ (∑ j : Fin 2, M12 i j *
          sphereRotDeriv 1 2 (ψ j) x) * φ i x ∂sphereMeasure) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let f01 : SphereSpace → ℂ := fun x ↦
      starRingEnd ℂ (∑ j : Fin 2, M01 i j * sphereRotDeriv 0 1 (ψ j) x) * φ i x
    let f02 : SphereSpace → ℂ := fun x ↦
      starRingEnd ℂ (∑ j : Fin 2, M02 i j * sphereRotDeriv 0 2 (ψ j) x) * φ i x
    let f12 : SphereSpace → ℂ := fun x ↦
      starRingEnd ℂ (∑ j : Fin 2, M12 i j * sphereRotDeriv 1 2 (ψ j) x) * φ i x
    have hf01 : Integrable f01 sphereMeasure :=
      Continuous.integrable_of_hasCompactSupport
        (by dsimp [f01]; simp only [Fin.sum_univ_two]; fun_prop) (.of_compactSpace _)
    have hf02 : Integrable f02 sphereMeasure :=
      Continuous.integrable_of_hasCompactSupport
        (by dsimp [f02]; simp only [Fin.sum_univ_two]; fun_prop) (.of_compactSpace _)
    have hf12 : Integrable f12 sphereMeasure :=
      Continuous.integrable_of_hasCompactSupport
        (by dsimp [f12]; simp only [Fin.sum_univ_two]; fun_prop) (.of_compactSpace _)
    change ∫ x, starRingEnd ℂ (sphereOrbitalOnSmooth ψ i x) * φ i x ∂sphereMeasure =
      (∫ x, f01 x ∂sphereMeasure) + (∫ x, f02 x ∂sphereMeasure) + (∫ x, f12 x ∂sphereMeasure)
    rw [← integral_add hf01 hf02,
      ← integral_add (f := fun x ↦ f01 x + f02 x) (hf01.add hf02) hf12]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f01, f02, f12, M01, M02, M12, sphereOrbitalOnSmooth]
    simp only [Fin.sum_univ_two, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      map_add]
    ring
  have hsplitR :
      ∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) * sphereOrbitalOnSmooth φ i x ∂sphereMeasure =
      (∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, M01 i j *
          sphereRotDeriv 0 1 (φ j) x) ∂sphereMeasure) +
      (∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, M02 i j *
          sphereRotDeriv 0 2 (φ j) x) ∂sphereMeasure) +
      (∑ i : Fin 2, ∫ x, starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, M12 i j *
          sphereRotDeriv 1 2 (φ j) x) ∂sphereMeasure) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let g01 : SphereSpace → ℂ := fun x ↦
      starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, M01 i j * sphereRotDeriv 0 1 (φ j) x)
    let g02 : SphereSpace → ℂ := fun x ↦
      starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, M02 i j * sphereRotDeriv 0 2 (φ j) x)
    let g12 : SphereSpace → ℂ := fun x ↦
      starRingEnd ℂ (ψ i x) * (∑ j : Fin 2, M12 i j * sphereRotDeriv 1 2 (φ j) x)
    have hg01 : Integrable g01 sphereMeasure :=
      Continuous.integrable_of_hasCompactSupport
        (by dsimp [g01]; simp only [Fin.sum_univ_two]; fun_prop) (.of_compactSpace _)
    have hg02 : Integrable g02 sphereMeasure :=
      Continuous.integrable_of_hasCompactSupport
        (by dsimp [g02]; simp only [Fin.sum_univ_two]; fun_prop) (.of_compactSpace _)
    have hg12 : Integrable g12 sphereMeasure :=
      Continuous.integrable_of_hasCompactSupport
        (by dsimp [g12]; simp only [Fin.sum_univ_two]; fun_prop) (.of_compactSpace _)
    change ∫ x, starRingEnd ℂ (ψ i x) * sphereOrbitalOnSmooth φ i x ∂sphereMeasure =
      (∫ x, g01 x ∂sphereMeasure) + (∫ x, g02 x ∂sphereMeasure) + (∫ x, g12 x ∂sphereMeasure)
    rw [← integral_add hg01 hg02,
      ← integral_add (f := fun x ↦ g01 x + g02 x) (hg01.add hg02) hg12]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [g01, g02, g12, M01, M02, M12, sphereOrbitalOnSmooth]
    simp only [Fin.sum_univ_two, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring
  rw [hsplitL, hsplitR, hterm 0 1 M01 hskew01, hterm 0 2 M02 hskew02, hterm 1 2 M12 hskew12]

/-- Anticommutation relation `B(Γ ψ) + Γ(B ψ) = 2 Γ ψ`, i.e., `(B - 1) Γ = -Γ (B - 1)`. -/
theorem sphereOrbitalOnSmooth_anticomm_chirality {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) :
    sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat ψ) +
      matMulSmooth sphereChiralityMat (sphereOrbitalOnSmooth ψ) =
      (2 : ℂ) • matMulSmooth sphereChiralityMat ψ := by
  have hΓ0 := matMulSmooth_sphereChiralityMat_zero ψ
  have hΓ1 := matMulSmooth_sphereChiralityMat_one ψ
  have hd (a b : Fin 3) :
      sphereRotDeriv a b (matMulSmooth sphereChiralityMat ψ 0) =
        sphereRotDeriv a b (sphereCoord 2) * ψ 0 + sphereCoord 2 * sphereRotDeriv a b (ψ 0) +
        (sphereRotDeriv a b (sphereCoord 0) - Complex.I • sphereRotDeriv a b (sphereCoord 1)) *
          ψ 1 + (sphereCoord 0 - Complex.I • sphereCoord 1) * sphereRotDeriv a b (ψ 1) := by
    have hs1 : sphereCoord 0 - Complex.I • sphereCoord 1 ∈ sphereSmoothSubmodule :=
      sphereSmoothSubmodule.sub_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
        (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1))
    rw [hΓ0, sphereRotDeriv_add a b
        (mul_mem_sphereSmoothSubmodule (sphereCoord_mem_sphereSmoothSubmodule 2) (hψ 0))
        (mul_mem_sphereSmoothSubmodule hs1 (hψ 1)),
      sphereRotDeriv_mul a b (sphereCoord_mem_sphereSmoothSubmodule 2) (hψ 0),
      sphereRotDeriv_mul a b hs1 (hψ 1),
      sphereRotDeriv_sub a b (sphereCoord_mem_sphereSmoothSubmodule 0)
        (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)),
      sphereRotDeriv_smul a b Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)]
    ext x; simp; ring
  have hd' (a b : Fin 3) :
      sphereRotDeriv a b (matMulSmooth sphereChiralityMat ψ 1) =
        (sphereRotDeriv a b (sphereCoord 0) + Complex.I • sphereRotDeriv a b (sphereCoord 1)) *
          ψ 0 + (sphereCoord 0 + Complex.I • sphereCoord 1) * sphereRotDeriv a b (ψ 0) -
        (sphereRotDeriv a b (sphereCoord 2) * ψ 1 + sphereCoord 2 * sphereRotDeriv a b (ψ 1)) := by
    have hs2 : sphereCoord 0 + Complex.I • sphereCoord 1 ∈ sphereSmoothSubmodule :=
      sphereSmoothSubmodule.add_mem (sphereCoord_mem_sphereSmoothSubmodule 0)
        (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1))
    rw [hΓ1, sphereRotDeriv_sub a b
        (mul_mem_sphereSmoothSubmodule hs2 (hψ 0))
        (mul_mem_sphereSmoothSubmodule (sphereCoord_mem_sphereSmoothSubmodule 2) (hψ 1)),
      sphereRotDeriv_mul a b hs2 (hψ 0),
      sphereRotDeriv_mul a b (sphereCoord_mem_sphereSmoothSubmodule 2) (hψ 1),
      sphereRotDeriv_add a b (sphereCoord_mem_sphereSmoothSubmodule 0)
        (sphereSmoothSubmodule.smul_mem Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)),
      sphereRotDeriv_smul a b Complex.I (sphereCoord_mem_sphereSmoothSubmodule 1)]
    ext x; simp; ring
  funext i; ext x
  have hlin0 := sphereRotDeriv_linear_relation (hψ 0) x
  have hlin1 := sphereRotDeriv_linear_relation (hψ 1) x
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      sphereOrbitalOnSmooth_zero_coord, hd, hd', hd',
      matMulSmooth_sphereChiralityMat_zero (sphereOrbitalOnSmooth ψ),
      sphereOrbitalOnSmooth_zero_coord, sphereOrbitalOnSmooth_one_coord, hΓ0]
    simp only [sphereRotDeriv_coord, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply, smul_eq_mul,
      sphereCoord_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) (2 * Complex.I) * hlin0
  · rw [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      sphereOrbitalOnSmooth_one_coord, hd, hd, hd',
      matMulSmooth_sphereChiralityMat_one (sphereOrbitalOnSmooth ψ),
      sphereOrbitalOnSmooth_zero_coord, sphereOrbitalOnSmooth_one_coord, hΓ1]
    simp only [sphereRotDeriv_coord, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply, smul_eq_mul,
      sphereCoord_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) (2 * Complex.I) * hlin1

/-- Casimir relation for the orbital operator `B`:
`B² ψ - B ψ = -(X_{01}² + X_{02}² + X_{12}²) ψ` on smooth spinors. -/
theorem sphereOrbitalOnSmooth_sq_sub_self {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (i : Fin 2) :
    sphereOrbitalOnSmooth (sphereOrbitalOnSmooth ψ) i - sphereOrbitalOnSmooth ψ i =
      -(sphereRotDeriv 0 1 (sphereRotDeriv 0 1 (ψ i)) +
        sphereRotDeriv 0 2 (sphereRotDeriv 0 2 (ψ i)) +
        sphereRotDeriv 1 2 (sphereRotDeriv 1 2 (ψ i))) := by
  have hB0 := sphereOrbitalOnSmooth_zero_coord ψ
  have hB1 := sphereOrbitalOnSmooth_one_coord ψ
  have hd0 (a b : Fin 3) : sphereRotDeriv a b (sphereOrbitalOnSmooth ψ 0) =
      Complex.I • sphereRotDeriv a b (sphereRotDeriv 0 1 (ψ 0)) -
        sphereRotDeriv a b (sphereRotDeriv 0 2 (ψ 1)) +
        Complex.I • sphereRotDeriv a b (sphereRotDeriv 1 2 (ψ 1)) := by
    rw [hB0,
      sphereRotDeriv_add a b
        (sphereSmoothSubmodule.sub_mem
          (sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 0 1 (hψ 0)))
          (sphereRotDeriv_mem_sphereSmoothSubmodule 0 2 (hψ 1)))
        (sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 1 2 (hψ 1))),
      sphereRotDeriv_sub a b
        (sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 0 1 (hψ 0)))
        (sphereRotDeriv_mem_sphereSmoothSubmodule 0 2 (hψ 1)),
      sphereRotDeriv_smul a b Complex.I (sphereRotDeriv_mem_sphereSmoothSubmodule 0 1 (hψ 0)),
      sphereRotDeriv_smul a b Complex.I (sphereRotDeriv_mem_sphereSmoothSubmodule 1 2 (hψ 1))]
  have hd1 (a b : Fin 3) : sphereRotDeriv a b (sphereOrbitalOnSmooth ψ 1) =
      sphereRotDeriv a b (sphereRotDeriv 0 2 (ψ 0)) +
        Complex.I • sphereRotDeriv a b (sphereRotDeriv 1 2 (ψ 0)) -
        Complex.I • sphereRotDeriv a b (sphereRotDeriv 0 1 (ψ 1)) := by
    rw [hB1,
      sphereRotDeriv_sub a b
        (sphereSmoothSubmodule.add_mem
          (sphereRotDeriv_mem_sphereSmoothSubmodule 0 2 (hψ 0))
          (sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 1 2 (hψ 0))))
        (sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 0 1 (hψ 1))),
      sphereRotDeriv_add a b
        (sphereRotDeriv_mem_sphereSmoothSubmodule 0 2 (hψ 0))
        (sphereSmoothSubmodule.smul_mem _ (sphereRotDeriv_mem_sphereSmoothSubmodule 1 2 (hψ 0))),
      sphereRotDeriv_smul a b Complex.I (sphereRotDeriv_mem_sphereSmoothSubmodule 1 2 (hψ 0)),
      sphereRotDeriv_smul a b Complex.I (sphereRotDeriv_mem_sphereSmoothSubmodule 0 1 (hψ 1))]
  have hc01_02 (j : Fin 2) :
      sphereRotDeriv 0 1 (sphereRotDeriv 0 2 (ψ j)) -
        sphereRotDeriv 0 2 (sphereRotDeriv 0 1 (ψ j)) = -sphereRotDeriv 1 2 (ψ j) := by
    simpa using sphereRotDeriv_comm 0 1 0 2 (hψ j)
  have hc01_12 (j : Fin 2) :
      sphereRotDeriv 0 1 (sphereRotDeriv 1 2 (ψ j)) -
        sphereRotDeriv 1 2 (sphereRotDeriv 0 1 (ψ j)) = sphereRotDeriv 0 2 (ψ j) := by
    simpa using sphereRotDeriv_comm 0 1 1 2 (hψ j)
  have hc02_12 (j : Fin 2) :
      sphereRotDeriv 0 2 (sphereRotDeriv 1 2 (ψ j)) -
        sphereRotDeriv 1 2 (sphereRotDeriv 0 2 (ψ j)) = -sphereRotDeriv 0 1 (ψ j) := by
    simpa using sphereRotDeriv_comm 0 2 1 2 (hψ j)
  ext x
  have e01_02 (j : Fin 2) := congrArg (fun g : C(SphereSpace, ℂ) ↦ g x) (hc01_02 j)
  have e01_12 (j : Fin 2) := congrArg (fun g : C(SphereSpace, ℂ) ↦ g x) (hc01_12 j)
  have e02_12 (j : Fin 2) := congrArg (fun g : C(SphereSpace, ℂ) ↦ g x) (hc02_12 j)
  simp only [ContinuousMap.sub_apply, ContinuousMap.neg_apply] at e01_02 e01_12 e02_12
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · rw [ContinuousMap.sub_apply, sphereOrbitalOnSmooth_zero_coord, hd0, hd1, hd1, hB0]
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.neg_apply, smul_eq_mul]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      (-Complex.I) * e02_12 0 - Complex.I * e01_02 1 - e01_12 1
  · rw [ContinuousMap.sub_apply, sphereOrbitalOnSmooth_one_coord, hd0, hd0, hd1, hB1]
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      ContinuousMap.neg_apply, smul_eq_mul]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring))
      Complex.I * e02_12 1 - Complex.I * e01_02 0 + e01_12 0

/-- The unshifted Dirac expression `Γ B` printed in eq. (7) (`L609`). -/
def unshiftedSphereDirac (ψ : Fin 2 → C(SphereSpace, ℂ)) : Fin 2 → C(SphereSpace, ℂ) :=
  matMulSmooth sphereChiralityMat (sphereOrbitalOnSmooth ψ)

/-- Trautman's smooth Dirac expression `D_{S²} = i Γ (B - 1)` (`[Tra92]`, `L606`). -/
def sphereDiracOnSmooth (ψ : Fin 2 → C(SphereSpace, ℂ)) : Fin 2 → C(SphereSpace, ℂ) :=
  fun i ↦ Complex.I • matMulSmooth sphereChiralityMat (fun j ↦ sphereOrbitalOnSmooth ψ j - ψ j) i

theorem sphereDiracOnSmooth_mem_smooth {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (i : Fin 2) :
    sphereDiracOnSmooth ψ i ∈ sphereSmoothSubmodule :=
  sphereSmoothSubmodule.smul_mem Complex.I
    (matMulSmooth_sphereChiralityMat_mem_smooth
      (fun j ↦ sphereSmoothSubmodule.sub_mem (sphereOrbitalOnSmooth_mem_smooth hψ j) (hψ j)) i)

/-- Symmetry of Trautman's Dirac expression `D_{S²} = i Γ (B - 1)` on smooth spinors. -/
theorem inner_sphereDiracOnSmooth_eq {ψ φ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (hφ : ∀ i, φ i ∈ sphereSmoothSubmodule) :
    ⟪toSpinorH (sphereDiracOnSmooth ψ), toSpinorH φ⟫_ℂ =
      ⟪toSpinorH ψ, toSpinorH (sphereDiracOnSmooth φ)⟫_ℂ := by
  have hD (η : Fin 2 → C(SphereSpace, ℂ)) :
      toSpinorH (sphereDiracOnSmooth η) =
        Complex.I • sphereChirality (toSpinorH (sphereOrbitalOnSmooth η) - toSpinorH η) := by
    have h1 : sphereDiracOnSmooth η =
        Complex.I • matMulSmooth sphereChiralityMat (sphereOrbitalOnSmooth η - η) := rfl
    rw [h1, map_smul, toSpinorH_matMulSmooth, map_sub]; rfl
  have hanti :
      toSpinorH (sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat φ)) -
        toSpinorH (matMulSmooth sphereChiralityMat φ) =
      -(sphereChirality (toSpinorH (sphereOrbitalOnSmooth φ) - toSpinorH φ)) := by
    have h := congrArg toSpinorH (sphereOrbitalOnSmooth_anticomm_chirality hφ)
    rw [map_add, map_smul, toSpinorH_matMulSmooth, toSpinorH_matMulSmooth] at h
    change toSpinorH (sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat φ)) +
      sphereChirality (toSpinorH (sphereOrbitalOnSmooth φ)) =
      (2 : ℂ) • sphereChirality (toSpinorH φ) at h
    rw [toSpinorH_matMulSmooth, map_sub]
    change toSpinorH (sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat φ)) -
      sphereChirality (toSpinorH φ) =
      -(sphereChirality (toSpinorH (sphereOrbitalOnSmooth φ)) - sphereChirality (toSpinorH φ))
    have hsub := congrArg (· - sphereChirality (toSpinorH (sphereOrbitalOnSmooth φ)) -
      sphereChirality (toSpinorH φ)) h
    have h2 : (2 : ℂ) • sphereChirality (toSpinorH φ) =
        sphereChirality (toSpinorH φ) + sphereChirality (toSpinorH φ) := two_smul ℂ _
    rw [h2] at hsub
    abel_nf at hsub ⊢
    exact hsub
  have hΓφ : sphereChirality (toSpinorH φ) = toSpinorH (matMulSmooth sphereChiralityMat φ) :=
    (toSpinorH_matMulSmooth sphereChiralityMat φ).symm
  rw [hD ψ, hD φ, inner_smul_left, inner_smul_right,
    ← ContinuousLinearMap.adjoint_inner_right sphereChirality,
    ← ContinuousLinearMap.star_eq_adjoint, sphereChirality_star,
    hΓφ, inner_sub_left,
    inner_sphereOrbitalOnSmooth_eq hψ (matMulSmooth_sphereChiralityMat_mem_smooth hφ),
    ← inner_sub_right, hanti, inner_neg_right]
  simp; ring

/-- Leibniz commutator formula for `sphereDiracOnSmooth` with `f ∈ C^∞(S², ℂ)`. -/
theorem sphereDiracOnSmooth_smul_func {f : C(SphereSpace, ℂ)} (hf : f ∈ sphereSmoothSubmodule)
    {ψ : Fin 2 → C(SphereSpace, ℂ)} (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) :
    toSpinorH (sphereDiracOnSmooth (fun i ↦ f * ψ i)) =
      sphereOpMul f (toSpinorH (sphereDiracOnSmooth ψ)) +
        Complex.I • sphereChirality
          (matrixFuncSpinorOp (sphereOrbitalCommMat f) (toSpinorH ψ)) := by
  have hB : sphereOrbitalOnSmooth (fun i ↦ f * ψ i) - (fun i ↦ f * ψ i) =
      (fun i ↦ f * (sphereOrbitalOnSmooth ψ - ψ) i) +
        matMulSmooth (sphereOrbitalCommMat f) ψ := by
    funext i; ext x
    simp only [Pi.sub_apply, Pi.add_apply, sphereOrbitalOnSmooth, matMulSmooth_apply,
      sphereOrbitalCommMat_apply, sphereRotDeriv_mul _ _ hf (hψ _), ContinuousMap.sub_apply,
      ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hD (η : Fin 2 → C(SphereSpace, ℂ)) :
      toSpinorH (sphereDiracOnSmooth η) =
        Complex.I • sphereChirality (toSpinorH (sphereOrbitalOnSmooth η - η)) := by
    have h1 : sphereDiracOnSmooth η =
        Complex.I • matMulSmooth sphereChiralityMat (sphereOrbitalOnSmooth η - η) := rfl
    rw [h1, map_smul, toSpinorH_matMulSmooth]; rfl
  have hcomm : sphereChirality (sphereOpMul f (toSpinorH (sphereOrbitalOnSmooth ψ - ψ))) =
      sphereOpMul f (sphereChirality (toSpinorH (sphereOrbitalOnSmooth ψ - ψ))) := by
    rw [sphereChirality, sphereOpMul_eq_matrixFuncSpinorOp, ← mul_apply_eq_comp,
      ← mul_apply_eq_comp, ← matrixFuncSpinorOp_mul, ← matrixFuncSpinorOp_mul]
    congr 2; ext x i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hD, hB, map_add, toSpinorH_func_mul, toSpinorH_matMulSmooth, map_add, hcomm, smul_add,
    ← map_smul, hD]

/-- **Eq. (7) non-symmetry counterexample (`L609`)**: the unshifted expression `Γ B` fails to be
symmetric on smooth polynomial spinors `ψ = (1, 0)` and `φ = Γ ψ = (x_2, x_0 + i x_1)`. -/
theorem unshiftedSphereDirac_not_symmetric :
    ∃ ψ φ : Fin 2 → C(SphereSpace, ℂ),
      (∀ i, ψ i ∈ sphereSmoothSubmodule) ∧ (∀ i, φ i ∈ sphereSmoothSubmodule) ∧
      ⟪toSpinorH (unshiftedSphereDirac ψ), toSpinorH φ⟫_ℂ ≠
        ⟪toSpinorH ψ, toSpinorH (unshiftedSphereDirac φ)⟫_ℂ := by
  let ψ : Fin 2 → C(SphereSpace, ℂ) := ![1, 0]
  let φ : Fin 2 → C(SphereSpace, ℂ) := matMulSmooth sphereChiralityMat ψ
  have hψ_sm : ∀ i, ψ i ∈ sphereSmoothSubmodule := fun i ↦ by
    fin_cases i
    · exact one_mem_sphereSmoothSubmodule
    · exact sphereSmoothSubmodule.zero_mem
  have hφ_sm : ∀ i, φ i ∈ sphereSmoothSubmodule :=
    matMulSmooth_sphereChiralityMat_mem_smooth hψ_sm
  have hBψ : sphereOrbitalOnSmooth ψ = 0 := by
    funext i; ext x
    simp [sphereOrbitalOnSmooth, Fin.sum_univ_two, ψ, sphereRotDeriv_one, sphereRotDeriv_zero]
  have hDψ : unshiftedSphereDirac ψ = 0 := by
    funext i; ext x; simp [unshiftedSphereDirac, matMulSmooth_apply, hBψ]
  have hLHS : ⟪toSpinorH (unshiftedSphereDirac ψ), toSpinorH φ⟫_ℂ = 0 := by
    rw [hDψ, map_zero, inner_zero_left]
  have hBφ : sphereOrbitalOnSmooth φ = (2 : ℂ) • φ := by
    have h := sphereOrbitalOnSmooth_anticomm_chirality hψ_sm
    have hzero : matMulSmooth sphereChiralityMat (sphereOrbitalOnSmooth ψ) = 0 := hDψ
    simpa [φ, hzero] using h
  have hDφ : toSpinorH (unshiftedSphereDirac φ) = (2 : ℂ) • toSpinorH ψ := by
    rw [unshiftedSphereDirac, hBφ, toSpinorH_matMulSmooth, map_smul]
    change sphereChirality ((2 : ℂ) • toSpinorH (matMulSmooth sphereChiralityMat ψ)) = _
    rw [map_smul, toSpinorH_matMulSmooth]
    change (2 : ℂ) • sphereChirality (sphereChirality (toSpinorH ψ)) = _
    rw [sphereChirality_apply_apply]
  have hRHS : ⟪toSpinorH ψ, toSpinorH (unshiftedSphereDirac φ)⟫_ℂ = 2 := by
    rw [hDφ, inner_smul_right, inner_toSpinorH, Fin.sum_univ_two]
    simp [ψ, MeasureTheory.integral_const, MeasureTheory.measureReal_def]
  refine ⟨ψ, φ, hψ_sm, hφ_sm, ?_⟩
  rw [hLHS, hRHS]
  norm_num

end OrbitalAndDiracOnSmooth

/-! ### 3. Harmonic Spinor Subspaces and Diagonalization of Trautman's `D_{S²}` -/

section DiracDiagonalization

private def harmScalarSmooth (d : ℕ) : Submodule ℂ C(SphereSpace, ℂ) where
  carrier := { f | ∃ p q : MvPolynomial (Fin 3) ℝ,
    p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d ∧
    q ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d ∧
    f = complexifySphereC (MvPolynomial.sphereEval p) +
      Complex.I • complexifySphereC (MvPolynomial.sphereEval q) }
  add_mem' := by
    rintro f g ⟨p₁, q₁, hp₁, hq₁, rfl⟩ ⟨p₂, q₂, hp₂, hq₂, rfl⟩
    let H := MvPolynomial.harmonicSubmodule (Fin 3) ℝ d
    refine ⟨p₁ + p₂, q₁ + q₂, H.add_mem hp₁ hp₂, H.add_mem hq₁ hq₂, ?_⟩
    simp only [map_add, smul_add]; abel
  zero_mem' := ⟨0, 0, (MvPolynomial.harmonicSubmodule _ _ d).zero_mem,
    (MvPolynomial.harmonicSubmodule _ _ d).zero_mem, by simp⟩
  smul_mem' := by
    rintro c f ⟨p, q, hp, hq, rfl⟩
    let H := MvPolynomial.harmonicSubmodule (Fin 3) ℝ d
    refine ⟨(c.re : ℝ) • p - (c.im : ℝ) • q, (c.im : ℝ) • p + (c.re : ℝ) • q,
      H.sub_mem (H.smul_mem c.re hp) (H.smul_mem c.im hq),
      H.add_mem (H.smul_mem c.im hp) (H.smul_mem c.re hq), ?_⟩
    ext x
    simp only [ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul, map_sub, map_add,
      map_smul, complexifySphereC_apply, MvPolynomial.sphereEval_apply, Complex.real_smul]
    apply Complex.ext
    · simp
    · simp; ring

private def harmSpinorSmooth (d : ℕ) : Submodule ℂ (Fin 2 → C(SphereSpace, ℂ)) where
  carrier := { ψ | ∀ i : Fin 2, ψ i ∈ harmScalarSmooth d }
  add_mem' hψ hφ i := (harmScalarSmooth d).add_mem (hψ i) (hφ i)
  zero_mem' _ := (harmScalarSmooth d).zero_mem
  smul_mem' c _ hψ i := (harmScalarSmooth d).smul_mem c (hψ i)

private lemma harmSpinorSmooth_mem_smooth {d : ℕ} {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ψ ∈ harmSpinorSmooth d) (i : Fin 2) : ψ i ∈ sphereSmoothSubmodule := by
  obtain ⟨p, q, _, _, h1⟩ := hψ i
  rw [h1]
  exact sphereSmoothSubmodule.add_mem (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule p)
    (sphereSmoothSubmodule.smul_mem Complex.I
      (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q))

private lemma sphereRotDeriv_mem_harmScalarSmooth (a b : Fin 3) {d : ℕ}
    {f : C(SphereSpace, ℂ)} (hf : f ∈ harmScalarSmooth d) :
    sphereRotDeriv a b f ∈ harmScalarSmooth d := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hf
  refine ⟨mvPolyRotDeriv a b p, mvPolyRotDeriv a b q,
    mvPolyRotDeriv_mem_harmonicSubmodule a b hp, mvPolyRotDeriv_mem_harmonicSubmodule a b hq, ?_⟩
  rw [sphereRotDeriv_add a b (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule p)
      (sphereSmoothSubmodule.smul_mem Complex.I
        (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q)),
    sphereRotDeriv_smul a b Complex.I (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q),
    sphereRotDeriv_complexifySphereC_sphereEval, sphereRotDeriv_complexifySphereC_sphereEval]

private lemma sphereOrbitalOnSmooth_mem_harmSpinorSmooth {d : ℕ}
    {ψ : Fin 2 → C(SphereSpace, ℂ)} (hψ : ψ ∈ harmSpinorSmooth d) :
    sphereOrbitalOnSmooth ψ ∈ harmSpinorSmooth d := fun i ↦ by
  have hrot (a b : Fin 3) (j : Fin 2) := sphereRotDeriv_mem_harmScalarSmooth a b (hψ j)
  change ∑ j : Fin 2, _ ∈ harmScalarSmooth d
  exact (harmScalarSmooth d).sum_mem fun j _ ↦ (harmScalarSmooth d).add_mem
    ((harmScalarSmooth d).add_mem ((harmScalarSmooth d).smul_mem _ (hrot 0 1 j))
      ((harmScalarSmooth d).smul_mem _ (hrot 0 2 j)))
    ((harmScalarSmooth d).smul_mem _ (hrot 1 2 j))

private lemma sphereOrbitalOnSmooth_sq_sub_self_of_mem_harmSpinorSmooth {d : ℕ}
    {ψ : Fin 2 → C(SphereSpace, ℂ)} (hψ : ψ ∈ harmSpinorSmooth d) :
    sphereOrbitalOnSmooth (sphereOrbitalOnSmooth ψ) - sphereOrbitalOnSmooth ψ =
      ((d * (d + 1) : ℕ) : ℂ) • ψ := by
  funext i
  rw [Pi.sub_apply, Pi.smul_apply,
    sphereOrbitalOnSmooth_sq_sub_self (harmSpinorSmooth_mem_smooth hψ) i]
  obtain ⟨p, q, hp, hq, h1⟩ := hψ i
  set P := complexifySphereC (MvPolynomial.sphereEval p)
  set Q := complexifySphereC (MvPolynomial.sphereEval q)
  have hP := complexifySphereC_sphereEval_mem_sphereSmoothSubmodule p
  have hQ := complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q
  have hcas (r : MvPolynomial (Fin 3) ℝ) (hr : r ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d) :
      -(sphereRotDeriv 0 1 (sphereRotDeriv 0 1 (complexifySphereC (MvPolynomial.sphereEval r))) +
        sphereRotDeriv 0 2 (sphereRotDeriv 0 2 (complexifySphereC (MvPolynomial.sphereEval r))) +
        sphereRotDeriv 1 2 (sphereRotDeriv 1 2 (complexifySphereC (MvPolynomial.sphereEval r)))) =
        ((d * (d + 1) : ℕ) : ℂ) • complexifySphereC (MvPolynomial.sphereEval r) := by
    simp_rw [sphereRotDeriv_complexifySphereC_sphereEval]
    have hmap := congrArg (fun u ↦ complexifySphereC (MvPolynomial.sphereEval u))
      (mvPolyRotDeriv_casimir_of_mem_harmonicSubmodule hr)
    simpa only [map_neg, map_add, map_nsmul, Nat.cast_smul_eq_nsmul] using hmap
  have hlin (a b : Fin 3) : sphereRotDeriv a b (sphereRotDeriv a b (ψ i)) =
      sphereRotDeriv a b (sphereRotDeriv a b P) +
      Complex.I • sphereRotDeriv a b (sphereRotDeriv a b Q) := by
    rw [h1, sphereRotDeriv_add a b hP (sphereSmoothSubmodule.smul_mem Complex.I hQ),
      sphereRotDeriv_smul a b Complex.I hQ,
      sphereRotDeriv_add a b (sphereRotDeriv_mem_sphereSmoothSubmodule a b hP)
        (sphereSmoothSubmodule.smul_mem Complex.I
          (sphereRotDeriv_mem_sphereSmoothSubmodule a b hQ)),
      sphereRotDeriv_smul a b Complex.I (sphereRotDeriv_mem_sphereSmoothSubmodule a b hQ)]
  rw [hlin 0 1, hlin 0 2, hlin 1 2]
  have hsplit : -(sphereRotDeriv 0 1 (sphereRotDeriv 0 1 P) +
        Complex.I • sphereRotDeriv 0 1 (sphereRotDeriv 0 1 Q) +
      (sphereRotDeriv 0 2 (sphereRotDeriv 0 2 P) +
        Complex.I • sphereRotDeriv 0 2 (sphereRotDeriv 0 2 Q)) +
      (sphereRotDeriv 1 2 (sphereRotDeriv 1 2 P) +
        Complex.I • sphereRotDeriv 1 2 (sphereRotDeriv 1 2 Q))) =
      -(sphereRotDeriv 0 1 (sphereRotDeriv 0 1 P) + sphereRotDeriv 0 2 (sphereRotDeriv 0 2 P) +
        sphereRotDeriv 1 2 (sphereRotDeriv 1 2 P)) +
      Complex.I • (-(sphereRotDeriv 0 1 (sphereRotDeriv 0 1 Q) +
        sphereRotDeriv 0 2 (sphereRotDeriv 0 2 Q) +
        sphereRotDeriv 1 2 (sphereRotDeriv 1 2 Q))) := by ext x; simp; ring
  rw [hsplit, hcas p hp, hcas q hq, h1, smul_add, smul_comm]

private def harmSpinorL2 (d : ℕ) : Submodule ℂ SphereSpinorH :=
  (harmSpinorSmooth d).map toSpinorH

private lemma finiteDimensional_harmSpinorL2 (d : ℕ) : FiniteDimensional ℂ (harmSpinorL2 d) := by
  let H := MvPolynomial.harmonicSubmodule (Fin 3) ℝ d
  have : FiniteDimensional ℝ H := inferInstance
  let Φ : (Fin 2 → H × H) →ₗ[ℝ] harmSpinorL2 d :=
    { toFun := fun pq ↦
        ⟨toSpinorH fun i ↦ complexifySphereC (MvPolynomial.sphereEval (pq i).1.1) +
            Complex.I • complexifySphereC (MvPolynomial.sphereEval (pq i).2.1),
          ⟨_, fun i ↦ ⟨(pq i).1.1, (pq i).2.1, (pq i).1.2, (pq i).2.2, rfl⟩, rfl⟩⟩
      map_add' := fun a b ↦ by
        apply Subtype.ext; rw [Submodule.coe_add, ← map_add]
        dsimp only; congr 1; funext i; ext x; simp [map_add]; ring
      map_smul' := fun r a ↦ by
        apply Subtype.ext; rw [Submodule.coe_smul_of_tower]
        change toSpinorH _ = (r : ℂ) • toSpinorH _
        rw [← map_smul]; congr 1; funext i; ext x; simp [Complex.real_smul]; ring }
  have hsurj : Function.Surjective Φ := by
    rintro ⟨v, ψ, hψ, rfl⟩
    have hψ' : ∀ i : Fin 2, ∃ p q : MvPolynomial (Fin 3) ℝ,
        p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d ∧
        q ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ d ∧
        ψ i = complexifySphereC (MvPolynomial.sphereEval p) +
          Complex.I • complexifySphereC (MvPolynomial.sphereEval q) := hψ
    choose p q hp hq heq using hψ'
    exact ⟨fun i ↦ (⟨p i, hp i⟩, ⟨q i, hq i⟩),
      Subtype.ext (congrArg toSpinorH (funext fun i ↦ (heq i).symm))⟩
  have : Module.Finite ℝ (harmSpinorL2 d) := Module.Finite.of_surjective Φ hsurj
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (harmSpinorL2 d)

private lemma casimir_eigenval_ne {d d' : ℕ} (hdd' : d ≠ d') :
    ((d * (d + 1) : ℕ) : ℂ) ≠ ((d' * (d' + 1) : ℕ) : ℂ) := by
  intro heq
  have hnat : d * (d + 1) = d' * (d' + 1) := Nat.cast_injective heq
  rcases lt_or_gt_of_ne hdd' with hlt | hgt
  · exact (Nat.mul_lt_mul_of_lt_of_le' hlt (by omega) (by omega)).ne hnat
  · exact (Nat.mul_lt_mul_of_lt_of_le' hgt (by omega) (by omega)).ne' hnat

private lemma inner_casimir_eq {ψ φ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ : ∀ i, ψ i ∈ sphereSmoothSubmodule) (hφ : ∀ i, φ i ∈ sphereSmoothSubmodule) :
    ⟪toSpinorH (sphereOrbitalOnSmooth (sphereOrbitalOnSmooth ψ) - sphereOrbitalOnSmooth ψ),
        toSpinorH φ⟫_ℂ =
      ⟪toSpinorH ψ, toSpinorH (sphereOrbitalOnSmooth (sphereOrbitalOnSmooth φ) -
        sphereOrbitalOnSmooth φ)⟫_ℂ := by
  rw [map_sub, map_sub, inner_sub_left, inner_sub_right,
    inner_sphereOrbitalOnSmooth_eq (sphereOrbitalOnSmooth_mem_smooth hψ) hφ,
    inner_sphereOrbitalOnSmooth_eq hψ (sphereOrbitalOnSmooth_mem_smooth hφ),
    inner_sphereOrbitalOnSmooth_eq hψ hφ]

private lemma inner_harmSpinorL2_eq_zero {d d' : ℕ} (hdd' : d ≠ d')
    {u v : SphereSpinorH} (hu : u ∈ harmSpinorL2 d) (hv : v ∈ harmSpinorL2 d') :
    ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨ψ, hψ, rfl⟩ := hu; obtain ⟨φ, hφ, rfl⟩ := hv
  have hsymm := inner_casimir_eq (harmSpinorSmooth_mem_smooth hψ) (harmSpinorSmooth_mem_smooth hφ)
  rw [sphereOrbitalOnSmooth_sq_sub_self_of_mem_harmSpinorSmooth hψ,
    sphereOrbitalOnSmooth_sq_sub_self_of_mem_harmSpinorSmooth hφ,
    map_smul, map_smul, inner_smul_left, inner_smul_right] at hsymm
  simp only [map_natCast] at hsymm
  have hmul : (((d * (d + 1) : ℕ) : ℂ) - ((d' * (d' + 1) : ℕ) : ℂ)) *
      ⟪toSpinorH ψ, toSpinorH φ⟫_ℂ = 0 := by linear_combination hsymm
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (casimir_eigenval_ne hdd'))

private lemma norm_toLp_le_norm (g : C(SphereSpace, ℂ)) :
    ‖ContinuousMap.toLp 2 sphereMeasure ℂ g‖ ≤ ‖g‖ := by
  have hsq : ‖ContinuousMap.toLp 2 sphereMeasure ℂ g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have hnorm : ‖ContinuousMap.toLp 2 sphereMeasure ℂ g‖ ^ 2 =
        ∫ x, ‖g x‖ ^ 2 ∂sphereMeasure := by
      have hre : ‖ContinuousMap.toLp 2 sphereMeasure ℂ g‖ ^ 2 =
          (⟪ContinuousMap.toLp 2 sphereMeasure ℂ g,
            ContinuousMap.toLp 2 sphereMeasure ℂ g⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      have heq : (fun x ↦ ⟪((ContinuousMap.toLp 2 sphereMeasure ℂ g : SphereL2) :
            SphereSpace → ℂ) x,
          ((ContinuousMap.toLp 2 sphereMeasure ℂ g : SphereL2) : SphereSpace → ℂ) x⟫_ℂ) =
          fun x ↦ ((‖((ContinuousMap.toLp 2 sphereMeasure ℂ g : SphereL2) :
            SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
        funext x; rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [hre, L2.inner_def, heq, integral_complex_ofReal, Complex.ofReal_re]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp sphereMeasure (p := 2) (𝕜 := ℂ) g] with x hx
      rw [hx]
    rw [hnorm]
    calc ∫ x, ‖g x‖ ^ 2 ∂sphereMeasure
      _ ≤ ∫ _ : SphereSpace, ‖g‖ ^ 2 ∂sphereMeasure :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
          (Eventually.of_forall fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (g.norm_coe_le_norm x) 2)
      _ = ‖g‖ ^ 2 := by simp [MeasureTheory.integral_const, MeasureTheory.measureReal_def]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma orthogonal_iSup_harmSpinorL2_eq_bot : (⨆ d : ℕ, harmSpinorL2 d)ᗮ = ⊥ := by
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure, eq_top_iff]
  rintro ψ -
  change ψ ∈ closure (((⨆ d : ℕ, harmSpinorL2 d : Submodule ℂ SphereSpinorH) : Set SphereSpinorH))
  rw [Metric.mem_closure_iff]; intro ε hε
  have hcomp (i : Fin 2) : ∃ f : C(SphereSpace, ℂ),
      ‖ψ i - ContinuousMap.toLp 2 sphereMeasure ℂ f‖ < ε / 4 := by
    obtain ⟨g, ⟨f, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp
      ((ContinuousMap.toLp_denseRange (α := SphereSpace) (E := ℂ) (p := 2) (μ := sphereMeasure)
        (𝕜 := ℂ) ENNReal.ofNat_ne_top) (ψ i)) (ε / 4) (by positivity)
    exact ⟨f, by rwa [dist_eq_norm] at hg⟩
  choose f hf_dist using hcomp
  have happrox (i : Fin 2) : ∃ η ∈ ⨆ d : ℕ, harmSpinorSmooth d, ‖f i - η i‖ < ε / 4 := by
    let fRe : C(SphereSpace, ℝ) := ⟨fun x ↦ (f i x).re, Complex.continuous_re.comp (f i).continuous⟩
    let fIm : C(SphereSpace, ℝ) := ⟨fun x ↦ (f i x).im, Complex.continuous_im.comp (f i).continuous⟩
    have hmem_cl (g : C(SphereSpace, ℝ)) :
        g ∈ closure ((⨆ d : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d :
          Submodule ℝ _) : Set C(SphereSpace, ℝ)) := by
      rw [← Submodule.topologicalClosure_coe,
        MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule (σ := Fin 3)]; trivial
    obtain ⟨gRe, hgRe, hdRe⟩ := Metric.mem_closure_iff.mp (hmem_cl fRe) (ε / 8) (by positivity)
    obtain ⟨gIm, hgIm, hdIm⟩ := Metric.mem_closure_iff.mp (hmem_cl fIm) (ε / 8) (by positivity)
    have htoSpinor (g : C(SphereSpace, ℝ))
        (hg : g ∈ ⨆ d : ℕ, MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d) :
        (fun j : Fin 2 ↦ if j = i then complexifySphereC g else 0) ∈
          ⨆ d : ℕ, harmSpinorSmooth d := by
      refine Submodule.iSup_induction
        (p := fun d ↦ MvPolynomial.sphericalHarmonicSubmodule (Fin 3) d)
        (motive := fun g ↦ (fun j : Fin 2 ↦ if j = i then complexifySphereC g else 0) ∈
          ⨆ d : ℕ, harmSpinorSmooth d) hg ?_ ?_ ?_
      · intro d g' hg'
        obtain ⟨p, hp, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hg'
        refine Submodule.mem_iSup_of_mem d fun j ↦ ?_
        by_cases hji : j = i
        · subst hji; exact ⟨p, 0, hp, (MvPolynomial.harmonicSubmodule _ _ d).zero_mem, by simp⟩
        · exact ⟨0, 0, (MvPolynomial.harmonicSubmodule _ _ d).zero_mem,
            (MvPolynomial.harmonicSubmodule _ _ d).zero_mem, by simp [hji]⟩
      · convert (⨆ d : ℕ, harmSpinorSmooth d).zero_mem using 1; funext j; simp
      · intro x y hx hy
        convert (⨆ d : ℕ, harmSpinorSmooth d).add_mem hx hy using 1
        funext j; by_cases hji : j = i <;> simp [hji, map_add]
    let η : Fin 2 → C(SphereSpace, ℂ) :=
      (fun j ↦ if j = i then complexifySphereC gRe else 0) +
      Complex.I • (fun j ↦ if j = i then complexifySphereC gIm else 0)
    refine ⟨η, (⨆ d : ℕ, harmSpinorSmooth d).add_mem (htoSpinor gRe hgRe)
        ((⨆ d : ℕ, harmSpinorSmooth d).smul_mem Complex.I (htoSpinor gIm hgIm)), ?_⟩
    rw [ContinuousMap.norm_lt_iff _ (by positivity)]; intro x
    have hdecomp : f i x - η i x =
        ((fRe x - gRe x : ℝ) : ℂ) + Complex.I * ((fIm x - gIm x : ℝ) : ℂ) := by
      dsimp [η, fRe, fIm]; apply Complex.ext <;> simp
    rw [ContinuousMap.sub_apply, hdecomp]
    calc ‖((fRe x - gRe x : ℝ) : ℂ) + Complex.I * ((fIm x - gIm x : ℝ) : ℂ)‖
      _ ≤ ‖((fRe x - gRe x : ℝ) : ℂ)‖ + ‖Complex.I * ((fIm x - gIm x : ℝ) : ℂ)‖ :=
        norm_add_le _ _
      _ = ‖fRe x - gRe x‖ + ‖fIm x - gIm x‖ := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      _ ≤ ‖fRe - gRe‖ + ‖fIm - gIm‖ := add_le_add
        ((fRe - gRe).norm_coe_le_norm x) ((fIm - gIm).norm_coe_le_norm x)
      _ < ε / 8 + ε / 8 := add_lt_add (by rwa [dist_eq_norm] at hdRe)
        (by rwa [dist_eq_norm] at hdIm)
      _ = ε / 4 := by ring
  choose η hη_mem hη_dist using happrox
  have hη_proj (i : Fin 2) : (fun j : Fin 2 ↦ if j = i then η i i else 0) ∈
      ⨆ d : ℕ, harmSpinorSmooth d := by
    refine Submodule.iSup_induction (p := harmSpinorSmooth)
      (motive := fun ξ ↦ (fun j : Fin 2 ↦ if j = i then ξ i else 0) ∈
        ⨆ d : ℕ, harmSpinorSmooth d) (hη_mem i) ?_ ?_ ?_
    · intro d ξ hξ
      refine Submodule.mem_iSup_of_mem d fun j ↦ ?_
      by_cases hji : j = i
      · subst hji; simpa using hξ j
      · exact ⟨0, 0, (MvPolynomial.harmonicSubmodule _ _ d).zero_mem,
          (MvPolynomial.harmonicSubmodule _ _ d).zero_mem, by simp [hji]⟩
    · convert (⨆ d : ℕ, harmSpinorSmooth d).zero_mem using 1; funext j; simp
    · intro x y hx hy
      convert (⨆ d : ℕ, harmSpinorSmooth d).add_mem hx hy using 1
      funext j; by_cases hji : j = i <;> simp [hji]
  let ξ : Fin 2 → C(SphereSpace, ℂ) :=
    (fun j ↦ if j = 0 then η 0 0 else 0) + (fun j ↦ if j = 1 then η 1 1 else 0)
  have htoSpinor_mem : toSpinorH ξ ∈ ⨆ d : ℕ, harmSpinorL2 d := by
    rw [show (⨆ d : ℕ, harmSpinorL2 d) = (⨆ d : ℕ, harmSpinorSmooth d).map toSpinorH by
      simp only [harmSpinorL2, Submodule.map_iSup]]
    exact Submodule.mem_map_of_mem ((⨆ d : ℕ, harmSpinorSmooth d).add_mem (hη_proj 0) (hη_proj 1))
  refine ⟨toSpinorH ξ, htoSpinor_mem, ?_⟩
  have hcoord (i : Fin 2) : ‖ψ i - toSpinorH ξ i‖ < ε / 2 := by
    have hξi : ξ i = η i i := by fin_cases i <;> simp [ξ]
    have hLp : ‖ContinuousMap.toLp 2 sphereMeasure ℂ (f i) -
        ContinuousMap.toLp 2 sphereMeasure ℂ (η i i)‖ ≤ ‖f i - η i i‖ := by
      rw [← map_sub]; exact norm_toLp_le_norm (f i - η i i)
    calc ‖ψ i - toSpinorH ξ i‖
      _ = ‖(ψ i - ContinuousMap.toLp 2 sphereMeasure ℂ (f i)) +
          (ContinuousMap.toLp 2 sphereMeasure ℂ (f i) -
            ContinuousMap.toLp 2 sphereMeasure ℂ (η i i))‖ := by rw [toSpinorH_apply, hξi]; abel_nf
      _ ≤ ‖ψ i - ContinuousMap.toLp 2 sphereMeasure ℂ (f i)‖ +
          ‖ContinuousMap.toLp 2 sphereMeasure ℂ (f i) -
            ContinuousMap.toLp 2 sphereMeasure ℂ (η i i)‖ := norm_add_le _ _
      _ < ε / 4 + ε / 4 := add_lt_add (hf_dist i) (hLp.trans_lt (hη_dist i))
      _ = ε / 2 := by ring
  rw [dist_eq_norm]
  have hsq : ‖ψ - toSpinorH ξ‖ ^ 2 < ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply]
    have h0 := pow_lt_pow_left₀ (hcoord 0) (norm_nonneg _) (by norm_num : 2 ≠ 0)
    have h1 := pow_lt_pow_left₀ (hcoord 1) (norm_nonneg _) (by norm_num : 2 ≠ 0)
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hsq

private def negEigSpinor (d : ℕ) : Submodule ℂ SphereSpinorH where
  carrier := { v | ∃ ψ ∈ harmSpinorSmooth d,
    sphereOrbitalOnSmooth ψ = (-(d : ℂ)) • ψ ∧ toSpinorH ψ = v }
  add_mem' := by
    rintro _ _ ⟨ψ, hψ, hBψ, rfl⟩ ⟨φ, hφ, hBφ, rfl⟩
    refine ⟨ψ + φ, (harmSpinorSmooth d).add_mem hψ hφ, ?_, map_add _ _ _⟩
    rw [sphereOrbitalOnSmooth_add (harmSpinorSmooth_mem_smooth hψ)
      (harmSpinorSmooth_mem_smooth hφ), hBψ, hBφ, smul_add]
  zero_mem' := ⟨0, (harmSpinorSmooth d).zero_mem, by
    funext i; ext x; simp [sphereOrbitalOnSmooth, sphereRotDeriv_zero], map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨ψ, hψ, hBψ, rfl⟩
    refine ⟨c • ψ, (harmSpinorSmooth d).smul_mem c hψ, ?_, map_smul _ _ _⟩
    rw [sphereOrbitalOnSmooth_smul c (harmSpinorSmooth_mem_smooth hψ), hBψ, smul_comm]

private lemma negEigSpinor_le_harmSpinorL2 (d : ℕ) : negEigSpinor d ≤ harmSpinorL2 d := by
  rintro _ ⟨ψ, hψ, _, rfl⟩; exact ⟨ψ, hψ, rfl⟩

private instance instFiniteDimensionalNegEigSpinor (d : ℕ) :
    FiniteDimensional ℂ (negEigSpinor d) := by
  have := finiteDimensional_harmSpinorL2 d
  exact Submodule.finiteDimensional_of_le (negEigSpinor_le_harmSpinorL2 d)

/-- Dimension of the `-d`-eigenspace of `B` inside `ℂ² ⊗ H_d`. -/
def negEigSpinorDim (d : ℕ) : ℕ :=
  Module.finrank ℂ (negEigSpinor d)

/-- Index type for the smooth polynomial Dirac eigenbasis of `SphereSpinorH`:
`(d, m, s)` indexes the `±(d + 1)`-eigenvectors built from `V_d⁻ ⊆ ℂ² ⊗ H_d`. -/
abbrev SphereDiracIdx : Type :=
  Σ d : ℕ, Fin (negEigSpinorDim d) × Bool

/-- Real eigenvalue `±(d + 1)` of `D_{S²}` at index `idx = ⟨d, m, s⟩`. -/
def sphereDiracEigenval (idx : SphereDiracIdx) : ℝ :=
  if idx.2.2 then ((idx.1 + 1 : ℕ) : ℝ) else -((idx.1 + 1 : ℕ) : ℝ)

@[simp]
theorem abs_sphereDiracEigenval (idx : SphereDiracIdx) :
    |sphereDiracEigenval idx| = ((idx.1 + 1 : ℕ) : ℝ) := by
  have hnn : (0 : ℝ) ≤ ((idx.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [sphereDiracEigenval]
  cases idx.2.2
  · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_nonneg hnn]
  · simp only [↓reduceIte, abs_of_nonneg hnn]

private lemma negEigBasis_smooth (d : ℕ) (m : Fin (negEigSpinorDim d)) :
    ∃ ψ ∈ harmSpinorSmooth d,
      sphereOrbitalOnSmooth ψ = (-(d : ℂ)) • ψ ∧
      toSpinorH ψ = (stdOrthonormalBasis ℂ (negEigSpinor d) m : SphereSpinorH) :=
  (stdOrthonormalBasis ℂ (negEigSpinor d) m).2

/-- Smooth polynomial representative of the `(d, m, s)` Dirac basis spinor. -/
def sphereDiracBasisSmooth (idx : SphereDiracIdx) : Fin 2 → C(SphereSpace, ℂ) :=
  let e := (negEigBasis_smooth idx.1 idx.2.1).choose
  let sgn : ℂ := if idx.2.2 then -Complex.I else Complex.I
  ((Real.sqrt 2 : ℂ)⁻¹) • (e + sgn • matMulSmooth sphereChiralityMat e)

theorem sphereDiracBasisSmooth_mem_smooth (idx : SphereDiracIdx) (i : Fin 2) :
    sphereDiracBasisSmooth idx i ∈ sphereSmoothSubmodule := by
  have he := harmSpinorSmooth_mem_smooth (negEigBasis_smooth idx.1 idx.2.1).choose_spec.1
  exact sphereSmoothSubmodule.smul_mem _
    (sphereSmoothSubmodule.add_mem (he i)
      (sphereSmoothSubmodule.smul_mem _ (matMulSmooth_sphereChiralityMat_mem_smooth he i)))

private lemma sphereOrbitalOnSmooth_chirality_of_eig {ψ : Fin 2 → C(SphereSpace, ℂ)}
    (hψ_sm : ∀ i, ψ i ∈ sphereSmoothSubmodule) {μ : ℂ}
    (hBψ : sphereOrbitalOnSmooth ψ = μ • ψ) :
    sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat ψ) =
      (2 - μ) • matMulSmooth sphereChiralityMat ψ := by
  have hanti := sphereOrbitalOnSmooth_anticomm_chirality hψ_sm
  have hΓB : matMulSmooth sphereChiralityMat (sphereOrbitalOnSmooth ψ) =
      μ • matMulSmooth sphereChiralityMat ψ := by
    rw [hBψ]; funext i; ext x
    simp only [matMulSmooth_apply, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
      Fin.sum_univ_two]
    ring
  rw [hΓB] at hanti
  funext i; ext x
  have hx := congrArg (fun ξ : Fin 2 → C(SphereSpace, ℂ) ↦ ξ i x) hanti
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul] at hx ⊢
  linear_combination hx

theorem sphereDiracOnSmooth_sphereDiracBasisSmooth (idx : SphereDiracIdx) :
    sphereDiracOnSmooth (sphereDiracBasisSmooth idx) =
      (sphereDiracEigenval idx : ℂ) • sphereDiracBasisSmooth idx := by
  set e := (negEigBasis_smooth idx.1 idx.2.1).choose
  have he_sm : ∀ i, e i ∈ sphereSmoothSubmodule :=
    harmSpinorSmooth_mem_smooth (negEigBasis_smooth idx.1 idx.2.1).choose_spec.1
  have hBe : sphereOrbitalOnSmooth e = (-(idx.1 : ℂ)) • e :=
    (negEigBasis_smooth idx.1 idx.2.1).choose_spec.2.1
  have hBΓe : sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat e) =
      ((idx.1 : ℂ) + 2) • matMulSmooth sphereChiralityMat e := by
    simpa [sub_neg_eq_add, add_comm] using sphereOrbitalOnSmooth_chirality_of_eig he_sm hBe
  set sgn : ℂ := if idx.2.2 then -Complex.I else Complex.I
  set c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hBsum : sphereOrbitalOnSmooth (sphereDiracBasisSmooth idx) =
      c • ((-(idx.1 : ℂ)) • e +
        (sgn * ((idx.1 : ℂ) + 2)) • matMulSmooth sphereChiralityMat e) := by
    have hsm1 : ∀ i, (e + sgn • matMulSmooth sphereChiralityMat e) i ∈ sphereSmoothSubmodule :=
      fun i ↦ sphereSmoothSubmodule.add_mem (he_sm i)
        (sphereSmoothSubmodule.smul_mem sgn (matMulSmooth_sphereChiralityMat_mem_smooth he_sm i))
    have hsm2 : ∀ i, (sgn • matMulSmooth sphereChiralityMat e) i ∈ sphereSmoothSubmodule :=
      fun i ↦ sphereSmoothSubmodule.smul_mem sgn
        (matMulSmooth_sphereChiralityMat_mem_smooth he_sm i)
    change sphereOrbitalOnSmooth (c • (e + sgn • matMulSmooth sphereChiralityMat e)) = _
    rw [sphereOrbitalOnSmooth_smul c hsm1, sphereOrbitalOnSmooth_add he_sm hsm2,
      sphereOrbitalOnSmooth_smul sgn (matMulSmooth_sphereChiralityMat_mem_smooth he_sm),
      hBe, hBΓe, smul_smul]
  have hΓlin (a b : ℂ) :
      matMulSmooth sphereChiralityMat (a • e + b • matMulSmooth sphereChiralityMat e) =
        b • e + a • matMulSmooth sphereChiralityMat e := by
    apply toSpinorH_injective
    rw [toSpinorH_matMulSmooth, map_add, map_smul, map_smul, toSpinorH_matMulSmooth,
      map_add, map_smul, map_smul, map_add, map_smul, map_smul, toSpinorH_matMulSmooth]
    change a • sphereChirality (toSpinorH e) +
      b • sphereChirality (sphereChirality (toSpinorH e)) =
      b • toSpinorH e + a • sphereChirality (toSpinorH e)
    rw [sphereChirality_apply_apply]; abel
  have hsub : (fun j ↦ sphereOrbitalOnSmooth (sphereDiracBasisSmooth idx) j -
        sphereDiracBasisSmooth idx j) =
      (c * (-((idx.1 : ℂ) + 1))) • e +
        (c * sgn * ((idx.1 : ℂ) + 1)) • matMulSmooth sphereChiralityMat e := by
    funext j; ext x
    have h1 := congrArg (fun ξ : Fin 2 → C(SphereSpace, ℂ) ↦ ξ j x) hBsum
    change sphereOrbitalOnSmooth (sphereDiracBasisSmooth idx) j x -
      (c • (e + sgn • matMulSmooth sphereChiralityMat e)) j x = _
    rw [h1]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul]
    ring
  funext i; ext x
  rw [sphereDiracOnSmooth, hsub, hΓlin]
  change (Complex.I • ((c * sgn * ((idx.1 : ℂ) + 1)) • e +
    (c * (-((idx.1 : ℂ) + 1))) • matMulSmooth sphereChiralityMat e)) i x =
    ((sphereDiracEigenval idx : ℂ) • (c • (e + sgn • matMulSmooth sphereChiralityMat e))) i x
  simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, sphereDiracEigenval, sgn]
  cases idx.2.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    (push_cast; ring_nf; simp only [Complex.I_sq]; ring)

private lemma inner_negEig_chirality_eq_zero {d d' : ℕ}
    {u v : SphereSpinorH} (hu : u ∈ negEigSpinor d) (hv : v ∈ negEigSpinor d') :
    ⟪u, sphereChirality v⟫_ℂ = 0 := by
  obtain ⟨ψ, hψ, hBψ, rfl⟩ := hu; obtain ⟨φ, hφ, hBφ, rfl⟩ := hv
  have hψ_sm := harmSpinorSmooth_mem_smooth hψ
  have hφ_sm := harmSpinorSmooth_mem_smooth hφ
  have hBΓφ : sphereOrbitalOnSmooth (matMulSmooth sphereChiralityMat φ) =
      ((d' : ℂ) + 2) • matMulSmooth sphereChiralityMat φ := by
    simpa [sub_neg_eq_add, add_comm] using sphereOrbitalOnSmooth_chirality_of_eig hφ_sm hBφ
  have hsymm := inner_sphereOrbitalOnSmooth_eq hψ_sm
    (matMulSmooth_sphereChiralityMat_mem_smooth hφ_sm)
  rw [hBψ, hBΓφ, map_smul, map_smul, inner_smul_left, inner_smul_right, toSpinorH_matMulSmooth]
    at hsymm
  change starRingEnd ℂ (-(d : ℂ)) * ⟪toSpinorH ψ, sphereChirality (toSpinorH φ)⟫_ℂ =
    ((d' : ℂ) + 2) * ⟪toSpinorH ψ, sphereChirality (toSpinorH φ)⟫_ℂ at hsymm
  simp only [map_neg, map_natCast] at hsymm
  have hne : (-(d : ℂ) - ((d' : ℂ) + 2)) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.add_re,
      Complex.re_ofNat, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) d']
  have hmul : (-(d : ℂ) - ((d' : ℂ) + 2)) *
      ⟪toSpinorH ψ, sphereChirality (toSpinorH φ)⟫_ℂ = 0 := by linear_combination hsymm
  exact (mul_eq_zero.mp hmul).resolve_left hne

private lemma toSpinorH_sphereDiracBasisSmooth (idx : SphereDiracIdx) :
    toSpinorH (sphereDiracBasisSmooth idx) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        ((stdOrthonormalBasis ℂ (negEigSpinor idx.1) idx.2.1 : SphereSpinorH) +
          (if idx.2.2 then -Complex.I else Complex.I) •
            sphereChirality
              (stdOrthonormalBasis ℂ (negEigSpinor idx.1) idx.2.1 : SphereSpinorH)) := by
  dsimp only [sphereDiracBasisSmooth]
  rw [map_smul, map_add, map_smul, toSpinorH_matMulSmooth,
    (negEigBasis_smooth idx.1 idx.2.1).choose_spec.2.2]
  rfl

private lemma orthonormal_sphereDiracBasis :
    Orthonormal ℂ (fun idx : SphereDiracIdx ↦ toSpinorH (sphereDiracBasisSmooth idx)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨di, mi, si⟩ ⟨dj, mj, sj⟩
  rw [toSpinorH_sphereDiracBasisSmooth, toSpinorH_sphereDiracBasisSmooth]
  set u : SphereSpinorH := (stdOrthonormalBasis ℂ (negEigSpinor di) mi : SphereSpinorH)
  set v : SphereSpinorH := (stdOrthonormalBasis ℂ (negEigSpinor dj) mj : SphereSpinorH)
  have hu : u ∈ negEigSpinor di := (stdOrthonormalBasis ℂ (negEigSpinor di) mi).2
  have hv : v ∈ negEigSpinor dj := (stdOrthonormalBasis ℂ (negEigSpinor dj) mj).2
  have huv_cross : ⟪u, sphereChirality v⟫_ℂ = 0 := inner_negEig_chirality_eq_zero hu hv
  have hvu_cross : ⟪sphereChirality u, v⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_negEig_chirality_eq_zero hv hu, map_zero]
  have hΓΓ : ⟪sphereChirality u, sphereChirality v⟫_ℂ = ⟪u, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      sphereChirality_star, sphereChirality_apply_apply]
  have hsq2 : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_ofNat]
  rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    huv_cross, hvu_cross, hΓΓ, mul_zero, add_zero, mul_zero, zero_add]
  have hs : starRingEnd ℂ (if si then -Complex.I else Complex.I) *
      (if sj then -Complex.I else Complex.I) = if si = sj then 1 else -1 := by
    cases si <;> cases sj <;> simp
  have hcomb :
      starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹ *
        (⟪u, v⟫_ℂ + starRingEnd ℂ (if si then -Complex.I else Complex.I) *
          ((if sj then -Complex.I else Complex.I) * ⟪u, v⟫_ℂ))) =
      (2 : ℂ)⁻¹ * (1 + (if si = sj then (1 : ℂ) else -1)) * ⟪u, v⟫_ℂ := by
    calc _ = (starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
          ((1 + starRingEnd ℂ (if si then -Complex.I else Complex.I) *
            (if sj then -Complex.I else Complex.I)) * ⟪u, v⟫_ℂ) := by ring
      _ = _ := by rw [hsq2, hs]; ring
  rw [hcomb]
  by_cases hd : di = dj
  · subst hd
    have hinner : ⟪u, v⟫_ℂ = if mi = mj then 1 else 0 :=
      orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ (negEigSpinor di)).orthonormal mi mj
    rw [hinner]
    by_cases hm : mi = mj
    · subst hm; simp only [↓reduceIte, mul_one]; cases si <;> cases sj <;> simp <;> norm_num
    · have hne : (⟨di, mi, si⟩ : SphereDiracIdx) ≠ ⟨di, mj, sj⟩ := fun h ↦ by
        injection h with _ h2; exact hm (congrArg Prod.fst h2)
      simp [hm, hne]
  · have huv0 : ⟪u, v⟫_ℂ = 0 :=
      inner_harmSpinorL2_eq_zero hd (negEigSpinor_le_harmSpinorL2 _ hu)
        (negEigSpinor_le_harmSpinorL2 _ hv)
    have hne : (⟨di, mi, si⟩ : SphereDiracIdx) ≠ ⟨dj, mj, sj⟩ := fun h ↦
      hd (congrArg Sigma.fst h)
    simp [huv0, hne]

private lemma mvPolyRotDeriv_eq_zero_of_deg_zero (a b : Fin 3) {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0) : mvPolyRotDeriv a b p = 0 := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff] at hp
  have hpa (l : Fin 3) : MvPolynomial.pderiv l p = 0 := by
    ext m
    have hdeg : (m + Finsupp.single l 1).sum (fun _ e ↦ e) ≠ 0 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl]; omega
    have hc0 : p.coeff (m + Finsupp.single l 1) = 0 := by
      by_contra hc; exact hdeg (by simpa [Finsupp.weight_apply] using hp.1 hc)
    simp [MvPolynomial.coeff_pderiv, hc0]
  rw [mvPolyRotDeriv_apply, hpa b, hpa a, mul_zero, mul_zero, sub_self]

private lemma orthogonal_span_sphereDiracBasis_eq_bot :
    (Submodule.span ℂ (Set.range fun idx : SphereDiracIdx ↦
      toSpinorH (sphereDiracBasisSmooth idx)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro w hw
  have hspan_mem (idx : SphereDiracIdx) : ⟪toSpinorH (sphereDiracBasisSmooth idx), w⟫_ℂ = 0 :=
    hw _ (Submodule.subset_span ⟨idx, rfl⟩)
  have hperp_neg (d : ℕ) (m : Fin (negEigSpinorDim d)) :
      ⟪(stdOrthonormalBasis ℂ (negEigSpinor d) m : SphereSpinorH), w⟫_ℂ = 0 ∧
      ⟪sphereChirality (stdOrthonormalBasis ℂ (negEigSpinor d) m : SphereSpinorH), w⟫_ℂ = 0 := by
    have h0 := hspan_mem ⟨d, m, false⟩; have h1 := hspan_mem ⟨d, m, true⟩
    rw [toSpinorH_sphereDiracBasisSmooth, inner_smul_left, inner_add_left, inner_smul_left] at h0 h1
    have hsq_ne : starRingEnd ℂ ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 := by
      rw [map_inv₀, Complex.conj_ofReal]
      exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
    have h0' := (mul_eq_zero.mp h0).resolve_left hsq_ne
    have h1' := (mul_eq_zero.mp h1).resolve_left hsq_ne
    simp only [Bool.false_eq_true, ↓reduceIte, Complex.conj_I, map_neg] at h0' h1'
    refine ⟨(mul_eq_zero.mp (show (2 : ℂ) * _ = 0 by linear_combination h0' + h1')).resolve_left
        two_ne_zero,
      (mul_eq_zero.mp (show (2 * Complex.I) * _ = 0 by linear_combination h1' - h0')).resolve_left
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)⟩
  have hperp_negSub (d : ℕ) {v : SphereSpinorH} (hv : v ∈ negEigSpinor d) :
      ⟪v, w⟫_ℂ = 0 ∧ ⟪sphereChirality v, w⟫_ℂ = 0 := by
    have hrepr := congrArg Subtype.val ((stdOrthonormalBasis ℂ (negEigSpinor d)).sum_repr' ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hrepr
    rw [← hrepr]
    constructor
    · rw [sum_inner]
      exact Finset.sum_eq_zero fun m _ ↦ by rw [inner_smul_left, (hperp_neg d m).1, mul_zero]
    · rw [map_sum, sum_inner]
      exact Finset.sum_eq_zero fun m _ ↦ by
        rw [map_smul, inner_smul_left, (hperp_neg d m).2, mul_zero]
  have hw_harm (d : ℕ) {u : SphereSpinorH} (hu : u ∈ harmSpinorL2 d) : ⟪u, w⟫_ℂ = 0 := by
    obtain ⟨ψ, hψ, rfl⟩ := hu
    have hψ_sm := harmSpinorSmooth_mem_smooth hψ
    have hBψ := sphereOrbitalOnSmooth_mem_harmSpinorSmooth hψ
    have hBψ_sm := harmSpinorSmooth_mem_smooth hBψ
    have hcas := sphereOrbitalOnSmooth_sq_sub_self_of_mem_harmSpinorSmooth hψ
    let c : ℂ := ((2 * d + 1 : ℕ) : ℂ)⁻¹
    have hc_mul : c * ((2 * d + 1 : ℕ) : ℂ) = 1 :=
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
    let ψm : Fin 2 → C(SphereSpace, ℂ) := c • (((d + 1 : ℕ) : ℂ) • ψ - sphereOrbitalOnSmooth ψ)
    let ψp : Fin 2 → C(SphereSpace, ℂ) := c • (sphereOrbitalOnSmooth ψ + (d : ℂ) • ψ)
    have hψm_harm : ψm ∈ harmSpinorSmooth d := (harmSpinorSmooth d).smul_mem c
      ((harmSpinorSmooth d).sub_mem ((harmSpinorSmooth d).smul_mem _ hψ) hBψ)
    have hψp_harm : ψp ∈ harmSpinorSmooth d := (harmSpinorSmooth d).smul_mem c
      ((harmSpinorSmooth d).add_mem hBψ ((harmSpinorSmooth d).smul_mem _ hψ))
    have hsum : ψ = ψp + ψm := by
      funext i; ext x
      simp only [ψp, ψm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hc' : c * (2 * (d : ℂ) + 1) = 1 := by simpa [Nat.cast_add, Nat.cast_mul] using hc_mul
      linear_combination -(ψ i x) * hc'
    have hBψm : sphereOrbitalOnSmooth ψm = (-(d : ℂ)) • ψm := by
      have hsm1 : ∀ i, (((d + 1 : ℕ) : ℂ) • ψ - sphereOrbitalOnSmooth ψ) i ∈
          sphereSmoothSubmodule := fun i ↦
        sphereSmoothSubmodule.sub_mem (sphereSmoothSubmodule.smul_mem _ (hψ_sm i)) (hBψ_sm i)
      have hsm2 : ∀ i, (((d + 1 : ℕ) : ℂ) • ψ) i ∈ sphereSmoothSubmodule := fun i ↦
        sphereSmoothSubmodule.smul_mem _ (hψ_sm i)
      have hsm3 : ∀ i, ((-1 : ℂ) • sphereOrbitalOnSmooth ψ) i ∈ sphereSmoothSubmodule := fun i ↦
        sphereSmoothSubmodule.smul_mem _ (hBψ_sm i)
      dsimp only [ψm]
      rw [sphereOrbitalOnSmooth_smul c hsm1,
        show (((d + 1 : ℕ) : ℂ) • ψ - sphereOrbitalOnSmooth ψ) =
          (((d + 1 : ℕ) : ℂ) • ψ + (-1 : ℂ) • sphereOrbitalOnSmooth ψ) by
            funext i; ext x; simp; ring,
        sphereOrbitalOnSmooth_add hsm2 hsm3, sphereOrbitalOnSmooth_smul _ hψ_sm,
        sphereOrbitalOnSmooth_smul _ hBψ_sm]
      funext i; ext x
      have hcas_x := congrArg (fun ξ : Fin 2 → C(SphereSpace, ℂ) ↦ ξ i x) hcas
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one] at hcas_x ⊢
      linear_combination -c * hcas_x
    have hBψp : sphereOrbitalOnSmooth ψp = ((d + 1 : ℕ) : ℂ) • ψp := by
      have hsm1 : ∀ i, (sphereOrbitalOnSmooth ψ + (d : ℂ) • ψ) i ∈ sphereSmoothSubmodule :=
        fun i ↦ sphereSmoothSubmodule.add_mem (hBψ_sm i)
          (sphereSmoothSubmodule.smul_mem _ (hψ_sm i))
      have hsm2 : ∀ i, ((d : ℂ) • ψ) i ∈ sphereSmoothSubmodule := fun i ↦
        sphereSmoothSubmodule.smul_mem _ (hψ_sm i)
      dsimp only [ψp]
      rw [sphereOrbitalOnSmooth_smul c hsm1, sphereOrbitalOnSmooth_add hBψ_sm hsm2,
        sphereOrbitalOnSmooth_smul _ hψ_sm]
      funext i; ext x
      have hcas_x := congrArg (fun ξ : Fin 2 → C(SphereSpace, ℂ) ↦ ξ i x) hcas
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousMap.add_apply,
        ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one] at hcas_x ⊢
      linear_combination c * hcas_x
    have hm_zero : ⟪toSpinorH ψm, w⟫_ℂ = 0 := (hperp_negSub d ⟨ψm, hψm_harm, hBψm, rfl⟩).1
    have hp_zero : ⟪toSpinorH ψp, w⟫_ℂ = 0 := by
      rcases d with _ | k
      · have hB0 : sphereOrbitalOnSmooth ψp = 0 := by
          have h0 (i : Fin 2) (a b : Fin 3) : sphereRotDeriv a b (ψp i) = 0 := by
            obtain ⟨p, q, hp, hq, heq⟩ := hψp_harm i
            rw [heq, sphereRotDeriv_add a b
                (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule p)
                (sphereSmoothSubmodule.smul_mem Complex.I
                  (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q)),
              sphereRotDeriv_smul a b Complex.I
                (complexifySphereC_sphereEval_mem_sphereSmoothSubmodule q),
              sphereRotDeriv_complexifySphereC_sphereEval,
              sphereRotDeriv_complexifySphereC_sphereEval,
              mvPolyRotDeriv_eq_zero_of_deg_zero a b hp,
              mvPolyRotDeriv_eq_zero_of_deg_zero a b hq]; simp
          funext i; ext x; simp [sphereOrbitalOnSmooth, h0]
        rw [hB0] at hBψp
        have hψp0 : ψp = 0 := by simpa using hBψp.symm
        rw [hψp0, map_zero, inner_zero_left]
      · set φ := matMulSmooth sphereChiralityMat ψp
        have hψp_sm := harmSpinorSmooth_mem_smooth hψp_harm
        have hφ_sm := matMulSmooth_sphereChiralityMat_mem_smooth hψp_sm
        have hBφ : sphereOrbitalOnSmooth φ = (-(k : ℂ)) • φ := by
          have h := sphereOrbitalOnSmooth_chirality_of_eig hψp_sm hBψp
          have h2 : (2 : ℂ) - ((k + 1 + 1 : ℕ) : ℂ) = -(k : ℂ) := by push_cast; ring
          rwa [h2] at h
        have hBφ2 : sphereOrbitalOnSmooth (sphereOrbitalOnSmooth φ) - sphereOrbitalOnSmooth φ =
            ((k * (k + 1) : ℕ) : ℂ) • φ := by
          rw [hBφ, sphereOrbitalOnSmooth_smul _ hφ_sm, hBφ]; funext i; ext x
          simp only [Pi.sub_apply, Pi.smul_apply, ContinuousMap.sub_apply,
            ContinuousMap.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
        have hφ_orth_other : ∀ l : ℕ, l ≠ k → ∀ z ∈ harmSpinorL2 l, ⟪z, toSpinorH φ⟫_ℂ = 0 := by
          rintro l hlk _ ⟨ζ, hζ, rfl⟩
          have hsymm := inner_casimir_eq (harmSpinorSmooth_mem_smooth hζ) hφ_sm
          rw [sphereOrbitalOnSmooth_sq_sub_self_of_mem_harmSpinorSmooth hζ, hBφ2,
            map_smul, map_smul, inner_smul_left, inner_smul_right] at hsymm
          simp only [map_natCast] at hsymm
          have hmul : (((l * (l + 1) : ℕ) : ℂ) - ((k * (k + 1) : ℕ) : ℂ)) *
              ⟪toSpinorH ζ, toSpinorH φ⟫_ℂ = 0 := by linear_combination hsymm
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (casimir_eigenval_ne hlk))
        have := finiteDimensional_harmSpinorL2 k
        let P := (harmSpinorL2 k).starProjection
        have hrem_bot : toSpinorH φ - P (toSpinorH φ) ∈ (⨆ l : ℕ, harmSpinorL2 l)ᗮ := by
          rw [Submodule.mem_orthogonal]; intro z hz
          refine Submodule.iSup_induction (p := harmSpinorL2)
            (motive := fun z ↦ ⟪z, toSpinorH φ - P (toSpinorH φ)⟫_ℂ = 0) hz ?_ (by simp)
            (fun x y hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
          intro l z' hz'
          by_cases hlk : l = k
          · subst hlk
            exact (Submodule.sub_starProjection_mem_orthogonal (K := harmSpinorL2 l)
              (toSpinorH φ)) z' hz'
          · rw [inner_sub_right, hφ_orth_other l hlk z' hz',
              inner_harmSpinorL2_eq_zero hlk hz' (Submodule.starProjection_apply_mem _ _), sub_self]
        rw [orthogonal_iSup_harmSpinorL2_eq_bot, Submodule.mem_bot, sub_eq_zero] at hrem_bot
        obtain ⟨φ', hφ', hφ'_eq⟩ : toSpinorH φ ∈ harmSpinorL2 k :=
          hrem_bot ▸ Submodule.starProjection_apply_mem (harmSpinorL2 k) (toSpinorH φ)
        have hφ_neg : toSpinorH φ ∈ negEigSpinor k :=
          ⟨φ, (toSpinorH_injective hφ'_eq.symm) ▸ hφ', hBφ, rfl⟩
        have hΓφ : sphereChirality (toSpinorH φ) = toSpinorH ψp := by
          rw [toSpinorH_matMulSmooth]; exact sphereChirality_apply_apply (toSpinorH ψp)
        rw [← hΓφ]; exact (hperp_negSub k hφ_neg).2
    rw [hsum, map_add, inner_add_left, hp_zero, hm_zero, add_zero]
  have hw_bot : w ∈ (⨆ d : ℕ, harmSpinorL2 d)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    exact Submodule.iSup_induction (p := harmSpinorL2) (motive := fun u ↦ ⟪u, w⟫_ℂ = 0) hu
      (fun d u hu ↦ hw_harm d hu) (by simp)
      (fun x y hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
  rwa [orthogonal_iSup_harmSpinorL2_eq_bot, Submodule.mem_bot] at hw_bot

/-- Complete smooth polynomial spinor `HilbertBasis` of `SphereSpinorH` diagonalizing Trautman's
Dirac operator `D_{S²} = i Γ (B - 1)` (`[Tra92]`, `L606`). -/
def sphereDiracBasis : HilbertBasis SphereDiracIdx ℂ SphereSpinorH :=
  .mkOfOrthogonalEqBot orthonormal_sphereDiracBasis orthogonal_span_sphereDiracBasis_eq_bot

theorem sphereDiracBasis_apply (idx : SphereDiracIdx) :
    sphereDiracBasis idx = toSpinorH (sphereDiracBasisSmooth idx) := by
  rw [sphereDiracBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem dense_span_range_sphereDiracBasis :
    Dense (Submodule.span ℂ (Set.range sphereDiracBasis) : Set SphereSpinorH) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure]
  simp only [sphereDiracBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [orthogonal_span_sphereDiracBasis_eq_bot, Submodule.bot_orthogonal_eq_top]

end DiracDiagonalization

end

end Papers.arxiv_2005_08544
