module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.OperatorSystemSpectralTriple
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Hilbert Space and Operator System Setup for the Round Two-Sphere

This module sets up the Hilbert space `SphereSpinorH = ℂ² ⊗ L²(S²)` (with the uniform probability
measure on `S²`), the faithful `C*`-representation `sphereOpMul : C(S², ℂ) →⋆ₐ[ℂ] B(SphereSpinorH)`
and operator system `sphereOpSys`, the bounded matrix-valued multiplication operators
`matrixFuncSpinorOp`, and their operator-norm characterizations for eq. (6) of Section 3.3.

Smooth functions and rotational derivatives `X_{jk}` are formalized in `SphereSmooth.lean`,
chirality `Γ = x · σ`, orbital operator `B = ∑_{j<k} σ_j σ_k ⊗ X_{jk}`, the eq. (7) non-symmetry
witness (`unshiftedSphereDirac_not_symmetric`), and Trautman's Dirac expression `i Γ (B - 1)` in
`SphereOrbital.lean`, and the unbounded self-adjoint Dirac operator `sphereDirac`, spectral triple
`sphereSpectralTriple`, and weak-$*$ agreement in `SphereSpectralTriple.lean`.

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.3 (`L584-612`):
  - Eq. (6) (`L596-599`): `SphereSpace`, `SphereL2`, `SphereSpinorH`, `sphereOpMul`,
    `sphereOpSys`, `sphereOpOfContinuous`, `continuousOfSphereOp`.
-/

public section

open scoped ContDiff Manifold ENNReal NNReal InnerProductSpace ComplexOrder Matrix
open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2005_08544

noncomputable section

scoped instance instFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

scoped instance instIsOpenPosMeasureUniformSphereThree :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).IsOpenPosMeasure := by
  open scoped MvPolynomial in exact inferInstance

/-! ### Sphere Spinor Hilbert Space and Operator System -/

section SpinorSpace

/-- The unit two-sphere `S² ⊂ ℝ³`. -/
abbrev SphereSpace : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

scoped instance instNonemptySphereSpace : Nonempty SphereSpace :=
  ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩

/-- The normalized uniform probability measure on `S²`. -/
noncomputable abbrev sphereMeasure : Measure SphereSpace :=
  TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))

/-- The Hilbert space `L²(S²)` with respect to `sphereMeasure`. -/
abbrev SphereL2 : Type := Lp ℂ 2 sphereMeasure

/-- The spinor Hilbert space `ℂ² ⊗ L²(S²)` modeled as `PiLp 2` over `Fin 2`. -/
abbrev SphereSpinorH : Type := PiLp 2 (fun _ : Fin 2 ↦ SphereL2)

private def continuousMapEntry (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (i j : Fin 2) : C(SphereSpace, ℂ) :=
  ⟨fun x ↦ M x i j, (continuous_apply j).comp ((continuous_apply i).comp M.continuous)⟩

@[simp]
private lemma continuousMapEntry_apply (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (i j : Fin 2) (x : SphereSpace) : continuousMapEntry M i j x = M x i j := rfl

private lemma l2_norm_sq_eq_integral (f : SphereL2) :
    ‖f‖ ^ 2 = ∫ x, ‖(f : SphereSpace → ℂ) x‖ ^ 2 ∂sphereMeasure := by
  have h : ‖f‖ ^ 2 =
      (∫ x, ⟪(f : SphereSpace → ℂ) x, (f : SphereSpace → ℂ) x⟫_ℂ ∂sphereMeasure).re := by
    rw [← L2.inner_def f f]
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) f).symm
  have him : (∫ x, ⟪(f : SphereSpace → ℂ) x, (f : SphereSpace → ℂ) x⟫_ℂ ∂sphereMeasure).re =
      ∫ x, ‖(f : SphereSpace → ℂ) x‖ ^ 2 ∂sphereMeasure := by
    have hpt : (fun x ↦ ⟪(f : SphereSpace → ℂ) x, (f : SphereSpace → ℂ) x⟫_ℂ) =
        fun x ↦ ((‖(f : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      simp
    rw [hpt, integral_complex_ofReal, Complex.ofReal_re]
  exact h.trans him

private lemma integrable_sq_norm_l2 (f : SphereL2) :
    Integrable (fun x ↦ ‖(f : SphereSpace → ℂ) x‖ ^ 2) sphereMeasure := by
  simpa only [Real.rpow_two, ENNReal.toReal_ofNat] using
    (Lp.memLp f).integrable_norm_rpow (by norm_num) (by norm_num)

private lemma matrixFuncSpinorOp_ae_aux (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (ψ : SphereSpinorH) :
    ∀ᵐ x ∂sphereMeasure, ∀ i : Fin 2,
      ((∑ j : Fin 2, Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        (continuousMapEntry M i j)) (ψ j) : SphereL2) : SphereSpace → ℂ) x =
        (M x *ᵥ fun j ↦ (ψ j : SphereSpace → ℂ) x) i := by
  have hae_entry : ∀ i j : Fin 2,
      Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        (continuousMapEntry M i j)) (ψ j) =ᵐ[sphereMeasure]
        fun x ↦ M x i j * (ψ j : SphereSpace → ℂ) x := fun i j ↦ by
    filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞ sphereMeasure ℂ
      (continuousMapEntry M i j)) (ψ j),
      ContinuousMap.coeFn_toLp (p := ∞) (μ := sphereMeasure) (𝕜 := ℂ)
        (continuousMapEntry M i j)] with x hx1 hx2
    rw [hx1, smul_eq_mul]
    exact congrArg (· * (ψ j : SphereSpace → ℂ) x) hx2
  have hae_sum : ∀ i : Fin 2,
      ((∑ j : Fin 2, Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        (continuousMapEntry M i j)) (ψ j) : SphereL2) : SphereSpace → ℂ) =ᵐ[sphereMeasure]
        fun x ↦ ∑ j : Fin 2, M x i j * (ψ j : SphereSpace → ℂ) x := fun i ↦ by
    rw [Fin.sum_univ_two]
    have hadd := Lp.coeFn_add
      (Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        (continuousMapEntry M i 0)) (ψ 0))
      (Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        (continuousMapEntry M i 1)) (ψ 1))
    filter_upwards [hadd, hae_entry i 0, hae_entry i 1] with x hx h0 h1
    rw [hx, Pi.add_apply, h0, h1, Fin.sum_univ_two]
  filter_upwards [hae_sum 0, hae_sum 1] with x hx0 hx1 i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx1

private lemma matrixFuncSpinorOp_norm_sq_le (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : SphereSpace, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x))‖ ≤ C)
    (ψ : SphereSpinorH) :
    ‖WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ j : Fin 2,
      Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        (continuousMapEntry M i j)) (ψ j))‖ ≤ C * ‖ψ‖ := by
  let Φ : SphereSpinorH := WithLp.toLp 2 (fun i : Fin 2 ↦ ∑ j : Fin 2,
    Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
      (continuousMapEntry M i j)) (ψ j))
  have hsq : ‖Φ‖ ^ 2 ≤ (C * ‖ψ‖) ^ 2 := by
    have hΦ_ae := matrixFuncSpinorOp_ae_aux M ψ
    have hpt : ∀ᵐ x ∂sphereMeasure,
        (∑ i : Fin 2, ‖(Φ i : SphereSpace → ℂ) x‖ ^ 2) ≤
          C ^ 2 * ∑ j : Fin 2, ‖(ψ j : SphereSpace → ℂ) x‖ ^ 2 := by
      filter_upwards [hΦ_ae] with x hx
      let vx : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun j ↦ (ψ j : SphereSpace → ℂ) x
      let wx : EuclideanSpace ℂ (Fin 2) :=
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) vx
      have hwx : ‖wx‖ ≤ C * ‖vx‖ :=
        ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)).le_opNorm vx).trans
          (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg vx))
      have hwx_sq : ‖wx‖ ^ 2 ≤ (C * ‖vx‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwx 2
      have hLHS : (∑ i : Fin 2, ‖(Φ i : SphereSpace → ℂ) x‖ ^ 2) = ‖wx‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hxi : (Φ i : SphereSpace → ℂ) x = wx i := by
          simpa [Φ, wx, vx, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct] using
            hx i
        rw [hxi]
      have hRHS : C ^ 2 * ∑ j : Fin 2, ‖(ψ j : SphereSpace → ℂ) x‖ ^ 2 = (C * ‖vx‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq]
      rw [hLHS, hRHS]
      exact hwx_sq
    have hLHS_eq : ‖Φ‖ ^ 2 = ∫ x, ∑ i : Fin 2, ‖(Φ i : SphereSpace → ℂ) x‖ ^ 2 ∂sphereMeasure := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp_rw [l2_norm_sq_eq_integral]
      exact (integral_finsetSum Finset.univ fun i _ ↦ integrable_sq_norm_l2 (Φ i)).symm
    have hRHS_eq : (C * ‖ψ‖) ^ 2 =
        ∫ x, C ^ 2 * ∑ j : Fin 2, ‖(ψ j : SphereSpace → ℂ) x‖ ^ 2 ∂sphereMeasure := by
      rw [mul_pow, PiLp.norm_sq_eq_of_L2]
      simp_rw [l2_norm_sq_eq_integral]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ integrable_sq_norm_l2 (ψ j)]
    rw [hLHS_eq, hRHS_eq]
    exact integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ integrable_sq_norm_l2 (Φ i))
      ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_sq_norm_l2 (ψ j)).const_mul _) hpt
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

private lemma continuous_toEuclideanCLM_sphere
    (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    Continuous fun x : SphereSpace ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) :=
  (Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℂ)).comp M.continuous

/-- Continuous `2 × 2` matrix-valued multiplication operator on `SphereSpinorH`. -/
def matrixFuncSpinorOp (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    SphereSpinorH →L[ℂ] SphereSpinorH :=
  let C : ℝ := ⨆ x : SphereSpace, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)‖
  have hcont : Continuous fun x : SphereSpace ↦
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)‖ :=
    (continuous_toEuclideanCLM_sphere M).norm
  have hbdd : BddAbove (Set.range fun x : SphereSpace ↦
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)‖) :=
    (isCompact_range hcont).bddAbove
  have hC : 0 ≤ C := le_ciSup_of_le hbdd ⟨EuclideanSpace.single 0 1, by simp⟩ (norm_nonneg _)
  have hM : ∀ x : SphereSpace, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)‖ ≤ C :=
    fun x ↦ le_ciSup hbdd x
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ ∑ j : Fin 2,
        Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
          (continuousMapEntry M i j)) (ψ j)
      map_add' := fun ψ₁ ψ₂ ↦ PiLp.ext fun i ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ PiLp.ext fun i ↦ by simp }
    C (matrixFuncSpinorOp_norm_sq_le M hC hM)

theorem matrixFuncSpinorOp_def (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) (ψ : SphereSpinorH)
    (i : Fin 2) :
    matrixFuncSpinorOp M ψ i = ∑ j : Fin 2,
      Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        ⟨fun x ↦ M x i j, (continuous_apply j).comp ((continuous_apply i).comp M.continuous)⟩)
        (ψ j) := by rfl

@[simp]
theorem matrixFuncSpinorOp_apply (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (ψ : SphereSpinorH) (i : Fin 2) :
    matrixFuncSpinorOp M ψ i = ∑ j : Fin 2,
      Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
        ⟨fun x ↦ M x i j, (continuous_apply j).comp ((continuous_apply i).comp M.continuous)⟩)
        (ψ j) := by rfl

theorem matrixFuncSpinorOp_ae (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    (ψ : SphereSpinorH) :
    ∀ᵐ x ∂sphereMeasure, ∀ i : Fin 2,
      ((matrixFuncSpinorOp M ψ i : SphereL2) : SphereSpace → ℂ) x =
        ∑ j : Fin 2, M x i j * ((ψ j : SphereL2) : SphereSpace → ℂ) x := by
  filter_upwards [matrixFuncSpinorOp_ae_aux M ψ] with x hx i
  change ((∑ j : Fin 2, Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ
    (continuousMapEntry M i j)) (ψ j) : SphereL2) : SphereSpace → ℂ) x = _
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hx i

@[simp]
theorem matrixFuncSpinorOp_zero :
    matrixFuncSpinorOp (0 : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae 0 ψ,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sphereMeasure)] with x hx hz
  rw [zero_apply, PiLp.zero_apply, hz, Pi.zero_apply, hx i]
  simp

@[simp]
theorem matrixFuncSpinorOp_one :
    matrixFuncSpinorOp (1 : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae 1 ψ] with x hx
  rw [one_apply_eq_self, hx i]
  fin_cases i <;> simp [Fin.sum_univ_two]

@[simp]
theorem matrixFuncSpinorOp_add (M N : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixFuncSpinorOp (M + N) = matrixFuncSpinorOp M + matrixFuncSpinorOp N := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae (M + N) ψ, matrixFuncSpinorOp_ae M ψ,
    matrixFuncSpinorOp_ae N ψ,
    Lp.coeFn_add (matrixFuncSpinorOp M ψ i) (matrixFuncSpinorOp N ψ i)] with x hMN hM hN hadd
  rw [add_apply, PiLp.add_apply, hadd, Pi.add_apply, hMN i, hM i, hN i]
  simp [Finset.sum_add_distrib, add_mul]

@[simp]
theorem matrixFuncSpinorOp_sub (M N : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixFuncSpinorOp (M - N) = matrixFuncSpinorOp M - matrixFuncSpinorOp N := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae (M - N) ψ, matrixFuncSpinorOp_ae M ψ,
    matrixFuncSpinorOp_ae N ψ,
    Lp.coeFn_sub (matrixFuncSpinorOp M ψ i) (matrixFuncSpinorOp N ψ i)] with x hMN hM hN hsub
  rw [sub_apply, PiLp.sub_apply, hsub, Pi.sub_apply, hMN i, hM i, hN i]
  simp [Finset.sum_sub_distrib, sub_mul]

@[simp]
theorem matrixFuncSpinorOp_smul (c : ℂ) (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixFuncSpinorOp (c • M) = c • matrixFuncSpinorOp M := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae (c • M) ψ, matrixFuncSpinorOp_ae M ψ,
    Lp.coeFn_smul c (matrixFuncSpinorOp M ψ i)] with x hcM hM hsmul
  rw [smul_apply, PiLp.smul_apply, hsmul, Pi.smul_apply, hcM i, hM i, smul_eq_mul, Finset.mul_sum]
  simp [mul_assoc]

@[simp]
theorem matrixFuncSpinorOp_mul (M N : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    matrixFuncSpinorOp (M * N) = matrixFuncSpinorOp M * matrixFuncSpinorOp N := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae (M * N) ψ,
    matrixFuncSpinorOp_ae M (matrixFuncSpinorOp N ψ),
    matrixFuncSpinorOp_ae N ψ] with x hMN hM hN
  rw [mul_apply_eq_comp, hMN i, hM i]
  simp_rw [hN, ContinuousMap.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

@[simp]
theorem matrixFuncSpinorOp_star (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    star (matrixFuncSpinorOp M) =
      matrixFuncSpinorOp ⟨fun x ↦ (M x)ᴴ,
        continuous_matrix (fun i j ↦ continuous_star.comp ((continuous_apply i).comp
          ((continuous_apply j).comp M.continuous)))⟩ := by
  let Mh : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun x ↦ (M x)ᴴ, continuous_matrix (fun i j ↦ continuous_star.comp
      ((continuous_apply i).comp ((continuous_apply j).comp M.continuous)))⟩
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff (matrixFuncSpinorOp Mh)
    (matrixFuncSpinorOp M)).mpr fun φ ψ ↦ ?_).symm
  simp_rw [PiLp.inner_apply, L2.inner_def]
  have hsumL :
      ∑ i : Fin 2, ∫ x, ⟪((matrixFuncSpinorOp Mh φ i : SphereL2) : SphereSpace → ℂ) x,
        ((ψ i : SphereL2) : SphereSpace → ℂ) x⟫_ℂ ∂sphereMeasure =
      ∫ x, ∑ i : Fin 2, ⟪((matrixFuncSpinorOp Mh φ i : SphereL2) : SphereSpace → ℂ) x,
        ((ψ i : SphereL2) : SphereSpace → ℂ) x⟫_ℂ ∂sphereMeasure :=
    (integral_finsetSum Finset.univ fun i _ ↦ L2.integrable_inner _ _).symm
  have hsumR :
      ∑ i : Fin 2, ∫ x, ⟪((φ i : SphereL2) : SphereSpace → ℂ) x,
        ((matrixFuncSpinorOp M ψ i : SphereL2) : SphereSpace → ℂ) x⟫_ℂ ∂sphereMeasure =
      ∫ x, ∑ i : Fin 2, ⟪((φ i : SphereL2) : SphereSpace → ℂ) x,
        ((matrixFuncSpinorOp M ψ i : SphereL2) : SphereSpace → ℂ) x⟫_ℂ ∂sphereMeasure :=
    (integral_finsetSum Finset.univ fun i _ ↦ L2.integrable_inner _ _).symm
  rw [hsumL, hsumR]
  refine integral_congr_ae ?_
  filter_upwards [matrixFuncSpinorOp_ae Mh φ, matrixFuncSpinorOp_ae M ψ] with x hMh hM
  simp_rw [hMh, hM, RCLike.inner_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Mh, Matrix.conjTranspose_apply, mul_comm, mul_left_comm]

theorem norm_matrixFuncSpinorOp_le (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ))
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : SphereSpace, (open scoped Matrix.Norms.L2Operator in ‖M x‖) ≤ C) :
    ‖matrixFuncSpinorOp M‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC
    (matrixFuncSpinorOp_norm_sq_le M hC fun x ↦ by
      open scoped Matrix.Norms.L2Operator in simpa [Matrix.l2_opNorm_toEuclideanCLM] using hM x)

theorem norm_matrixFuncSpinorOp_eq_iSup (M : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) :
    ‖matrixFuncSpinorOp M‖ =
      ⨆ x : SphereSpace, (open scoped Matrix.Norms.L2Operator in ‖M x‖) := by
  have hcont : Continuous fun x : SphereSpace ↦
      (open scoped Matrix.Norms.L2Operator in ‖M x‖) := by
    have heq : (fun x : SphereSpace ↦ (open scoped Matrix.Norms.L2Operator in ‖M x‖)) =
        fun x ↦ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x)‖ := by
      funext x
      open scoped Matrix.Norms.L2Operator in exact (Matrix.l2_opNorm_toEuclideanCLM (M x)).symm
    rw [heq]
    exact (continuous_toEuclideanCLM_sphere M).norm
  have hbdd : BddAbove (Set.range fun x : SphereSpace ↦
      (open scoped Matrix.Norms.L2Operator in ‖M x‖)) :=
    (isCompact_range hcont).bddAbove
  have hC : 0 ≤ ⨆ x : SphereSpace, (open scoped Matrix.Norms.L2Operator in ‖M x‖) := by
    refine le_ciSup_of_le hbdd ⟨EuclideanSpace.single 0 1, by simp⟩ ?_
    open scoped Matrix.Norms.L2Operator in exact norm_nonneg _
  refine le_antisymm (norm_matrixFuncSpinorOp_le M hC fun x ↦ le_ciSup hbdd x) ?_
  refine ciSup_le fun x₀ ↦ ?_
  open scoped Matrix.Norms.L2Operator in rw [← Matrix.l2_opNorm_toEuclideanCLM (M x₀)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases le_or_gt ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀) v‖ ε with hsmall | hlarge
  · exact hsmall.trans (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  · let δ : ℝ := ε / (‖v‖ + 1)
    have hδ : 0 < δ := by positivity
    let U : Set SphereSpace :=
      { x | ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) -
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀)‖ < δ }
    have hU_open : IsOpen U :=
      isOpen_lt ((continuous_toEuclideanCLM_sphere M).sub continuous_const).norm continuous_const
    have hx₀U : x₀ ∈ U := by simp [U, hδ]
    have hμU_pos : 0 < sphereMeasure U := hU_open.measure_pos sphereMeasure ⟨x₀, hx₀U⟩
    have hμU_ne_top : sphereMeasure U ≠ ⊤ := measure_ne_top sphereMeasure U
    let χ : SphereL2 := indicatorConstLp 2 hU_open.measurableSet hμU_ne_top (1 : ℂ)
    have hχ_pos : 0 < ‖χ‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hμU_pos.ne' hμU_ne_top) _
    let ψ : SphereSpinorH := WithLp.toLp 2 fun j : Fin 2 ↦ v j • χ
    have hψ_norm : ‖ψ‖ = ‖v‖ * ‖χ‖ := by
      have hsq : ‖ψ‖ ^ 2 = (‖v‖ * ‖χ‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.norm_sq_eq]
        simp [ψ, norm_smul, mul_pow]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
    let c : ℝ := ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀) v‖ - ε
    have hc_pos : 0 < c := sub_pos.mpr hlarge
    have hpt : ∀ᵐ x ∂sphereMeasure,
        c ^ 2 * ‖(χ : SphereSpace → ℂ) x‖ ^ 2 ≤
          ∑ i : Fin 2, ‖((matrixFuncSpinorOp M ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 := by
      have hχ_ae := indicatorConstLp_coeFn (p := 2) (hs := hU_open.measurableSet)
        (hμs := hμU_ne_top) (c := (1 : ℂ))
      have hψ_ae (j : Fin 2) : ((ψ j : SphereL2) : SphereSpace → ℂ) =ᵐ[sphereMeasure]
          fun x ↦ v j * (χ : SphereSpace → ℂ) x := by
        filter_upwards [Lp.coeFn_smul (v j) χ] with x hx
        simpa [ψ, smul_eq_mul] using hx
      filter_upwards [matrixFuncSpinorOp_ae M ψ, hχ_ae, hψ_ae 0, hψ_ae 1] with x hM hχx h0 h1
      have hχx' : (χ : SphereSpace → ℂ) x = U.indicator (fun _ ↦ 1) x := hχx
      by_cases hxU : x ∈ U
      · have hdiff :
            ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) v -
              Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀) v‖ ≤ ε := by
          have h1' :
              ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) v -
                Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀) v‖ ≤
                ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) -
                  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀)‖ * ‖v‖ := by
            simpa using (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) -
              Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀)).le_opNorm v
          have h2' : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) -
              Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀)‖ * ‖v‖ ≤ δ * ‖v‖ :=
            mul_le_mul_of_nonneg_right (le_of_lt hxU) (norm_nonneg v)
          have h3' : δ * ‖v‖ ≤ ε := by
            rw [mul_comm, show ‖v‖ * (ε / (‖v‖ + 1)) = ε * (‖v‖ / (‖v‖ + 1)) by ring]
            exact mul_le_of_le_one_right hε.le (div_le_one_of_le₀ (by linarith) (by positivity))
          exact h1'.trans (h2'.trans h3')
        have hc_le : c ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) v‖ := by
          have htri := norm_sub_norm_le
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x₀) v)
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) v)
          rw [norm_sub_rev] at htri
          linarith
        have hc_sq : c ^ 2 ≤
            ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) v) i‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq]
          exact pow_le_pow_left₀ hc_pos.le hc_le 2
        have hLHS_x : ‖(χ : SphereSpace → ℂ) x‖ ^ 2 = 1 := by
          rw [hχx', Set.indicator_of_mem hxU]; simp
        have hRHS_x :
            ∑ i : Fin 2, ‖((matrixFuncSpinorOp M ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 =
              ∑ i : Fin 2, ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M x) v) i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hM i, Fin.sum_univ_two, h0, h1, hχx', Set.indicator_of_mem hxU, mul_one, mul_one,
            Matrix.toEuclideanCLM_apply_apply, Fin.sum_univ_two]
        rw [hLHS_x, mul_one, hRHS_x]
        exact hc_sq
      · have hχ_zero : (χ : SphereSpace → ℂ) x = 0 := by rw [hχx', Set.indicator_of_notMem hxU]
        rw [hχ_zero, norm_zero, zero_pow two_ne_zero, mul_zero]
        exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hint : c ^ 2 * ‖χ‖ ^ 2 ≤ ‖matrixFuncSpinorOp M ψ‖ ^ 2 := by
      rw [l2_norm_sq_eq_integral, ← integral_const_mul, PiLp.norm_sq_eq_of_L2]
      simp_rw [l2_norm_sq_eq_integral]
      rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_sq_norm_l2 (matrixFuncSpinorOp M ψ i)]
      exact integral_mono_ae ((integrable_sq_norm_l2 χ).const_mul _)
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_sq_norm_l2 (matrixFuncSpinorOp M ψ i))
        hpt
    have hnorm_le : c * ‖χ‖ ≤ ‖matrixFuncSpinorOp M ψ‖ := by
      have hsq : (c * ‖χ‖) ^ 2 ≤ ‖matrixFuncSpinorOp M ψ‖ ^ 2 := by rw [mul_pow]; exact hint
      exact (sq_le_sq₀ (mul_nonneg hc_pos.le (norm_nonneg _)) (norm_nonneg _)).mp hsq
    have hcancel : c * ‖χ‖ ≤ (‖matrixFuncSpinorOp M‖ * ‖v‖) * ‖χ‖ := by
      calc c * ‖χ‖ ≤ ‖matrixFuncSpinorOp M ψ‖ := hnorm_le
        _ ≤ ‖matrixFuncSpinorOp M‖ * ‖ψ‖ := (matrixFuncSpinorOp M).le_opNorm ψ
        _ = (‖matrixFuncSpinorOp M‖ * ‖v‖) * ‖χ‖ := by rw [hψ_norm, mul_assoc]
    have hle_c := le_of_mul_le_mul_right hcancel hχ_pos
    linarith

/-- Diagonal action of a bounded operator on `SphereL2` across both spinor components. -/
def diagSpinorOp (T : SphereL2 →L[ℂ] SphereL2) : SphereSpinorH →L[ℂ] SphereSpinorH :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ WithLp.toLp 2 fun i : Fin 2 ↦ T (ψ i)
      map_add' := fun ψ₁ ψ₂ ↦ PiLp.ext fun i ↦ by simp
      map_smul' := fun c ψ ↦ PiLp.ext fun i ↦ by simp }
    ‖T‖ fun ψ ↦ by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin 2 ↦ T (ψ i))‖ ^ 2 ≤ (‖T‖ * ‖ψ‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (ψ i)) 2
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

@[simp]
theorem diagSpinorOp_apply (T : SphereL2 →L[ℂ] SphereL2) (ψ : SphereSpinorH) (i : Fin 2) :
    diagSpinorOp T ψ i = T (ψ i) := by rfl

theorem diagSpinorOp_eq_matrixFuncSpinorOp (f : C(SphereSpace, ℂ)) :
    diagSpinorOp (Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ f)) =
      matrixFuncSpinorOp ⟨fun x ↦ f x • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        f.continuous.smul continuous_const⟩ := by
  refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [matrixFuncSpinorOp_ae ⟨fun x ↦ f x • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      f.continuous.smul continuous_const⟩ ψ,
    Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞ sphereMeasure ℂ f) (ψ i),
    ContinuousMap.coeFn_toLp (p := ∞) (μ := sphereMeasure) (𝕜 := ℂ) f] with x hM hmul hf
  rw [diagSpinorOp_apply, hmul, smul_eq_mul, hf, hM i]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- Representation of `C(S², ℂ)` as diagonal multiplication operators on `SphereSpinorH`. -/
def sphereOpMul : C(SphereSpace, ℂ) →⋆ₐ[ℂ] (SphereSpinorH →L[ℂ] SphereSpinorH) where
  toFun f := diagSpinorOp (Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ f))
  map_one' := by
    rw [diagSpinorOp_eq_matrixFuncSpinorOp]
    convert matrixFuncSpinorOp_one using 2
    ext x i j
    simp
  map_mul' f g := by
    rw [diagSpinorOp_eq_matrixFuncSpinorOp, diagSpinorOp_eq_matrixFuncSpinorOp,
      diagSpinorOp_eq_matrixFuncSpinorOp, ← matrixFuncSpinorOp_mul]
    congr 1
    ext x i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_zero' := by
    rw [diagSpinorOp_eq_matrixFuncSpinorOp]
    convert matrixFuncSpinorOp_zero using 2
    ext x i j
    simp
  map_add' f g := by
    rw [diagSpinorOp_eq_matrixFuncSpinorOp, diagSpinorOp_eq_matrixFuncSpinorOp,
      diagSpinorOp_eq_matrixFuncSpinorOp, ← matrixFuncSpinorOp_add]
    congr 1
    ext x i j
    simp [add_smul]
  commutes' c := by
    rw [diagSpinorOp_eq_matrixFuncSpinorOp, Algebra.algebraMap_eq_smul_one]
    have h : (⟨fun x ↦ (c • (1 : C(SphereSpace, ℂ))) x • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        ((c • (1 : C(SphereSpace, ℂ))).continuous).smul continuous_const⟩ :
          C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) =
        c • (1 : C(SphereSpace, Matrix (Fin 2) (Fin 2) ℂ)) := by
      ext x i j; simp
    rw [h, matrixFuncSpinorOp_smul, matrixFuncSpinorOp_one, Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    rw [diagSpinorOp_eq_matrixFuncSpinorOp, diagSpinorOp_eq_matrixFuncSpinorOp,
      matrixFuncSpinorOp_star]
    congr 1
    ext x i j
    fin_cases i <;> fin_cases j <;> simp

theorem sphereOpMul_def (f : C(SphereSpace, ℂ)) :
    sphereOpMul f =
      diagSpinorOp (Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ f)) := by
  rfl

@[simp]
theorem sphereOpMul_apply (f : C(SphereSpace, ℂ)) (ψ : SphereSpinorH) (i : Fin 2) :
    sphereOpMul f ψ i =
      Lp.multiplicationOperator (ContinuousMap.toLp ∞ sphereMeasure ℂ f) (ψ i) := by rfl

theorem sphereOpMul_eq_matrixFuncSpinorOp (f : C(SphereSpace, ℂ)) :
    sphereOpMul f = matrixFuncSpinorOp ⟨fun x ↦ f x • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      f.continuous.smul continuous_const⟩ :=
  diagSpinorOp_eq_matrixFuncSpinorOp f

@[simp]
theorem norm_sphereOpMul (f : C(SphereSpace, ℂ)) : ‖sphereOpMul f‖ = ‖f‖ := by
  rw [sphereOpMul_eq_matrixFuncSpinorOp, norm_matrixFuncSpinorOp_eq_iSup]
  have hnorm (x : SphereSpace) :
      (open scoped Matrix.Norms.L2Operator in ‖f x • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖) =
        ‖f x‖ := by
    open scoped Matrix.Norms.L2Operator in
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_smul, map_one, norm_smul, norm_one, mul_one]
  simp_rw [ContinuousMap.coe_mk, hnorm]
  have hbdd : BddAbove (Set.range fun x : SphereSpace ↦ ‖f x‖) :=
    (isCompact_range f.continuous.norm).bddAbove
  refine le_antisymm (ciSup_le fun x ↦ f.norm_coe_le_norm x) ?_
  rw [ContinuousMap.norm_le _ (le_ciSup_of_le hbdd ⟨EuclideanSpace.single 0 1, by simp⟩
    (norm_nonneg _))]
  exact fun x ↦ le_ciSup hbdd x

theorem sphereOpMul_injective : Function.Injective sphereOpMul := by
  intro f g hfg
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← norm_sphereOpMul, map_sub, hfg, sub_self, norm_zero]

theorem nonneg_sphereOpMul_iff (f : C(SphereSpace, ℂ)) :
    0 ≤ sphereOpMul f ↔ ∀ x : SphereSpace, 0 ≤ f x := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hinner (ψ : SphereSpinorH) :
      ⟪sphereOpMul f ψ, ψ⟫_ℂ =
        ∫ x, starRingEnd ℂ (f x) *
          ((∑ i : Fin 2, ‖((ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ)
            ∂sphereMeasure := by
    simp_rw [PiLp.inner_apply, L2.inner_def]
    rw [← integral_finsetSum Finset.univ fun i _ ↦ L2.integrable_inner _ _]
    refine integral_congr_ae ?_
    have hae (i : Fin 2) :
        ((sphereOpMul f ψ i : SphereL2) : SphereSpace → ℂ) =ᵐ[sphereMeasure]
          fun x ↦ f x * ((ψ i : SphereL2) : SphereSpace → ℂ) x := by
      filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp ∞ sphereMeasure ℂ f)
          (ψ i),
        ContinuousMap.coeFn_toLp (p := ∞) (μ := sphereMeasure) (𝕜 := ℂ) f] with x hx1 hx2
      rw [sphereOpMul_apply, hx1, smul_eq_mul]
      exact congrArg (· * ((ψ i : SphereL2) : SphereSpace → ℂ) x) hx2
    filter_upwards [hae 0, hae 1] with x h0 h1
    have hi (i : Fin 2) :
        ⟪((sphereOpMul f ψ i : SphereL2) : SphereSpace → ℂ) x,
          ((ψ i : SphereL2) : SphereSpace → ℂ) x⟫_ℂ =
          starRingEnd ℂ (f x) * ((‖((ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      have hxi : ((sphereOpMul f ψ i : SphereL2) : SphereSpace → ℂ) x =
          f x * ((ψ i : SphereL2) : SphereSpace → ℂ) x := by
        fin_cases i
        · exact h0
        · exact h1
      rw [hxi, RCLike.inner_apply, map_mul, mul_left_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    simp_rw [hi, ← Finset.mul_sum, Complex.ofReal_sum]
  have h_ind_im (U : Set SphereSpace) (hU : IsOpen U)
      (hpos : ∀ ψ : SphereSpinorH,
        ((RCLike.re ⟪sphereOpMul f ψ, ψ⟫_ℂ : ℝ) : ℂ) = ⟪sphereOpMul f ψ, ψ⟫_ℂ ∧
          0 ≤ RCLike.re ⟪sphereOpMul f ψ, ψ⟫_ℂ) :
      ∫ x in U, (f x).im ∂sphereMeasure = 0 := by
    let χ : SphereL2 := indicatorConstLp 2 hU.measurableSet (measure_ne_top _ _) (1 : ℂ)
    let ψ : SphereSpinorH := WithLp.toLp 2 ![χ, 0]
    have him_zero : (⟪sphereOpMul f ψ, ψ⟫_ℂ).im = 0 := by
      have h := (hpos ψ).1
      rw [← h, Complex.ofReal_im]
    rw [hinner ψ] at him_zero
    have hχ_ae : ((χ : SphereL2) : SphereSpace → ℂ) =ᵐ[sphereMeasure]
        U.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have hint_eq :
        (fun x ↦ starRingEnd ℂ (f x) *
            ((∑ i : Fin 2, ‖((ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =ᵐ[
          sphereMeasure] Set.indicator U (fun x ↦ starRingEnd ℂ (f x)) := by
      filter_upwards [hχ_ae, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sphereMeasure)] with x hχ hz
      have h0 : ((ψ 0 : SphereL2) : SphereSpace → ℂ) x = U.indicator (fun _ ↦ 1) x := hχ
      have h1 : ((ψ 1 : SphereL2) : SphereSpace → ℂ) x = 0 := hz
      by_cases hxU : x ∈ U <;> simp [Fin.sum_univ_two, h0, h1, hxU]
    rw [integral_congr_ae hint_eq, integral_indicator hU.measurableSet] at him_zero
    have hint_U : IntegrableOn (fun x ↦ starRingEnd ℂ (f x)) U sphereMeasure :=
      (Complex.continuous_conj.comp f.continuous).continuousOn.integrableOn_compact
        isCompact_univ |>.mono_set (subset_univ U)
    rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_U]
      at him_zero
    simpa [integral_neg] using him_zero
  constructor
  · intro hpos x₀
    rw [Complex.nonneg_iff]
    have him : (f x₀).im = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let U : Set SphereSpace := { x | (f x).im < (f x₀).im / 2 }
        have hU_open : IsOpen U :=
          isOpen_lt (Complex.continuous_im.comp f.continuous) continuous_const
        have hμU_pos : 0 < sphereMeasure.real U :=
          ENNReal.toReal_pos
            (hU_open.measure_pos sphereMeasure ⟨x₀, by simp [U]; linarith⟩).ne'
            (measure_ne_top _ _)
        have h0 := h_ind_im U hU_open hpos
        have hge : ∀ x ∈ U, -(f x₀).im / 2 ≤ -(f x).im := fun x hx ↦
          by linarith [show (f x).im < (f x₀).im / 2 from hx]
        have hle := setIntegral_mono_on (integrable_const _ (μ := sphereMeasure)).integrableOn
          ((Complex.continuous_im.comp f.continuous).neg.continuousOn.integrableOn_compact
            isCompact_univ |>.mono_set (subset_univ U)) hU_open.measurableSet hge
        simp only [Function.comp_def, Pi.neg_apply] at hle
        rw [setIntegral_const, smul_eq_mul, integral_neg, h0, neg_zero] at hle
        linarith [mul_pos (show 0 < -(f x₀).im / 2 by linarith) hμU_pos]
      · let U : Set SphereSpace := { x | (f x₀).im / 2 < (f x).im }
        have hU_open : IsOpen U :=
          isOpen_lt continuous_const (Complex.continuous_im.comp f.continuous)
        have hμU_pos : 0 < sphereMeasure.real U :=
          ENNReal.toReal_pos (hU_open.measure_pos sphereMeasure ⟨x₀, by simp [U, hgt]⟩).ne'
            (measure_ne_top _ _)
        have h0 := h_ind_im U hU_open hpos
        have hle := setIntegral_mono_on (integrable_const _ (μ := sphereMeasure)).integrableOn
          ((Complex.continuous_im.comp f.continuous).continuousOn.integrableOn_compact
            isCompact_univ |>.mono_set (subset_univ U))
          hU_open.measurableSet fun x hx ↦ le_of_lt hx
        simp only [Function.comp_def] at hle
        rw [setIntegral_const, smul_eq_mul, h0] at hle
        linarith [mul_pos (show 0 < (f x₀).im / 2 by linarith) hμU_pos]
    refine ⟨?_, him.symm⟩
    by_contra hlt
    push Not at hlt
    let U : Set SphereSpace := { x | (f x).re < (f x₀).re / 2 }
    have hU_open : IsOpen U :=
      isOpen_lt (Complex.continuous_re.comp f.continuous) continuous_const
    have hμU_pos : 0 < sphereMeasure.real U :=
      ENNReal.toReal_pos (hU_open.measure_pos sphereMeasure ⟨x₀, by simp [U]; linarith⟩).ne'
        (measure_ne_top _ _)
    let χ : SphereL2 := indicatorConstLp 2 hU_open.measurableSet (measure_ne_top _ _) (1 : ℂ)
    let ψ : SphereSpinorH := WithLp.toLp 2 ![χ, 0]
    have hre_nonneg : 0 ≤ (⟪sphereOpMul f ψ, ψ⟫_ℂ).re := (hpos ψ).2
    have hcalc : (⟪sphereOpMul f ψ, ψ⟫_ℂ).re = ∫ x in U, (f x).re ∂sphereMeasure := by
      rw [hinner ψ]
      have hχ_ae : ((χ : SphereL2) : SphereSpace → ℂ) =ᵐ[sphereMeasure]
          U.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
      have hint_eq :
          (fun x ↦ starRingEnd ℂ (f x) *
              ((∑ i : Fin 2, ‖((ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =ᵐ[
            sphereMeasure] Set.indicator U (fun x ↦ starRingEnd ℂ (f x)) := by
        filter_upwards [hχ_ae, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sphereMeasure)] with x hχ hz
        have h0 : ((ψ 0 : SphereL2) : SphereSpace → ℂ) x = U.indicator (fun _ ↦ 1) x := hχ
        have h1 : ((ψ 1 : SphereL2) : SphereSpace → ℂ) x = 0 := hz
        by_cases hxU : x ∈ U <;> simp [Fin.sum_univ_two, h0, h1, hxU]
      rw [integral_congr_ae hint_eq, integral_indicator hU_open.measurableSet]
      have hint_U : IntegrableOn (fun x ↦ starRingEnd ℂ (f x)) U sphereMeasure :=
        (Complex.continuous_conj.comp f.continuous).continuousOn.integrableOn_compact
          isCompact_univ |>.mono_set (subset_univ U)
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_U]
      simp
    have hle := setIntegral_mono_on
      ((Complex.continuous_re.comp f.continuous).continuousOn.integrableOn_compact
        isCompact_univ |>.mono_set (subset_univ U))
      (integrable_const _ (μ := sphereMeasure)).integrableOn hU_open.measurableSet
      fun x hx ↦ le_of_lt hx
    simp only [Function.comp_def] at hle
    rw [setIntegral_const, smul_eq_mul] at hle
    linarith [mul_neg_of_pos_of_neg hμU_pos (show (f x₀).re / 2 < 0 by linarith)]
  · intro hf ψ
    rw [hinner ψ]
    have hint_eq :
        (fun x ↦ starRingEnd ℂ (f x) *
            ((∑ i : Fin 2, ‖((ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ)) =
          fun x ↦
            (((f x).re * ∑ i : Fin 2, ‖((ψ i : SphereL2) : SphereSpace → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      funext x
      obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hf x)
      have hfx : f x = ((f x).re : ℂ) := Complex.ext rfl him.symm
      conv_lhs => rw [hfx, Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [hint_eq, integral_complex_ofReal]
    refine ⟨rfl, ?_⟩
    rw [RCLike.re_to_complex, Complex.ofReal_re]
    refine integral_nonneg fun x ↦ ?_
    exact mul_nonneg (Complex.nonneg_iff.mp (hf x)).1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The commutative operator system `C(S²) ⊆ B(ℂ² ⊗ L²(S²))`. -/
def sphereOpSys : OperatorSubsystem (SphereSpinorH →L[ℂ] SphereSpinorH) :=
  OperatorSubsystem.ofStarSubalgebra sphereOpMul.range

@[simp]
theorem mem_sphereOpSys_iff (T : SphereSpinorH →L[ℂ] SphereSpinorH) :
    T ∈ sphereOpSys ↔ ∃ f : C(SphereSpace, ℂ), sphereOpMul f = T := by rfl

/-- Canonical `ℂ`-linear isomorphism `C(S²) →ₗ[ℂ] sphereOpSys`. -/
def sphereOpOfContinuous : C(SphereSpace, ℂ) →ₗ[ℂ] sphereOpSys where
  toFun f := ⟨sphereOpMul f, ⟨f, rfl⟩⟩
  map_add' f g := Subtype.ext (map_add sphereOpMul f g)
  map_smul' c f := Subtype.ext (map_smul sphereOpMul c f)

@[simp]
theorem coe_sphereOpOfContinuous (f : C(SphereSpace, ℂ)) :
    (sphereOpOfContinuous f : SphereSpinorH →L[ℂ] SphereSpinorH) = sphereOpMul f := by rfl

@[simp]
theorem sphereOpOfContinuous_one : sphereOpOfContinuous 1 = 1 :=
  Subtype.ext (map_one sphereOpMul)

theorem norm_sphereOpOfContinuous (f : C(SphereSpace, ℂ)) :
    ‖sphereOpOfContinuous f‖ = ‖f‖ :=
  norm_sphereOpMul f

private noncomputable def sphereOpEquiv : C(SphereSpace, ℂ) ≃ₗ[ℂ] sphereOpSys :=
  { sphereOpOfContinuous,
    Equiv.ofBijective sphereOpOfContinuous
      ⟨fun _ _ h ↦ sphereOpMul_injective (congrArg Subtype.val h),
        fun y ↦ by obtain ⟨f, hf⟩ := y.2; exact ⟨f, Subtype.ext hf⟩⟩ with }

/-- Inverse `ℂ`-linear isomorphism `sphereOpSys →ₗ[ℂ] C(S²)`. -/
def continuousOfSphereOp : sphereOpSys →ₗ[ℂ] C(SphereSpace, ℂ) :=
  sphereOpEquiv.symm.toLinearMap

@[simp]
theorem continuousOfSphereOp_sphereOpOfContinuous (f : C(SphereSpace, ℂ)) :
    continuousOfSphereOp (sphereOpOfContinuous f) = f :=
  sphereOpEquiv.symm_apply_apply f

@[simp]
theorem sphereOpOfContinuous_continuousOfSphereOp (x : sphereOpSys) :
    sphereOpOfContinuous (continuousOfSphereOp x) = x :=
  sphereOpEquiv.apply_symm_apply x

@[simp]
theorem sphereOpMul_continuousOfSphereOp (x : sphereOpSys) :
    sphereOpMul (continuousOfSphereOp x) = (x : SphereSpinorH →L[ℂ] SphereSpinorH) :=
  congrArg Subtype.val (sphereOpOfContinuous_continuousOfSphereOp x)

@[simp]
theorem norm_continuousOfSphereOp (x : sphereOpSys) :
    ‖continuousOfSphereOp x‖ = ‖x‖ := by
  rw [← norm_sphereOpMul, sphereOpMul_continuousOfSphereOp]
  rfl

end SpinorSpace

end

end Papers.arxiv_2005_08544
