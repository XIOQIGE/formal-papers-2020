module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import Papers.arxiv_2001_01098.ExponentialDifferentials
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Probability.Process.TimeAverage

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Matrix-Valued Lebesgue and Itô Integrals and Progressive-to-Predictable Representatives

This module provides the shared matrix-process infrastructure for Kamm, Pagliarani, and Pascucci,
*On the Stochastic Magnus Expansion and Its Application to SPDEs* (`arXiv:2001.01098v5`):

1. **Matrix-valued time and Itô integrals** (`matTimeIntegral`, `matItoIntegral`,
   `matLocalItoIntegral`, `matItoIntegralComplex`, `matLocalItoIntegralComplex`): entrywise
   Bochner Lebesgue integrals and multidimensional Itô / localized Itô integrals driven by a
   `q`-dimensional filtered Brownian motion `hW : IsFilteredIndepPreBrownian ℱ W P`.
2. **Bounded progressively measurable matrix processes and canonical predictable representatives**
   (`procFrobSupNorm`, `IsBoundedProgMatrixProcess`, `progToPredReal`, `progToPredMatrix`,
   `clampedPredMatrix`): the paper's `L^∞([0, T] × Ω)` Frobenius supremum norm `‖M‖_T` together
   with the canonical predictable modification of any progressively measurable matrix process on a
   raw filtration `ℱ` (via `IsStronglyProgressive.exists_isStronglyPredictable_ae_time`, without
   right-continuity or null-completion assumptions on `ℱ`).
3. **Strong-solution predicates for linear matrix Itô SDEs and the autonomous ODE**
   (`IsParamLinearSDESolution`, `IsLinearSDESolution`, `autonomousMatrixODESolution_exp`).

## Main declarations

- `Papers.arxiv_2001_01098.matTimeIntegral`,
  `Papers.arxiv_2001_01098.matItoIntegral`,
  `Papers.arxiv_2001_01098.matLocalItoIntegral`,
  `Papers.arxiv_2001_01098.matItoIntegralComplex`,
  `Papers.arxiv_2001_01098.matLocalItoIntegralComplex`.
- `Papers.arxiv_2001_01098.procFrobSupNorm`,
  `Papers.arxiv_2001_01098.IsBoundedProgMatrixProcess`,
  `Papers.arxiv_2001_01098.IsBoundedProgMatrixProcess.of_forall_le`,
  `Papers.arxiv_2001_01098.progToPredReal`,
  `Papers.arxiv_2001_01098.progToPredMatrix`,
  `Papers.arxiv_2001_01098.clampedPredMatrix`.
- `Papers.arxiv_2001_01098.paramDiffIntegrand`,
  `Papers.arxiv_2001_01098.realDiffIntegrand`,
  `Papers.arxiv_2001_01098.IsParamLinearSDESolution`,
  `Papers.arxiv_2001_01098.IsLinearSDESolution`,
  `Papers.arxiv_2001_01098.autonomousMatrixODESolution_exp`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`):
  - `\label{eq:SDE_linear_b}`, `\label{ode}`, lines 528–565, 700–708:
    `Papers.arxiv_2001_01098.procFrobSupNorm`,
    `Papers.arxiv_2001_01098.IsBoundedProgMatrixProcess`,
    `Papers.arxiv_2001_01098.IsLinearSDESolution`,
    `Papers.arxiv_2001_01098.autonomousMatrixODESolution_exp`.
  - `\label{eq:SDE_linear_eps}`, lines 1340–1348, 1591–1595, 1733–1735:
    `Papers.arxiv_2001_01098.IsParamLinearSDESolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Matrix-Valued Time Integrals and Autonomous ODE -/

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma nnvolume_restrict_Icc_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Icc 0 t) = nnvolume.restrict (Ioc 0 t) :=
  (restrict_Ioc_eq_restrict_Icc (a := (0 : ℝ≥0)) (b := t)).symm

/-- Entrywise Lebesgue time integral `∫₀ᵗ M_s ds` of a `(d × d)` matrix path over `[RCLike 𝕜]`. -/
def matTimeIntegral {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) (t : ℝ≥0) : Matrix (Fin d) (Fin d) 𝕜 :=
  Matrix.of fun a b ↦ ∫ s in Iic t, M s a b ∂nnvolume

/-- Definitional expansion of `matTimeIntegral`. -/
theorem matTimeIntegral_def {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) (t : ℝ≥0) :
    matTimeIntegral M t = Matrix.of fun a b ↦ ∫ s in Iic t, M s a b ∂nnvolume := by
  unfold matTimeIntegral; rfl

@[simp, grind =]
theorem matTimeIntegral_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) (t : ℝ≥0) (a b : Fin d) :
    matTimeIntegral M t a b = ∫ s in Iic t, M s a b ∂nnvolume := by
  unfold matTimeIntegral; rfl

@[simp, grind =]
theorem matTimeIntegral_zero_time {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) :
    matTimeIntegral M 0 = 0 := by
  ext a b
  rw [matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc, Ioc_self, Measure.restrict_empty,
    integral_zero_measure, Matrix.zero_apply]

@[simp, grind =]
theorem matTimeIntegral_zero {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (t : ℝ≥0) :
    matTimeIntegral (0 : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) t = 0 := by
  ext a b; simp

/-- Scalar multiplication commutes with `matTimeIntegral`. -/
theorem matTimeIntegral_smul {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (c : 𝕜)
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) (t : ℝ≥0) :
    matTimeIntegral (fun s ↦ c • M s) t = c • matTimeIntegral M t := by
  ext a b
  simp only [matTimeIntegral_apply, Matrix.smul_apply]
  exact integral_smul c (fun s ↦ M s a b)

/-- Addition of integrable matrix paths commutes with `matTimeIntegral`. -/
theorem matTimeIntegral_add {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M₁ M₂ : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ≥0}
    (h₁ : ∀ a b, IntegrableOn (fun s ↦ M₁ s a b) (Iic t) nnvolume)
    (h₂ : ∀ a b, IntegrableOn (fun s ↦ M₂ s a b) (Iic t) nnvolume) :
    matTimeIntegral (fun s ↦ M₁ s + M₂ s) t = matTimeIntegral M₁ t + matTimeIntegral M₂ t := by
  ext a b
  simp only [matTimeIntegral_apply, Matrix.add_apply]
  exact integral_add (h₁ a b) (h₂ a b)

/-- Congruence of `matTimeIntegral` under `nnvolume`-a.e. agreement on `Iic t`. -/
theorem matTimeIntegral_congr_ae {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M₁ M₂ : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ≥0}
    (heq : M₁ =ᵐ[nnvolume.restrict (Iic t)] M₂) :
    matTimeIntegral M₁ t = matTimeIntegral M₂ t := by
  ext a b
  simp only [matTimeIntegral_apply]
  exact integral_congr_ae (heq.mono fun s hs ↦ congrArg (fun X ↦ X a b) hs)

/-- Complexification commutes with `matTimeIntegral`. -/
theorem matTimeIntegral_map_ofReal {d : ℕ}
    (M : ℝ≥0 → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) :
    (matTimeIntegral M t).map Complex.ofRealHom =
      matTimeIntegral (fun s ↦ (M s).map Complex.ofRealHom) t := by
  ext a b
  simp only [Matrix.map_apply, Complex.ofRealHom_eq_coe, matTimeIntegral_apply]
  exact (integral_ofReal (f := fun s ↦ M s a b)).symm

/-- Autonomous constant-matrix differential equation `\label{ode}` (`magnus_final.tex`,
lines 556–565): `t ↦ exp(t • B)` satisfies `X_0 = I_d`, `d/dt X_t = B * X_t`, and the integral
equation `X_t = I_d + ∫₀ᵗ B * X_s ds` for all `t ≥ 0`. -/
theorem autonomousMatrixODESolution_exp {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    NormedSpace.exp ((0 : ℝ) • B) = 1 ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B))
        (B * NormedSpace.exp (t • B)) t) ∧
      ∀ t : ℝ≥0, NormedSpace.exp ((t : ℝ) • B) =
        1 + matTimeIntegral (fun s : ℝ≥0 ↦ B * NormedSpace.exp ((s : ℝ) • B)) t := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  have h0 : NormedSpace.exp ((0 : ℝ) • B) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • B))
      (B * NormedSpace.exp (t • B)) t := by
    have hexp_diff : DifferentiableAt ℝ (NormedSpace.exp : Matrix (Fin d) (Fin d) ℝ → _) (t • B) :=
      (NormedSpace.contDiff_exp (k := 1) ℝ).differentiable one_ne_zero (t • B)
    have hcomp := hexp_diff.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const B).congr_deriv (one_smul ℝ B))
    refine hcomp.congr_deriv ?_
    rw [fderiv_exp_eq_dExpOp_mul_exp (𝕜 := ℝ) (t • B) B]
    have had : adPow ℝ (t • B) 1 B = 0 := by
      simp [adPow_succ, adPow_zero, adOp_apply, matComm_def]
    have had_pos : ∀ k : ℕ, adPow ℝ (t • B) (k + 1) B = 0 := by
      intro k
      induction k with
      | zero => exact had
      | succ k ih => rw [adPow_succ, ContinuousLinearMap.comp_apply, ih, map_zero]
    have hdExp : dExpOp ℝ (t • B) B = B := by
      rw [dExpOp_apply_eq_tsum, tsum_eq_single 0]
      · simp [adPow_zero]
      · intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        rw [Nat.succ_eq_add_one, had_pos m, smul_zero]
    rw [hdExp]
  refine ⟨h0, hderiv, fun t ↦ ?_⟩
  ext a b
  let proj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X a b
        map_add' := fun X Y ↦ Matrix.add_apply X Y a b
        map_smul' := fun c X ↦ Matrix.smul_apply c X a b }
  have heval_deriv (s : ℝ) : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B) a b)
      ((B * NormedSpace.exp (s • B)) a b) s :=
    proj.hasFDerivAt.comp_hasDerivAt s (hderiv s)
  have hcont_deriv : Continuous (fun s : ℝ ↦ (B * NormedSpace.exp (s • B)) a b) :=
    proj.continuous.comp
      (continuous_const.mul ((NormedSpace.contDiff_exp (k := 1) ℝ).continuous.comp
        (continuous_id.smul continuous_const)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ heval_deriv s) (hcont_deriv.intervalIntegrable 0 (t : ℝ))
  have hint_eq : matTimeIntegral (fun s : ℝ≥0 ↦ B * NormedSpace.exp ((s : ℝ) • B)) t a b =
      ∫ s in (0 : ℝ)..(t : ℝ), (B * NormedSpace.exp (s • B)) a b := by
    rw [matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc,
      intervalIntegral.integral_of_le t.coe_nonneg]
    have hmap_eq : (nnvolume.restrict (Ioc 0 t)).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Ioc 0 (t : ℝ)) := by
      ext S hS
      rw [Measure.map_apply NNReal.continuous_coe.measurable hS,
        Measure.restrict_apply (NNReal.continuous_coe.measurable hS),
        Measure.restrict_apply hS, nnvolume_apply]
      congr 1; ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc]
      exact ⟨by rintro ⟨u, ⟨huS, hu0, hut⟩, rfl⟩; exact ⟨huS, NNReal.coe_pos.mpr hu0, hut⟩,
        fun ⟨hxS, hx0, hxt⟩ ↦ ⟨⟨x, hx0.le⟩, ⟨hxS, hx0, hxt⟩, rfl⟩⟩
    rw [← hmap_eq, integral_map NNReal.continuous_coe.aemeasurable
      hcont_deriv.aestronglyMeasurable]
  rw [Matrix.add_apply, hint_eq, hftc, ← h0]
  ring

/-! ### 2. Matrix-Valued Itô and Localized Itô Integrals -/

/-- Entrywise multidimensional Itô integral `∑_j ∫₀ᵗ σ_j(s) dW^j_s` on
`Matrix (Fin d) (Fin d) ℝ`. -/
def matItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ indepMultiIto hW (fun j s ω' ↦ σ j s ω' a b) t ω

/-- Definitional expansion of `matItoIntegral`. -/
theorem matItoIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    matItoIntegral hW σ t ω =
      Matrix.of fun a b ↦ indepMultiIto hW (fun j s ω' ↦ σ j s ω' a b) t ω := by
  unfold matItoIntegral; rfl

@[simp, grind =]
theorem matItoIntegral_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (a b : Fin d) :
    matItoIntegral hW σ t ω a b = indepMultiIto hW (fun j s ω' ↦ σ j s ω' a b) t ω := by
  unfold matItoIntegral; rfl

/-- Entrywise localized multidimensional Itô integral `∑_j ∫₀ᵗ σ_j(s) dW^j_s` on
`Matrix (Fin d) (Fin d) ℝ`. -/
def matLocalItoIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ multiLocalItoIntegral hW (fun j s ω' ↦ σ j s ω' a b) t ω

/-- Definitional expansion of `matLocalItoIntegral`. -/
theorem matLocalItoIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) :
    matLocalItoIntegral hW σ t ω =
      Matrix.of fun a b ↦ multiLocalItoIntegral hW (fun j s ω' ↦ σ j s ω' a b) t ω := by
  unfold matLocalItoIntegral; rfl

@[simp, grind =]
theorem matLocalItoIntegral_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (a b : Fin d) :
    matLocalItoIntegral hW σ t ω a b =
      multiLocalItoIntegral hW (fun j s ω' ↦ σ j s ω' a b) t ω := by
  unfold matLocalItoIntegral; rfl

/-- Complex entrywise multidimensional Itô integral on `Matrix (Fin d) (Fin d) ℂ`. -/
def matItoIntegralComplex {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦
    (indepMultiIto hW (fun j s ω' ↦ (σ j s ω' a b).re) t ω : ℂ) +
      Complex.I * (indepMultiIto hW (fun j s ω' ↦ (σ j s ω' a b).im) t ω : ℂ)

@[simp, grind =]
theorem matItoIntegralComplex_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (t : ℝ≥0) (ω : Ω) (a b : Fin d) :
    matItoIntegralComplex hW σ t ω a b =
      (indepMultiIto hW (fun j s ω' ↦ (σ j s ω' a b).re) t ω : ℂ) +
        Complex.I * (indepMultiIto hW (fun j s ω' ↦ (σ j s ω' a b).im) t ω : ℂ) := by
  unfold matItoIntegralComplex; rfl

/-- Complex entrywise localized multidimensional Itô integral on `Matrix (Fin d) (Fin d) ℂ`. -/
def matLocalItoIntegralComplex {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (t : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a b ↦
    (multiLocalItoIntegral hW (fun j s ω' ↦ (σ j s ω' a b).re) t ω : ℂ) +
      Complex.I * (multiLocalItoIntegral hW (fun j s ω' ↦ (σ j s ω' a b).im) t ω : ℂ)

@[simp, grind =]
theorem matLocalItoIntegralComplex_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (t : ℝ≥0) (ω : Ω) (a b : Fin d) :
    matLocalItoIntegralComplex hW σ t ω a b =
      (multiLocalItoIntegral hW (fun j s ω' ↦ (σ j s ω' a b).re) t ω : ℂ) +
        Complex.I * (multiLocalItoIntegral hW (fun j s ω' ↦ (σ j s ω' a b).im) t ω : ℂ) := by
  unfold matLocalItoIntegralComplex; rfl

/-! ### 3. Bounded Progressively Measurable Matrix Processes and Predictable Representatives -/

/-- The `L^∞([0, T] × Ω)` Frobenius supremum norm `‖M‖_T = ‖‖M‖_F‖_{L^∞([0, T] × Ω)}`
(`magnus_final.tex`, lines 702 and 1595). -/
def procFrobSupNorm {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0) {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (eLpNorm (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2)) ⊤
    ((nnvolume.restrict (Icc 0 T)).prod P)).toReal

/-- Definitional expansion of `procFrobSupNorm`. -/
theorem procFrobSupNorm_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0) {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    procFrobSupNorm P T M =
      (eLpNorm (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2)) ⊤
        ((nnvolume.restrict (Icc 0 T)).prod P)).toReal := by
  unfold procFrobSupNorm; rfl

/-- `procFrobSupNorm` is nonnegative. -/
theorem procFrobSupNorm_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    {d : ℕ} (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ procFrobSupNorm P T M := by
  unfold procFrobSupNorm; exact ENNReal.toReal_nonneg

/-- Bounded progressively measurable `(d × d)` real matrix process on `[0, T] × Ω`:
`M` is `ℱ`-progressively measurable and `‖M‖_F ∈ L^∞([0, T] × Ω)`. -/
def IsBoundedProgMatrixProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ≥0) {d : ℕ} (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsProgressive ℱ M ∧
    MemLp (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2)) ⊤
      ((nnvolume.restrict (Icc 0 T)).prod P)

/-- Definitional expansion of `IsBoundedProgMatrixProcess`. -/
theorem isBoundedProgMatrixProcess_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) :
    IsBoundedProgMatrixProcess ℱ P T M =
      (IsProgressive ℱ M ∧
        MemLp (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2)) ⊤
          ((nnvolume.restrict (Icc 0 T)).prod P)) := by
  unfold IsBoundedProgMatrixProcess; rfl

private lemma aestronglyMeasurable_uncurry_of_isProgressive
    {Ω E : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [SFinite P] (T : ℝ≥0) {M : ℝ≥0 → Ω → E}
    (hM : IsProgressive ℱ M) :
    AEStronglyMeasurable (Function.uncurry M) ((nnvolume.restrict (Icc 0 T)).prod P) := by
  have hsp : IsStronglyProgressive ℱ M := hM.isStronglyProgressive
  let x₀ : E := Classical.arbitrary E
  let Mcap : ℝ≥0 × Ω → E := fun p ↦ if hs : p.1 ≤ T then M p.1 p.2 else x₀
  have hmeas_cap : Measurable Mcap := by
    have hm_sub : Measurable (fun q : Iic T × Ω ↦ M q.1.1 q.2) :=
      ((hsp T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).measurable
    have hite : Mcap = fun p : ℝ≥0 × Ω ↦
        if p ∈ (Iic T ×ˢ (Set.univ : Set Ω)) then M (min p.1 T) p.2 else x₀ := by
      ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Mcap, hs]
    rw [hite]
    refine Measurable.ite (measurableSet_Iic.prod MeasurableSet.univ) ?_ measurable_const
    exact hm_sub.comp (((measurable_fst.min measurable_const).subtype_mk
      (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
  refine hmeas_cap.stronglyMeasurable.aestronglyMeasurable.congr ?_
  have hnull : ((nnvolume.restrict (Icc 0 T)).prod P) ((Icc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hmem
  have hs : s ≤ T := by
    by_contra hnot
    exact hmem ⟨fun hs0T ↦ hnot hs0T.2, trivial⟩
  simp [Mcap, hs, Function.uncurry]

/-- Pointwise Frobenius-norm bounded progressive processes automatically satisfy
`IsBoundedProgMatrixProcess`, with `procFrobSupNorm P T M ≤ max K 0`. -/
theorem IsBoundedProgMatrixProcess.of_forall_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hprog : IsProgressive ℱ M)
    {K : ℝ} (hK : ∀ s ≤ T, ∀ ω, Matrix.matrixFrobNorm (M s ω) ≤ K) :
    IsBoundedProgMatrixProcess ℱ P T M ∧ procFrobSupNorm P T M ≤ max K 0 := by
  have haesm : AEStronglyMeasurable
      (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Icc 0 T)).prod P) :=
    Matrix.continuous_matrixFrobNorm.comp_aestronglyMeasurable
      (aestronglyMeasurable_uncurry_of_isProgressive P T hprog)
  have hnull : ((nnvolume.restrict (Icc 0 T)).prod P) ((Icc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have hae_le : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Icc 0 T)).prod P),
      ‖Matrix.matrixFrobNorm (M p.1 p.2)‖ ≤ max K 0 := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ hmem
    have hs : s ≤ T := by
      by_contra hnot; exact hmem ⟨fun hs0T ↦ hnot hs0T.2, trivial⟩
    rw [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)]
    exact (hK s hs ω).trans (le_max_left K 0)
  have heLp : eLpNorm (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2)) ⊤
      ((nnvolume.restrict (Icc 0 T)).prod P) ≤ ENNReal.ofReal (max K 0) := by
    rw [eLpNorm_exponent_top haesm]
    exact eLpNormEssSup_le_of_ae_bound hae_le
  refine ⟨⟨hprog, memLp_top_of_bound haesm (max K 0) hae_le⟩, ?_⟩
  rw [procFrobSupNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal (le_max_right K 0))

/-- Canonical strongly predictable representative of a real progressive process `H` via
`MeasureTheory.IsStronglyProgressive.exists_isStronglyPredictable_ae_time`, defaulting to `H`
outside `IsStronglyProgressive ℱ H`. -/
def progToPredReal {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (H : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact if h : IsStronglyProgressive ℱ H then
    h.exists_isStronglyPredictable_ae_time.choose else H

/-- `progToPredReal ℱ H` is strongly predictable whenever `IsStronglyProgressive ℱ H`. -/
theorem isStronglyPredictable_progToPredReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive ℱ H) :
    IsStronglyPredictable ℱ (progToPredReal ℱ H) := by
  classical
  unfold progToPredReal; rw [dite_eq_left hH]
  exact hH.exists_isStronglyPredictable_ae_time.choose_spec.1

/-- On every sample path `ω`, `progToPredReal ℱ H · ω` agrees `nnvolume`-almost everywhere with
`H · ω`. -/
theorem progToPredReal_ae_eq_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive ℱ H) (ω : Ω) :
    (fun s ↦ progToPredReal ℱ H s ω) =ᵐ[nnvolume] (fun s ↦ H s ω) := by
  classical
  unfold progToPredReal; rw [dite_eq_left hH]
  let G := hH.exists_isStronglyPredictable_ae_time.choose
  have hspec : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), G t.toNNReal ω = H t.toNNReal ω :=
    hH.exists_isStronglyPredictable_ae_time.choose_spec.2 ω
  change ∀ᵐ s ∂nnvolume, G s ω = H s ω
  rw [ae_iff] at hspec ⊢
  rw [nnvolume_apply]
  let S : Set ℝ≥0 := {s : ℝ≥0 | G s ω ≠ H s ω}
  have hsub : ((↑) : ℝ≥0 → ℝ) '' S ⊆
      ({0} : Set ℝ) ∪ ({t : ℝ | G t.toNNReal ω ≠ H t.toNNReal ω} ∩ Ioi 0) := by
    rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le (zero_le : 0 ≤ s) with rfl | hs_pos
    · exact Or.inl rfl
    · exact Or.inr ⟨by simpa [S, Real.toNNReal_coe] using hs, NNReal.coe_pos.mpr hs_pos⟩
  refine measure_mono_null hsub (measure_union_null (measure_singleton 0) ?_)
  rwa [Measure.restrict_apply' measurableSet_Ioi] at hspec

/-- Entrywise strongly predictable representative of a matrix process `M`. -/
def progToPredMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
  fun t ω ↦ Matrix.of fun a b ↦ progToPredReal ℱ (fun s ω' ↦ M s ω' a b) t ω

@[simp, grind =]
theorem progToPredMatrix_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    {d : ℕ} (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (ω : Ω) (a b : Fin d) :
    progToPredMatrix ℱ M t ω a b = progToPredReal ℱ (fun s ω' ↦ M s ω' a b) t ω := by
  unfold progToPredMatrix; rfl

private lemma isStronglyProgressive_entry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsProgressive ℱ M) (a b : Fin d) :
    IsStronglyProgressive ℱ (fun s ω ↦ M s ω a b) := by
  have hsp := hM.isStronglyProgressive
  have hcont : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ ↦ X a b) :=
    (continuous_apply b).comp (continuous_apply a)
  exact fun t ↦ hcont.comp_stronglyMeasurable (hsp t)

/-- `progToPredMatrix ℱ M` is strongly predictable whenever `IsProgressive ℱ M`. -/
theorem isStronglyPredictable_progToPredMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsProgressive ℱ M) :
    IsStronglyPredictable ℱ (progToPredMatrix ℱ M) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : Measurable (Function.uncurry (progToPredMatrix ℱ M)) := by
    have heq : Function.uncurry (progToPredMatrix ℱ M) =
        fun p : ℝ≥0 × Ω ↦ Matrix.of fun a b ↦
          progToPredReal ℱ (fun s ω' ↦ M s ω' a b) p.1 p.2 := by
      ext ⟨s, ω⟩ a b; rfl
    rw [heq]
    exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
      (isStronglyPredictable_progToPredReal (isStronglyProgressive_entry hM a b)).measurable
  exact hm.stronglyMeasurable

/-- On every path `ω`, `progToPredMatrix ℱ M · ω` agrees `nnvolume`-a.e. with `M · ω`. -/
theorem progToPredMatrix_ae_eq_time {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsProgressive ℱ M) (ω : Ω) :
    (fun s ↦ progToPredMatrix ℱ M s ω) =ᵐ[nnvolume] (fun s ↦ M s ω) := by
  filter_upwards [ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦
    progToPredReal_ae_eq_time (isStronglyProgressive_entry hM a b) ω] with s hs
  ext a b; exact hs a b

/-- `progToPredMatrix ℱ M` agrees `((nnvolume.restrict (Icc 0 T)).prod P)`-a.e. with `M`. -/
theorem progToPredMatrix_ae_eq_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) [SFinite P] (T : ℝ≥0) {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsProgressive ℱ M) :
    Function.uncurry (progToPredMatrix ℱ M) =ᵐ[(nnvolume.restrict (Icc 0 T)).prod P]
      Function.uncurry M := by
  have hcap {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hX : IsStronglyProgressive ℱ X) :
      Measurable (fun p : ℝ≥0 × Ω ↦ X (min p.1 T) p.2) :=
    ((hX T).mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T))).measurable.comp
      (((measurable_fst.min measurable_const).subtype_mk
        (h := fun _ ↦ min_le_right _ _)).prodMk measurable_snd)
  have hm := measurableSet_eq_fun
    (hcap (isStronglyPredictable_progToPredMatrix hM).isStronglyProgressive)
    (hcap hM.isStronglyProgressive)
  have hc : (fun p : ℝ≥0 × Ω ↦ progToPredMatrix ℱ M (min p.1 T) p.2) =ᵐ[
      (nnvolume.restrict (Icc 0 T)).prod P] (fun p ↦ M (min p.1 T) p.2) := by
    refine (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr ?_)
    exact Eventually.of_forall fun ω ↦ by
      filter_upwards [(progToPredMatrix_ae_eq_time hM ω).filter_mono
          (ae_mono Measure.restrict_le_self),
        ae_restrict_mem measurableSet_Icc] with s hs hsT
      simpa only [min_eq_left hsT.2] using hs
  have hnull : ((nnvolume.restrict (Icc 0 T)).prod P) ((Icc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [hc, compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ heq hmem
  have hs : s ≤ T := by
    by_contra hnot; exact hmem ⟨fun hs0T ↦ hnot hs0T.2, trivial⟩
  simpa only [Function.uncurry, min_eq_left hs] using heq

/-- Radially clamped predictable matrix process on `[0, T]` bounded everywhere by
`procFrobSupNorm P T M`. -/
def clampedPredMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (T : ℝ≥0) {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ :=
  fun s ω ↦
    if s ≤ T then
      let G := progToPredMatrix ℱ M s ω
      let K := procFrobSupNorm P T M
      if Matrix.matrixFrobNorm G ≤ K then G else (K / Matrix.matrixFrobNorm G) • G
    else 0

private lemma measurableSet_predictable_Iic_univ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Ioc 0 T ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

/-- `clampedPredMatrix ℱ P T M` is strongly predictable whenever `IsProgressive ℱ M`. -/
theorem isStronglyPredictable_clampedPredMatrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (P : Measure Ω) (T : ℝ≥0) {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsProgressive ℱ M) :
    IsStronglyPredictable ℱ (clampedPredMatrix ℱ P T M) := by
  let K := procFrobSupNorm P T M
  let clampFn : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ := fun G ↦
    if Matrix.matrixFrobNorm G ≤ K then G else (K / Matrix.matrixFrobNorm G) • G
  have hclamp_meas : Measurable clampFn := by
    refine Measurable.ite (measurableSet_le Matrix.continuous_matrixFrobNorm.measurable
      measurable_const) measurable_id ?_
    exact (measurable_const.div Matrix.continuous_matrixFrobNorm.measurable).smul measurable_id
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  have hm : StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ clampFn (progToPredMatrix ℱ M p.1 p.2)) :=
    (hclamp_meas.comp (isStronglyPredictable_progToPredMatrix hM).measurable).stronglyMeasurable
  have heq : Function.uncurry (clampedPredMatrix ℱ P T M) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator
        (fun p : ℝ≥0 × Ω ↦ clampFn (progToPredMatrix ℱ M p.1 p.2)) := by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [clampedPredMatrix, clampFn, K, hs, Function.uncurry]
  change StronglyMeasurable[ℱ.predictable] (Function.uncurry (clampedPredMatrix ℱ P T M))
  rw [heq]
  exact hm.indicator (measurableSet_predictable_Iic_univ ℱ T)

/-- `clampedPredMatrix ℱ P T M` vanishes for `s > T` and has Frobenius norm bounded everywhere by
`procFrobSupNorm P T M`. -/
theorem frobNorm_clampedPredMatrix_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) {d : ℕ}
    (M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0) (ω : Ω) :
    Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T M s ω) ≤ procFrobSupNorm P T M ∧
      (T < s → clampedPredMatrix ℱ P T M s ω = 0) := by
  have hK0 : 0 ≤ procFrobSupNorm P T M := procFrobSupNorm_nonneg P T M
  refine ⟨?_, fun hgt ↦ by simp only [clampedPredMatrix, not_le.mpr hgt, ↓reduceIte]⟩
  by_cases hs : s ≤ T
  · simp only [clampedPredMatrix, hs, ↓reduceIte]
    by_cases hle : Matrix.matrixFrobNorm (progToPredMatrix ℱ M s ω) ≤ procFrobSupNorm P T M
    · simp only [hle, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hpos : 0 < Matrix.matrixFrobNorm (progToPredMatrix ℱ M s ω) :=
        hK0.trans_lt (not_le.mp hle)
      rw [Matrix.matrixFrobNorm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hK0 hpos.le),
        div_mul_cancel₀ _ hpos.ne']
  · simp only [clampedPredMatrix, hs, ↓reduceIte, Matrix.matrixFrobNorm_zero]
    exact hK0

/-- Under `IsBoundedProgMatrixProcess ℱ P T M`, `clampedPredMatrix ℱ P T M` agrees
`((nnvolume.restrict (Icc 0 T)).prod P)`-almost everywhere with `M`. -/
theorem clampedPredMatrix_ae_eq_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [SFinite P] {T : ℝ≥0} {d : ℕ}
    {M : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hM : IsBoundedProgMatrixProcess ℱ P T M) :
    Function.uncurry (clampedPredMatrix ℱ P T M) =ᵐ[(nnvolume.restrict (Icc 0 T)).prod P]
      Function.uncurry M := by
  have hpred_ae := progToPredMatrix_ae_eq_prod P T hM.1
  have hae_le := ae_le_eLpNormEssSup (f := fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
    (μ := (nnvolume.restrict (Icc 0 T)).prod P)
  have hnull : ((nnvolume.restrict (Icc 0 T)).prod P) ((Icc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [hpred_ae, hae_le, compl_mem_ae_iff.mpr hnull] with ⟨s, ω⟩ heq hle hmem
  have hs : s ≤ T := by
    by_contra hnot; exact hmem ⟨fun hs0T ↦ hnot hs0T.2, trivial⟩
  have hfin : eLpNormEssSup (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
      ((nnvolume.restrict (Icc 0 T)).prod P) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hM.2.aestronglyMeasurable]
    exact hM.2.eLpNorm_lt_top.ne
  have hnorm_le : Matrix.matrixFrobNorm (M s ω) ≤ procFrobSupNorm P T M := by
    rw [procFrobSupNorm_def, eLpNorm_exponent_top hM.2.aestronglyMeasurable]
    have h1 : ENNReal.ofReal (Matrix.matrixFrobNorm (M s ω)) ≤
        eLpNormEssSup (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (M p.1 p.2))
          ((nnvolume.restrict (Icc 0 T)).prod P) := by
      simpa [ENNReal.ofReal_eq_coe_nnreal (Matrix.matrixFrobNorm_nonneg _), Real.eNorm_eq_ofReal
        (Matrix.matrixFrobNorm_nonneg _)] using hle
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h1
  dsimp only [Function.uncurry] at heq ⊢
  simp only [clampedPredMatrix, hs, heq, hnorm_le, ↓reduceIte]

/-! ### 4. Strong-Solution Predicates for Linear Matrix Itô SDEs -/

/-- Predictable diffusion integrand `1_{[0, T]}(s) • ε • A^{(j)}_pred(s) * X_{s-}` for the
complex-parameter linear matrix SDE `\label{eq:SDE_linear_eps}`. -/
def paramDiffIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {d q : ℕ} (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ε : ℂ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (j : Fin q) (s : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℂ :=
  if s ≤ T then
    ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
      predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω
  else 0

/-- Predictable diffusion integrand `1_{[0, T]}(s) • A^{(j)}_pred(s) * X_{s-}` for the real linear
matrix SDE `\label{eq:SDE_linear_b}`. -/
def realDiffIntegrand {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {d q : ℕ} (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (j : Fin q) (s : ℝ≥0) (ω : Ω) :
    Matrix (Fin d) (Fin d) ℝ :=
  if s ≤ T then
    progToPredMatrix ℱ (A j) s ω * predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω
  else 0

/-- Definitional expansion of `paramDiffIntegrand`. -/
theorem paramDiffIntegrand_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {d q : ℕ} (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ε : ℂ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (j : Fin q) (s : ℝ≥0) (ω : Ω) :
    paramDiffIntegrand ℱ T A ε X j s ω =
      if s ≤ T then
        ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
          predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω
      else 0 := by
  unfold paramDiffIntegrand; rfl

/-- Entrywise expansion of `paramDiffIntegrand`. -/
@[simp, grind =]
theorem paramDiffIntegrand_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {d q : ℕ} (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ε : ℂ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) (j : Fin q) (s : ℝ≥0) (ω : Ω) (a b : Fin d) :
    paramDiffIntegrand ℱ T A ε X j s ω a b =
      if s ≤ T then
        (ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
          predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω) a b
      else 0 := by
  unfold paramDiffIntegrand; split_ifs <;> rfl

/-- Definitional expansion of `realDiffIntegrand`. -/
theorem realDiffIntegrand_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {d q : ℕ} (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (j : Fin q) (s : ℝ≥0) (ω : Ω) :
    realDiffIntegrand ℱ T A X j s ω =
      if s ≤ T then
        progToPredMatrix ℱ (A j) s ω * predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω
      else 0 := by
  unfold realDiffIntegrand; rfl

/-- Entrywise expansion of `realDiffIntegrand`. -/
@[simp, grind =]
theorem realDiffIntegrand_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) {d q : ℕ} (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (j : Fin q) (s : ℝ≥0) (ω : Ω) (a b : Fin d) :
    realDiffIntegrand ℱ T A X j s ω a b =
      if s ≤ T then
        (progToPredMatrix ℱ (A j) s ω *
          predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω) a b
      else 0 := by
  unfold realDiffIntegrand; split_ifs <;> rfl

/-- Strong solution on `[0, T]` to the complex-parameter linear matrix Itô SDE
`\label{eq:SDE_linear_eps}`:
`dX^{ε,δ}_t = δ B_t X^{ε,δ}_t dt + ∑_j ε A^{(j)}_t X^{ε,δ}_t dW^j_t, X^{ε,δ}_0 = I_d`. -/
structure IsParamLinearSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ε δ : ℂ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ) : Prop where
  adapted_on : ∀ t ≤ T, Measurable[ℱ t] (X t)
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)
  ae_integral_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
    X t ω = 1 +
      matTimeIntegral (fun s ↦ δ • (B s ω).map Complex.ofRealHom * X s ω) t +
      matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε X) t ω

/-- Strong solution on `[0, T]` to the real linear matrix Itô SDE `\label{eq:SDE_linear_b}`:
`dX_t = B_t X_t dt + ∑_j A^{(j)}_t X_t dW^j_t, X_0 = I_d`. -/
structure IsLinearSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) : Prop where
  adapted_on : ∀ t ≤ T, Measurable[ℱ t] (X t)
  ae_continuousOn : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T)
  ae_integral_eq : ∀ᵐ ω ∂P, ∀ t ≤ T,
    X t ω = 1 +
      matTimeIntegral (fun s ↦ B s ω * X s ω) t +
      matLocalItoIntegral hW (realDiffIntegrand ℱ T A X) t ω

end Papers.arxiv_2001_01098

end
end
