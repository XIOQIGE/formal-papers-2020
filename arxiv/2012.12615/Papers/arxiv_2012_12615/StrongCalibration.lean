module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Cockayne, Ilse C. F. Ipsen, Chris J.
   Oates, Tim W. Reid, "Probabilistic Iterative Methods for Linear Systems", arXiv:2012.12615
   (v1), https://arxiv.org/abs/2012.12615v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12615.RealJordanForm
public import Papers.arxiv_2012_12615.StationaryLinear
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Strong Calibration of Linear Stationary and Non-Stationary Methods

Formalizes Section 3.2 (`main_text.tex:352–508`), the Mahalanobis $Z$-statistic (`main_text.tex:129,
405`), non-stationary strong calibration (`main_text.tex:534`), and Appendix A Steps 1–3
(`supplement_text.tex:48–198`) of Cockayne, Ipsen, Oates, and Reid (`arXiv:2012.12615v1`) under
standard Lean axioms: square-root factor independence, nonsingular/singular strong calibration,
diagonalizable calibration, and the $b$-dependent `Fin 2` counterexample.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp Filter
open scoped RealInnerProductSpace Topology BigOperators ENNReal NNReal MatrixOrder

namespace Papers.arxiv_2012_12615

/-! ### 1. Orthogonal Invariance and Square-Root Factor Independence -/

private lemma matrix_mul_inv_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : IsUnit U) : U * U⁻¹ = 1 :=
  Matrix.mul_nonsing_inv U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
private lemma matrix_inv_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : IsUnit U) : U⁻¹ * U = 1 :=
  Matrix.nonsing_inv_mul U ((Matrix.isUnit_iff_isUnit_det U).mp hU)
private lemma matrix_mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Matrix ι ι ℝ} (hU : IsUnit U) (hV : IsUnit V) : (U * V)⁻¹ = V⁻¹ * U⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc V,
    matrix_mul_inv_self hV, Matrix.one_mul, matrix_mul_inv_self hU])
private lemma toEuclideanLin_comp_apply {ι κ ν : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ν κ ℝ) (B : Matrix κ ι ℝ) (v : EuclideanSpace ℝ ι) :
    A.toEuclideanLin (B.toEuclideanLin v) = (A * B).toEuclideanLin v := by
  ext i; change (A *ᵥ (B *ᵥ v.ofLp)) i = ((A * B) *ᵥ v.ofLp) i; rw [mulVec_mulVec]
/-- Orthogonal invariance of $\mathcal{N}(0, I)$ under $Q$ satisfying $Q Q^\top = I$. -/
theorem multivariateGaussian_zero_one_map_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} (hQ : Q * Qᵀ = 1) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (toEuclideanCLM (𝕜 := ℝ) Q) =
      multivariateGaussian 0 1 := by
  rw [show (toEuclideanCLM (𝕜 := ℝ) Q : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
    fun v ↦ toEuclideanCLM (𝕜 := ℝ) Q v + 0 by funext v; simp,
    multivariateGaussian_map_affine 0 Matrix.PosSemidef.one Q 0]; simp [hQ]
/-- Any two left square-root factors of $T \succ 0$ induce the same whitening condition. -/
theorem map_inv_sqrtFactor_eq_iff {Ω : Type*} [MeasurableSpace Ω] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (μ : Measure Ω) {Z : Ω → EuclideanSpace ℝ ι} (hZ : AEMeasurable Z μ)
    {T L₁ L₂ : Matrix ι ι ℝ} (hT : T.PosDef) (hL₁ : IsLeftSqrtFactor L₁ T)
    (hL₂ : IsLeftSqrtFactor L₂ T) :
    μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) L₁⁻¹ (Z ω)) = multivariateGaussian 0 1 ↔
      μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) L₂⁻¹ (Z ω)) = multivariateGaussian 0 1 := by
  suffices hdir : ∀ {A B : Matrix ι ι ℝ}, IsLeftSqrtFactor A T → IsLeftSqrtFactor B T →
      μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Z ω)) = multivariateGaussian 0 1 →
      μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) B⁻¹ (Z ω)) = multivariateGaussian 0 1 from
    ⟨hdir hL₁ hL₂, hdir hL₂ hL₁⟩
  intro A B hA hB hmap; let Q := B⁻¹ * A
  have hQ_orth : Q * Qᵀ = 1 := by
    rw [show Q * Qᵀ = B⁻¹ * (A * Aᵀ) * (B⁻¹)ᵀ by simp only [Q, transpose_mul, Matrix.mul_assoc],
      (isLeftSqrtFactor_iff A T).mp hA, hB.inv_mul_mul_inv_transpose hT]
  have hQA : Q * A⁻¹ = B⁻¹ := by
    rw [show Q * A⁻¹ = B⁻¹ * (A * A⁻¹) from Matrix.mul_assoc _ _ _,
      matrix_mul_inv_self (hA.isUnit hT), Matrix.mul_one]
  have hQ_meas : AEMeasurable (toEuclideanCLM (𝕜 := ℝ) Q)
      (μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Z ω))) :=
    (toEuclideanCLM (𝕜 := ℝ) Q).measurable.aemeasurable
  have hA_meas : AEMeasurable (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Z ω)) μ :=
    (toEuclideanCLM (𝕜 := ℝ) A⁻¹).measurable.comp_aemeasurable hZ
  have hm := (AEMeasurable.map_map_of_aemeasurable hQ_meas hA_meas).symm
  rw [show (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) B⁻¹ (Z ω)) =
      (toEuclideanCLM (𝕜 := ℝ) Q) ∘ (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Z ω)) by
      funext ω; simp only [Function.comp_apply, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, ← map_mul, hQA],
    hm, hmap, multivariateGaussian_zero_one_map_orthogonal hQ_orth]
/-- Whitening by `L⁻¹` (`IsLeftSqrtFactor L T`) equals `(CFC.sqrt T)⁻¹` for $N(0, I_r)$. -/
theorem map_inv_sqrtFactor_eq_stdGaussian_iff {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) {Z : Ω → EuclideanSpace ℝ (Fin r)} (hZ : AEMeasurable Z μ)
    {T L : Matrix (Fin r) (Fin r) ℝ} (hT : T.PosDef) (hL : IsLeftSqrtFactor L T) :
    μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹ (Z ω)) = multivariateGaussian 0 1 ↔
      μ.map (fun ω ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹ (Z ω)) = multivariateGaussian 0 1 :=
  map_inv_sqrtFactor_eq_iff μ hZ hT hL (isLeftSqrtFactor_cfc_sqrt hT.posSemidef)

private lemma aemeasurable_of_map_eq_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) {g : Ω → EuclideanSpace ℝ (Fin r)}
    (hmap : μ.map g = multivariateGaussian 0 1) : AEMeasurable g μ := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · exact (funext fun x ↦ Subsingleton.elim (g x) 0 : g = fun _ ↦ 0) ▸ aemeasurable_const
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
    by_contra hnot
    by_cases hμ : μ = 0
    · exact hnot (hμ ▸ aemeasurable_zero_measure)
    · have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ
      rw [hdir] at hmap
      let p : EuclideanSpace ℝ (Fin r) := Classical.ofNonempty
      let q : EuclideanSpace ℝ (Fin r) := p + WithLp.toLp 2 (fun _ : Fin r ↦ (2 : ℝ))
      have hball :
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin r)) 1) (Metric.ball q 1) ≠ 0 :=
        fun h0 ↦ by
          have hq : q ∈ (stdGaussian (EuclideanSpace ℝ (Fin r))).support := by
            rw [TauCeti.Probability.support_stdGaussian]; trivial
          rw [ProbabilityTheory.multivariateGaussian_zero_one] at h0
          exact (Measure.mem_support_iff.mp hq) (Filter.eventually_smallSets.mpr
            ⟨Metric.ball q 1, Metric.ball_mem_nhds q zero_lt_one,
              fun _ ht ↦ not_lt.mpr (measure_mono_null ht h0).le⟩)
      have hp_not : p ∉ Metric.ball q 1 := by
        simp only [Metric.mem_ball, dist_eq_norm, not_lt]
        have hsub : p - q = -WithLp.toLp 2 (fun _ : Fin r ↦ (2 : ℝ)) := by simp [q]
        rw [hsub, norm_neg]
        have hi := PiLp.norm_apply_le (WithLp.toLp 2 (fun _ : Fin r ↦ (2 : ℝ))) ⟨0, hr_pos⟩
        have h2 : (2 : ℝ) ≤ ‖WithLp.toLp 2 (fun _ : Fin r ↦ (2 : ℝ))‖ := by simpa using hi
        linarith
      have heval := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin r)) ↦ ν (Metric.ball q 1))
        hmap
      rw [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet,
        Set.indicator_of_notMem hp_not] at heval
      exact hball heval.symm

private lemma aemeasurable_of_map_inv_sqrt_eq_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {r : ℕ}
    (μ : Measure Ω) {Z : Ω → EuclideanSpace ℝ (Fin r)} {L : Matrix (Fin r) (Fin r) ℝ}
    (hL : IsUnit L)
    (hmap : μ.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹ (Z x)) = multivariateGaussian 0 1) :
    AEMeasurable Z μ := by
  have hg := aemeasurable_of_map_eq_stdGaussian μ hmap
  have hcomp : Z = fun x ↦ toEuclideanCLM (𝕜 := ℝ) L (toEuclideanCLM (𝕜 := ℝ) L⁻¹ (Z x)) := by
    funext x
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      matrix_mul_inv_self hL, map_one, one_apply_eq_self]
  rw [hcomp]
  exact (toEuclideanCLM (𝕜 := ℝ) L).measurable.comp_aemeasurable hg

/-! ### 2. Nonsingular Strong Calibration -/
section NonsingularStrongCalibration
variable {d : ℕ}
/-- Nonsingular Gaussian strong calibration (`covSeq m b ≻ 0`, whitened error $N(0, I_d)$). -/
def IsStronglyCalibratedNonsingular (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ m > 0, (∀ b, (covSeq m b).PosDef) ∧
    μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))⁻¹
      (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) = multivariateGaussian 0 1
/-- Definitional unfolding of `IsStronglyCalibratedNonsingular`. -/
theorem isStronglyCalibratedNonsingular_def (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedNonsingular μ₀ A meanSeq covSeq ↔ ∀ m > 0, (∀ b, (covSeq m b).PosDef) ∧
      μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))⁻¹
        (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) = multivariateGaussian 0 1 := by rfl
@[simp] theorem isStronglyCalibratedNonsingular_iff (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedNonsingular μ₀ A meanSeq covSeq ↔ ∀ m > 0, (∀ b, (covSeq m b).PosDef) ∧
      μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))⁻¹
        (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) = multivariateGaussian 0 1 := by rfl
/-- For $b$-independent `covSeq`, strong calibration holds iff for every left sqrt factor `L`. -/
theorem isStronglyCalibratedNonsingular_constCov_iff_forall_sqrtFactor
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedNonsingular μ₀ A meanSeq (fun m _ ↦ covSeq m) ↔
      ∀ m > 0, (covSeq m).PosDef ∧ ∀ L : Matrix (Fin d) (Fin d) ℝ, IsLeftSqrtFactor L (covSeq m) →
        μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
          (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) = multivariateGaussian 0 1 := by
  rw [isStronglyCalibratedNonsingular_iff]; refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨hpd, hmap⟩ := h m hm
    have hZ : AEMeasurable (fun x ↦ x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) μ₀ :=
      aemeasurable_of_map_inv_sqrt_eq_stdGaussian μ₀
        ((isLeftSqrtFactor_cfc_sqrt (hpd 0).posSemidef).isUnit (hpd 0)) hmap
    exact ⟨hpd 0, fun L hL ↦ (map_inv_sqrtFactor_eq_stdGaussian_iff μ₀ hZ (hpd 0) hL).mpr hmap⟩
  · obtain ⟨hpd, hL⟩ := h m hm
    exact ⟨fun _ ↦ hpd, hL (CFC.sqrt (covSeq m)) (isLeftSqrtFactor_cfc_sqrt hpd.posSemidef)⟩
/-- Left square-root factor $(G^m S_0^{1/2})(G^m S_0^{1/2})^\top = S_m$ for `stationaryCov`. -/
theorem isLeftSqrtFactor_pow_mul_cfc_sqrt (G : Matrix (Fin d) (Fin d) ℝ)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosSemidef) (m : ℕ) :
    IsLeftSqrtFactor (G ^ m * CFC.sqrt S₀) (stationaryCov G S₀ m) := by
  rw [isLeftSqrtFactor_iff, stationaryCov_def, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt S₀),
    (isLeftSqrtFactor_iff _ _).mp (isLeftSqrtFactor_cfc_sqrt hS₀), ← Matrix.mul_assoc]
/-- Deterministic whitening identity $(G^m S_0^{1/2})^{-1}(x - x_m) = S_0^{-1/2}(x - x_0)$. -/
theorem inv_stationarySqrt_error_eq {G S₀ : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G)
    (hS₀ : S₀.PosDef) {f x : EuclideanSpace ℝ (Fin d)} (hfp : IsFixedPointConsistent G f x)
    (x₀ : EuclideanSpace ℝ (Fin d)) (m : ℕ) :
    toEuclideanCLM (𝕜 := ℝ) (G ^ m * CFC.sqrt S₀)⁻¹ (x - stationaryIterate G f x₀ m) =
      toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) := by
  rw [stationaryIterate_error_eq hfp x₀ m,
    matrix_mul_inv_of_isUnit (hG.pow m) ((isLeftSqrtFactor_cfc_sqrt hS₀.posSemidef).isUnit hS₀),
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.mul_assoc,
    matrix_inv_mul_self (hG.pow m), Matrix.mul_one]
/-- Whitening $\mathcal{N}(x_0, S_0)$ (`S₀.PosDef`) by `(CFC.sqrt S₀)⁻¹` gives $N(0, I)$. -/
theorem multivariateGaussian_map_inv_cfc_sqrt_sub (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) :
    (multivariateGaussian x₀ S₀).map
      (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀)) = multivariateGaussian 0 1 := by
  rw [show (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀)) = fun x ↦
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ x + (-toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ x₀) from
      funext fun x ↦ by rw [map_sub, sub_eq_add_neg],
    multivariateGaussian_map_affine x₀ hS₀.posSemidef (CFC.sqrt S₀)⁻¹
      (-toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ x₀), add_neg_cancel,
    (isLeftSqrtFactor_cfc_sqrt hS₀.posSemidef).inv_mul_mul_inv_transpose hS₀]
/-- Strong calibration of a stationary linear method with nonsingular $G$, $S_0 \succ 0$, and
a.s. fixed-point consistency under $\mathcal{N}(x_0, S_0)$. -/
theorem isStronglyCalibratedNonsingular_stationary (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (A : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x) :
    IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (f b) x₀ m) (fun m _ ↦ stationaryCov G S₀ m) := by
  rw [isStronglyCalibratedNonsingular_iff]; intro m _
  have hpd := posDef_stationaryCov hS₀ hG m
  let Z := fun x ↦ x - stationaryIterate G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m
  have hae_Z : Z =ᵐ[multivariateGaussian x₀ S₀]
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) (G ^ m) (x - x₀) :=
    hfp.mono fun x hx ↦ stationaryIterate_error_eq hx x₀ m
  have hZ : AEMeasurable Z (multivariateGaussian x₀ S₀) :=
    ((toEuclideanCLM (𝕜 := ℝ) (G ^ m)).measurable.comp
      (measurable_id.sub measurable_const)).aemeasurable.congr hae_Z.symm
  refine ⟨fun _ ↦ hpd, (map_inv_sqrtFactor_eq_stdGaussian_iff (multivariateGaussian x₀ S₀) hZ hpd
    (isLeftSqrtFactor_pow_mul_cfc_sqrt G hS₀.posSemidef m)).mp ?_⟩
  have hae : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (G ^ m * CFC.sqrt S₀)⁻¹ (Z x)) =ᵐ[
      multivariateGaussian x₀ S₀] fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) :=
    hfp.mono fun x hx ↦ inv_stationarySqrt_error_eq hG hS₀ hx x₀ m
  rw [Measure.map_congr hae, multivariateGaussian_map_inv_cfc_sqrt_sub x₀ hS₀]
/-- Nonsingular strong calibration for $f(b) = (I_d - G) A^{-1} b$ when $A$ and $G$ are units. -/
theorem isStronglyCalibratedNonsingular_stationary_inv (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {A G : Matrix (Fin d) (Fin d) ℝ}
    (hA : IsUnit A) (hG : IsUnit G) :
    IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b) x₀ m)
      (fun m _ ↦ stationaryCov G S₀ m) :=
  isStronglyCalibratedNonsingular_stationary x₀ hS₀ A hG _
    (Filter.Eventually.of_forall fun _ ↦ isFixedPointConsistent_of_inv hA rfl rfl)
/-- Nonsingular strong calibration for stationary Richardson iteration. -/
theorem isStronglyCalibratedNonsingular_richardson (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (hG : IsUnit (richardsonG ω A)) :
    IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate (richardsonG ω A) (richardsonF ω b) x₀ m)
      (fun m _ ↦ stationaryCov (richardsonG ω A) S₀ m) :=
  isStronglyCalibratedNonsingular_stationary x₀ hS₀ A hG _
    (Filter.Eventually.of_forall fun _ ↦ isFixedPointConsistent_richardson ω rfl)
/-- Nonsingular strong calibration for damped Jacobi iteration. -/
theorem isStronglyCalibratedNonsingular_dampedJacobi (ω : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (hG : IsUnit (dampedJacobiG ω A)) :
    IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate (dampedJacobiG ω A) (dampedJacobiF ω A b) x₀ m)
      (fun m _ ↦ stationaryCov (dampedJacobiG ω A) S₀ m) :=
  isStronglyCalibratedNonsingular_stationary x₀ hS₀ A hG _
    (Filter.Eventually.of_forall fun _ ↦ isFixedPointConsistent_dampedJacobi ω rfl)
/-- Adapted square-root factor law for measurable $b$-dependent $G(b)$ and $f(b)$. -/
theorem stationary_bDependent_adaptedSqrt_law (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (A : Matrix (Fin d) (Fin d) ℝ)
    {G : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hG_meas : Measurable G)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf_meas : Measurable f)
    (h_ae : ∀ᵐ x ∂multivariateGaussian x₀ S₀, IsUnit (G (toEuclideanCLM (𝕜 := ℝ) A x)) ∧
      IsFixedPointConsistent (G (toEuclideanCLM (𝕜 := ℝ) A x))
        (f (toEuclideanCLM (𝕜 := ℝ) A x)) x) (m : ℕ) :
    Measurable (fun b ↦ stationaryIterate (G b) (f b) x₀ m) ∧
      Measurable (fun b ↦ stationaryCov (G b) S₀ m) ∧
      (∀ b, IsLeftSqrtFactor ((G b) ^ m * CFC.sqrt S₀) (stationaryCov (G b) S₀ m)) ∧
      (multivariateGaussian x₀ S₀).map (fun x ↦
        toEuclideanCLM (𝕜 := ℝ) ((G (toEuclideanCLM (𝕜 := ℝ) A x)) ^ m * CFC.sqrt S₀)⁻¹
          (x - stationaryIterate (G (toEuclideanCLM (𝕜 := ℝ) A x))
            (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m)) = multivariateGaussian 0 1 := by
  have hiter_meas : ∀ k, Measurable (fun b ↦ stationaryIterate (G b) (f b) x₀ k) := fun k ↦ by
    induction k with
    | zero => simpa only [stationaryIterate_zero] using measurable_const
    | succ k ih =>
      simp_rw [stationaryIterate_succ]
      exact ((by fun_prop : Continuous fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp)).measurable.comp (hG_meas.prodMk ih)).add hf_meas
  refine ⟨hiter_meas m, by
    simp_rw [stationaryCov_def]; exact (by fun_prop : Continuous fun M : Matrix (Fin d) (Fin d) ℝ ↦
      M ^ m * S₀ * (M ^ m)ᵀ).measurable.comp hG_meas,
    fun b ↦ isLeftSqrtFactor_pow_mul_cfc_sqrt (G b) hS₀.posSemidef m, ?_⟩
  have hae : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) ((G (toEuclideanCLM (𝕜 := ℝ) A x)) ^ m *
      CFC.sqrt S₀)⁻¹ (x - stationaryIterate (G (toEuclideanCLM (𝕜 := ℝ) A x))
        (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m)) =ᵐ[multivariateGaussian x₀ S₀]
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) :=
    h_ae.mono fun x ⟨hGu, hfp⟩ ↦ inv_stationarySqrt_error_eq hGu hS₀ hfp x₀ m
  rw [Measure.map_congr hae, multivariateGaussian_map_inv_cfc_sqrt_sub x₀ hS₀]
private lemma gaussianReal_zero_one_abs_ne {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω → ℝ) (hg : Measurable g) : μ.map (fun x ↦ |g x|) ≠ gaussianReal 0 1 := by
  intro heq; have hmg : Measurable fun x ↦ |g x| := continuous_abs.measurable.comp hg
  have h0 : (gaussianReal 0 1) (Set.Iio (0 : ℝ)) = 0 := by
    rw [← heq, Measure.map_apply hmg measurableSet_Iio,
      show (fun x ↦ |g x|) ⁻¹' Set.Iio 0 = ∅ by ext; simp [abs_nonneg], measure_empty]
  have hp : (gaussianReal 0 1) (Set.Ioi (0 : ℝ)) = 0 := by
    rw [← (by simpa using TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 (-1) :
        (gaussianReal 0 1).map (fun t : ℝ ↦ 0 + (-1 : ℝ) * t) = gaussianReal 0 1),
      Measure.map_apply (by fun_prop) measurableSet_Ioi,
      show (fun t : ℝ ↦ 0 + (-1 : ℝ) * t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp, h0]
  have hs : (gaussianReal 0 1) ({(0 : ℝ)} : Set ℝ) = 0 := by
    rw [gaussianReal_apply_eq_integral 0 one_ne_zero,
      MeasureTheory.setIntegral_measure_zero _ Real.volume_singleton, ENNReal.ofReal_zero]
  have h1 := (measure_mono (μ := gaussianReal 0 1) (fun t _ ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht; exacts [.inl (.inl ht), .inl (.inr rfl), .inr ht] :
      (Set.univ : Set ℝ) ⊆ Set.Iio 0 ∪ {(0 : ℝ)} ∪ Set.Ioi 0)).trans
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  rw [measure_univ, h0, hs, hp, add_zero, add_zero] at h1
  exact zero_ne_one (le_antisymm h1 zero_le_one).symm
/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` with measurable $b$-dependent contractive $G(b)$,
constant $\Sigma_1(b) = \tfrac{1}{4} I_2$, and exact fixed points failing strong calibration. -/
theorem exists_counterexample_uq_g_nonsingular_bDependent :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : EuclideanSpace ℝ (Fin 2))
      (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ S₀.PosDef ∧ Measurable G ∧ Measurable f ∧ (∀ b, IsUnit (G b)) ∧
      (∀ b, ‖toEuclideanCLM (𝕜 := ℝ) (G b)‖ < 1) ∧
      (∀ x, IsFixedPointConsistent (G (toEuclideanCLM (𝕜 := ℝ) A x))
        (f (toEuclideanCLM (𝕜 := ℝ) A x)) x) ∧
      (∀ b, stationaryCov (G b) S₀ 1 = (1 / 4 : ℝ) • 1) ∧
      (∀ L : Matrix (Fin 2) (Fin 2) ℝ, IsLeftSqrtFactor L ((1 / 4 : ℝ) • 1) →
        (multivariateGaussian x₀ S₀).map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
          (x - stationaryIterate (G (toEuclideanCLM (𝕜 := ℝ) A x))
            (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ 1)) ≠ multivariateGaussian 0 1) ∧
      ¬ IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
          (fun m b ↦ stationaryIterate (G b) (f b) x₀ m) (fun m b ↦ stationaryCov (G b) S₀ m) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1; let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun b ↦ if 1 ≤ b.ofLp 0 then 1 / 2 else -1 / 2
  let G : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun b ↦ s b • 1
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun b ↦
    toEuclideanCLM (𝕜 := ℝ) (1 - G b) b
  have hG_meas : Measurable G := (by fun_prop :
    Continuous fun c : ℝ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).measurable.comp (Measurable.ite
      (measurableSet_Ici.preimage ((measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)))
      measurable_const measurable_const)
  have hf_meas : Measurable f := (by fun_prop : Continuous fun p :
    Matrix (Fin 2) (Fin 2) ℝ × EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ((1 - p.1) *ᵥ p.2.ofLp)).measurable.comp (hG_meas.prodMk measurable_id)
  have hG_unit : ∀ b, IsUnit (G b) := fun b ↦ by
    have hs_ne : s b ≠ 0 := by dsimp [s]; split_ifs <;> norm_num
    exact ⟨⟨s b • 1, (s b)⁻¹ • 1, by simp [smul_smul, hs_ne], by simp [smul_smul, hs_ne]⟩, rfl⟩
  have hG_norm : ∀ b, ‖toEuclideanCLM (𝕜 := ℝ) (G b)‖ < 1 := fun b ↦ by
    have hs_abs : |s b| = 1 / 2 := by dsimp [s]; split_ifs <;> norm_num
    have h1 : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    rw [map_smul, map_one, norm_smul, Real.norm_eq_abs, hs_abs]; linarith
  have hfp : ∀ x, IsFixedPointConsistent (G (toEuclideanCLM (𝕜 := ℝ) A x))
      (f (toEuclideanCLM (𝕜 := ℝ) A x)) x := fun x ↦ by simp [A, f, isFixedPointConsistent_iff]
  have hcov1 : ∀ b, stationaryCov (G b) S₀ 1 = (1 / 4 : ℝ) • 1 := fun b ↦ by
    have hs_sq : s b * s b = 1 / 4 := by dsimp [s]; split_ifs <;> norm_num
    rw [stationaryCov_def, pow_one, Matrix.mul_one]; dsimp [G]; ext i j; simp [← mul_assoc, hs_sq]
  have hpd_q : ((1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef).smul (by norm_num : (0 : ℝ) < 1 / 4)
  have hno_L : ∀ L : Matrix (Fin 2) (Fin 2) ℝ, IsLeftSqrtFactor L ((1 / 4 : ℝ) • 1) →
      (multivariateGaussian x₀ S₀).map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
        (x - stationaryIterate (G (toEuclideanCLM (𝕜 := ℝ) A x))
          (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ 1)) ≠ multivariateGaussian 0 1 := by
    intro L hL hmap; let Q := (2 : ℝ) • L
    have hQ_orth : Q * Qᵀ = 1 := by
      simp only [Q, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
        (isLeftSqrtFactor_iff L _).mp hL, smul_smul]; norm_num
    have hQL : Q * L⁻¹ = (2 : ℝ) • 1 := by
      simp only [Q, Matrix.smul_mul, matrix_mul_inv_self (hL.isUnit hpd_q)]
    let Z := fun x ↦ x - stationaryIterate (G (toEuclideanCLM (𝕜 := ℝ) A x))
      (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ 1
    have hZ_eq : ∀ x, Z x = toEuclideanCLM (𝕜 := ℝ) (G x) (x - x₀) := fun x ↦ by
      have hAx : toEuclideanCLM (𝕜 := ℝ) A x = x := by simp [A]
      dsimp only [Z]
      rw [hAx, stationaryIterate_error_eq (by simpa [hAx] using hfp x) x₀ 1, pow_one]
    have hZ_meas : Measurable Z := by
      rw [show Z = fun x ↦ WithLp.toLp 2 (G x *ᵥ (x - x₀).ofLp) from funext hZ_eq]
      exact (by fun_prop : Continuous fun p : Matrix (Fin 2) (Fin 2) ℝ × EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 (p.1 *ᵥ (p.2 - x₀).ofLp)).measurable.comp (hG_meas.prodMk measurable_id)
    let proj0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v.ofLp 0
    have hproj_meas : Measurable proj0 := (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)
    have hpush0 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν.map proj0)
      (by rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap,
        multivariateGaussian_zero_one_map_orthogonal hQ_orth] : (multivariateGaussian x₀ S₀).map
          (toEuclideanCLM (𝕜 := ℝ) Q ∘ fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹ (Z x)) =
          multivariateGaussian 0 1)
    rw [Measure.map_map hproj_meas (by fun_prop), show (proj0 ∘ (toEuclideanCLM (𝕜 := ℝ) Q ∘
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹ (Z x))) = fun x ↦ |x.ofLp 0 - 1| by
      funext x; dsimp only [Function.comp_apply]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hQL, hZ_eq x]
      dsimp only [G, proj0, s]; split_ifs <;> simp only [map_smul, map_one, smul_apply,
        one_apply_eq_self, ofLp_smul, ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, x₀,
        Matrix.cons_val_zero]
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring,
      show (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map proj0 = gaussianReal 0 1 by
        rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
          Measure.map_map hproj_meas (WithLp.measurable_toLp 2 _)]
        simpa [proj0, Function.comp_def] using
          (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) 0).map_eq]
      at hpush0
    exact gaussianReal_zero_one_abs_ne (multivariateGaussian x₀ S₀) (fun x ↦ x.ofLp 0 - 1)
      (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0 - 1) hpush0
  refine ⟨A, x₀, S₀, G, f, isUnit_one, Matrix.PosDef.one, hG_meas, hf_meas, hG_unit, hG_norm,
    hfp, hcov1, hno_L, fun hcal ↦ ?_⟩
  obtain ⟨_, hmap1⟩ := (isStronglyCalibratedNonsingular_iff _ _ _ _).mp hcal 1 Nat.one_pos
  simp only [hcov1] at hmap1
  exact hno_L (CFC.sqrt ((1 / 4 : ℝ) • 1)) (isLeftSqrtFactor_cfc_sqrt hpd_q.posSemidef) hmap1
end NonsingularStrongCalibration

/-! ### 3. Singular Strong Calibration and Diagonalizable Stationary Methods -/
/-- Singular strong calibration ($0 < r < d$) for $b$-independent covariance `covSeq m`. -/
def IsStronglyCalibratedSingular {d r : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < r ∧ r < d ∧ ∀ m > 0, (covSeq m).PosSemidef ∧ (covSeq m).rank = r ∧
    ∀ (R : Matrix (Fin d) (Fin r) ℝ) (N : Matrix (Fin d) (Fin (d - r)) ℝ),
      LinearMap.range R.mulVecLin = LinearMap.range (covSeq m).mulVecLin →
      LinearMap.range N.mulVecLin = LinearMap.ker (covSeq m).mulVecLin →
      (Rᵀ * covSeq m * R).PosDef ∧
      μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (Rᵀ * covSeq m * R))⁻¹
        (Rᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))) =
        multivariateGaussian 0 1 ∧
      (∀ᵐ x ∂μ₀, Nᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) = 0)
/-- Definitional unfolding of `IsStronglyCalibratedSingular`. -/
theorem isStronglyCalibratedSingular_def {d r : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq ↔
      0 < r ∧ r < d ∧ ∀ m > 0, (covSeq m).PosSemidef ∧ (covSeq m).rank = r ∧
        ∀ (R : Matrix (Fin d) (Fin r) ℝ) (N : Matrix (Fin d) (Fin (d - r)) ℝ),
          LinearMap.range R.mulVecLin = LinearMap.range (covSeq m).mulVecLin →
          LinearMap.range N.mulVecLin = LinearMap.ker (covSeq m).mulVecLin →
          (Rᵀ * covSeq m * R).PosDef ∧ μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Rᵀ * covSeq m * R))⁻¹ (Rᵀ.toEuclideanLin
              (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))) = multivariateGaussian 0 1 ∧
          (∀ᵐ x ∂μ₀, Nᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) = 0) := by rfl
@[simp] theorem isStronglyCalibratedSingular_iff {d r : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq ↔
      0 < r ∧ r < d ∧ ∀ m > 0, (covSeq m).PosSemidef ∧ (covSeq m).rank = r ∧
        ∀ (R : Matrix (Fin d) (Fin r) ℝ) (N : Matrix (Fin d) (Fin (d - r)) ℝ),
          LinearMap.range R.mulVecLin = LinearMap.range (covSeq m).mulVecLin →
          LinearMap.range N.mulVecLin = LinearMap.ker (covSeq m).mulVecLin →
          (Rᵀ * covSeq m * R).PosDef ∧ μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ)
            (CFC.sqrt (Rᵀ * covSeq m * R))⁻¹ (Rᵀ.toEuclideanLin
              (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))) = multivariateGaussian 0 1 ∧
          (∀ᵐ x ∂μ₀, Nᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) = 0) := by rfl
private lemma isUnit_of_rank_eq_fin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hr : M.rank = d) :
    IsUnit M := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; change Function.Injective M.mulVecLin
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
  have hadd := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at hadd
  change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = d at hadd; omega
private lemma exists_isUnit_right_of_same_range {d s : ℕ} {B₀ B : Matrix (Fin d) (Fin s) ℝ}
    (hfin : Module.finrank ℝ (LinearMap.range B₀.mulVecLin) = s)
    (hrange : LinearMap.range B.mulVecLin = LinearMap.range B₀.mulVecLin) :
    ∃ C : Matrix (Fin s) (Fin s) ℝ, IsUnit C ∧ B = B₀ * C := by
  have hcol : ∀ j : Fin s, ∃ c : Fin s → ℝ, B₀ *ᵥ c = B *ᵥ Pi.single j 1 := fun j ↦ by
    have hj : B *ᵥ Pi.single j 1 ∈ LinearMap.range B.mulVecLin := ⟨Pi.single j 1, rfl⟩
    rw [hrange] at hj; exact LinearMap.mem_range.mp hj
  choose c hc using hcol; let C : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j ↦ c j i
  have hBC : B = B₀ * C := Matrix.ext_of_mulVec_single fun j ↦ by
    rw [← mulVec_mulVec, show C *ᵥ Pi.single j 1 = c j by ext i; rw [mulVec_single_one]; rfl, hc j]
  refine ⟨C, isUnit_of_rank_eq_fin (le_antisymm C.rank_le_width ?_), hBC⟩
  have h1 : Module.finrank ℝ (LinearMap.range (B₀ * C).mulVecLin) = s := by rw [← hBC, hrange, hfin]
  have hmap : Module.finrank ℝ (LinearMap.range (B₀ * C).mulVecLin) ≤
      Module.finrank ℝ (LinearMap.range C.mulVecLin) := by
    rw [mulVecLin_mul, LinearMap.range_comp]; exact Submodule.finrank_map_le _ _
  exact h1.symm.le.trans hmap
/-- Basis-independence of singular strong calibration across range and null-space bases $(R, N)$. -/
theorem isStronglyCalibratedSingular_of_basis {d r : ℕ} (hr_pos : 0 < r) (hr_lt : r < d)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hbasis : ∀ m > 0, (covSeq m).PosSemidef ∧ (covSeq m).rank = r ∧
      ∃ (R₀ : Matrix (Fin d) (Fin r) ℝ) (N₀ : Matrix (Fin d) (Fin (d - r)) ℝ),
        LinearMap.range R₀.mulVecLin = LinearMap.range (covSeq m).mulVecLin ∧
        LinearMap.range N₀.mulVecLin = LinearMap.ker (covSeq m).mulVecLin ∧
        (R₀ᵀ * covSeq m * R₀).PosDef ∧
        μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (R₀ᵀ * covSeq m * R₀))⁻¹
          (R₀ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))) =
          multivariateGaussian 0 1 ∧
        (∀ᵐ x ∂μ₀, N₀ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) = 0)) :
    IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq := by
  rw [isStronglyCalibratedSingular_iff]; refine ⟨hr_pos, hr_lt, fun m hm ↦ ?_⟩
  obtain ⟨hpsd, hrank, R₀, N₀, hR₀, hN₀, hpd₀, hmap₀, hnull₀⟩ := hbasis m hm
  refine ⟨hpsd, hrank, fun R N hR hN ↦ ?_⟩
  have hfinN₀ : Module.finrank ℝ (LinearMap.range N₀.mulVecLin) = d - r := by
    rw [hN₀]; have hadd := LinearMap.finrank_range_add_finrank_ker (covSeq m).mulVecLin
    rw [Module.finrank_fin_fun] at hadd
    change (covSeq m).rank + Module.finrank ℝ (LinearMap.ker (covSeq m).mulVecLin) = d at hadd
    omega
  obtain ⟨C, hC, rfl⟩ :=
    exists_isUnit_right_of_same_range (by rw [hR₀]; exact hrank) (hR.trans hR₀.symm)
  obtain ⟨C', _, rfl⟩ := exists_isUnit_right_of_same_range hfinN₀ (hN.trans hN₀.symm)
  have hcovC : (R₀ * C)ᵀ * covSeq m * (R₀ * C) = Cᵀ * (R₀ᵀ * covSeq m * R₀) * C := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have hpdC : ((R₀ * C)ᵀ * covSeq m * (R₀ * C)).PosDef :=
    hcovC ▸ posDef_transpose_mul_posDef_mul_of_injective hpd₀ (Matrix.mulVec_injective_of_isUnit hC)
  let L₀ := CFC.sqrt (R₀ᵀ * covSeq m * R₀); let L := Cᵀ * L₀
  have hL : IsLeftSqrtFactor L ((R₀ * C)ᵀ * covSeq m * (R₀ * C)) := by
    rw [isLeftSqrtFactor_iff, hcovC, show L * Lᵀ = Cᵀ * (L₀ * L₀ᵀ) * C by
      simp only [L, transpose_mul, transpose_transpose, Matrix.mul_assoc],
      (isLeftSqrtFactor_iff _ _).mp (isLeftSqrtFactor_cfc_sqrt hpd₀.posSemidef)]
  have hR₀Z : AEMeasurable (fun x ↦
      R₀ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) μ₀ :=
    aemeasurable_of_map_inv_sqrt_eq_stdGaussian μ₀
      ((isLeftSqrtFactor_cfc_sqrt hpd₀.posSemidef).isUnit hpd₀) hmap₀
  have hZ : AEMeasurable (fun x ↦
      (R₀ * C)ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) μ₀ := by
    rw [show (fun x ↦ (R₀ * C)ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) =
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) Cᵀ
          (R₀ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) by
      funext x
      change (R₀ * C)ᵀ.toEuclideanLin _ = Cᵀ.toEuclideanLin (R₀ᵀ.toEuclideanLin _)
      rw [transpose_mul, ← toEuclideanLin_comp_apply]]
    exact (toEuclideanCLM (𝕜 := ℝ) Cᵀ).measurable.comp_aemeasurable hR₀Z
  refine ⟨hpdC, (map_inv_sqrtFactor_eq_stdGaussian_iff μ₀ hZ hpdC hL).mp ?_, ?_⟩
  · have hCt : IsUnit Cᵀ := by
      obtain ⟨u, rfl⟩ := hC; exact ⟨⟨u.1ᵀ, (↑u⁻¹ : Matrix (Fin r) (Fin r) ℝ)ᵀ,
        by simp [← transpose_mul], by simp [← transpose_mul]⟩, rfl⟩
    rw [show (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
        ((R₀ * C)ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))) =
        fun x ↦ toEuclideanCLM (𝕜 := ℝ) L₀⁻¹
          (R₀ᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) by
      funext x; change L⁻¹.toEuclideanLin ((R₀ * C)ᵀ.toEuclideanLin _) = L₀⁻¹.toEuclideanLin _
      rw [toEuclideanLin_comp_apply, toEuclideanLin_comp_apply,
        matrix_mul_inv_of_isUnit hCt ((isLeftSqrtFactor_cfc_sqrt hpd₀.posSemidef).isUnit hpd₀),
        transpose_mul, show L₀⁻¹ * (Cᵀ)⁻¹ * (Cᵀ * R₀ᵀ) = L₀⁻¹ * R₀ᵀ by
          rw [Matrix.mul_assoc L₀⁻¹, ← Matrix.mul_assoc (Cᵀ)⁻¹,
            matrix_inv_mul_self hCt, Matrix.one_mul]]]
    exact hmap₀
  · exact hnull₀.mono fun x hx ↦ by rw [transpose_mul, ← toEuclideanLin_comp_apply, hx, map_zero]
/-- Singular strong calibration holds iff the whitened range projection is $\mathcal{N}(0, I_r)$
for every left square-root factor `L` of `Rᵀ * covSeq m * R`. -/
theorem isStronglyCalibratedSingular_iff_forall_sqrtFactor {d r : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq ↔
      0 < r ∧ r < d ∧ ∀ m > 0, (covSeq m).PosSemidef ∧ (covSeq m).rank = r ∧
        ∀ (R : Matrix (Fin d) (Fin r) ℝ) (N : Matrix (Fin d) (Fin (d - r)) ℝ),
          LinearMap.range R.mulVecLin = LinearMap.range (covSeq m).mulVecLin →
          LinearMap.range N.mulVecLin = LinearMap.ker (covSeq m).mulVecLin →
          (Rᵀ * covSeq m * R).PosDef ∧
          (∀ L : Matrix (Fin r) (Fin r) ℝ, IsLeftSqrtFactor L (Rᵀ * covSeq m * R) →
            μ₀.map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L⁻¹
              (Rᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))) =
              multivariateGaussian 0 1) ∧
          (∀ᵐ x ∂μ₀, Nᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) = 0) := by
  rw [isStronglyCalibratedSingular_iff]
  refine ⟨fun ⟨hr_pos, hr_lt, h⟩ ↦ ⟨hr_pos, hr_lt, fun m hm ↦ ?_⟩,
    fun ⟨hr_pos, hr_lt, h⟩ ↦ ⟨hr_pos, hr_lt, fun m hm ↦ ?_⟩⟩
  · obtain ⟨hpsd, hrank, hRN⟩ := h m hm
    refine ⟨hpsd, hrank, fun R N hR hN ↦ ?_⟩
    obtain ⟨hpd, hmap, hnull⟩ := hRN R N hR hN
    have hZ : AEMeasurable (fun x ↦
        Rᵀ.toEuclideanLin (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))) μ₀ :=
      aemeasurable_of_map_inv_sqrt_eq_stdGaussian μ₀
        ((isLeftSqrtFactor_cfc_sqrt hpd.posSemidef).isUnit hpd) hmap
    exact ⟨hpd, fun L hL ↦ (map_inv_sqrtFactor_eq_stdGaussian_iff μ₀ hZ hpd hL).mpr hmap, hnull⟩
  · obtain ⟨hpsd, hrank, hRN⟩ := h m hm
    refine ⟨hpsd, hrank, fun R N hR hN ↦ ?_⟩
    obtain ⟨hpd, hmapL, hnull⟩ := hRN R N hR hN
    exact ⟨hpd, hmapL _ (isLeftSqrtFactor_cfc_sqrt hpd.posSemidef), hnull⟩

/-! ### 4. Core Block Equations for Projected Covariances and Errors -/
namespace CoreBlockDecomp
variable {d r k : ℕ} {G : Matrix (Fin d) (Fin d) ℝ}

/-- Projected covariance factorization for $Y_1^\top \Sigma_m Y_1$ ($m > 0$). -/
theorem transpose_Y₁_mul_stationaryCov_mul_Y₁ (D : CoreBlockDecomp G r k)
    (S₀ : Matrix (Fin d) (Fin d) ℝ) {m : ℕ} (hm : 0 < m) : D.Y₁ᵀ * stationaryCov G S₀ m * D.Y₁ =
      (D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * (D.W₁ᵀ * S₀ * D.W₁) * (D.Ω₁₁ ^ m)ᵀ * (D.Y₁ᵀ * D.Y₁) := by
  rw [stationaryCov_def, D.pow_eq hm]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Left square-root factor $(Y_1^\top Y_1) \Omega_{11}^m (W_1^\top S_0 W_1)^{1/2}$. -/
theorem isLeftSqrtFactor_proj_stationaryCov (D : CoreBlockDecomp G r k)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) {m : ℕ} (hm : 0 < m) :
    IsLeftSqrtFactor ((D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))
      (D.Y₁ᵀ * stationaryCov G S₀ m * D.Y₁) := by
  rw [isLeftSqrtFactor_iff, D.transpose_Y₁_mul_stationaryCov_mul_Y₁ S₀ hm]
  have hB₀ := D.posDef_transpose_W₁_mul_posDef_mul_W₁ hS₀
  rw [show ((D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁)) *
      ((D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))ᵀ =
    (D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁) * (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))ᵀ) *
      (D.Ω₁₁ ^ m)ᵀ * (D.Y₁ᵀ * D.Y₁) by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc],
    (isLeftSqrtFactor_iff _ _).mp (isLeftSqrtFactor_cfc_sqrt hB₀.posSemidef)]
/-- Explicit inverse of $(Y_1^\top Y_1) \Omega_{11}^m (W_1^\top S_0 W_1)^{1/2}$. -/
theorem inv_proj_stationaryCov_sqrtFactor (D : CoreBlockDecomp G r k)
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (m : ℕ) :
    ((D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ =
      (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ m)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ := by
  have hB₀ := D.posDef_transpose_W₁_mul_posDef_mul_W₁ hS₀
  rw [matrix_mul_inv_of_isUnit (D.isUnit_transpose_Y₁_mul_Y₁.mul (D.isUnit_Ω₁₁.pow m))
      ((isLeftSqrtFactor_cfc_sqrt hB₀.posSemidef).isUnit hB₀),
    matrix_mul_inv_of_isUnit D.isUnit_transpose_Y₁_mul_Y₁ (D.isUnit_Ω₁₁.pow m), ← Matrix.mul_assoc]
/-- Fixed-point projection $W_1^\top x = \Omega_{11}^{-1} (Y_1^\top Y_1)^{-1} Y_1^\top (x - f)$. -/
theorem fixedPoint_W₁_of_Y₁ (D : CoreBlockDecomp G r k) {f x : EuclideanSpace ℝ (Fin d)}
    (hfp : IsFixedPointConsistent G f x) :
    D.W₁ᵀ *ᵥ x.ofLp = (D.Ω₁₁⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ * D.Y₁ᵀ) *ᵥ (x - f).ofLp := by
  rw [show (x - f).ofLp = (D.Y₁ * D.Ω₁₁ * D.W₁ᵀ) *ᵥ x.ofLp by
    rw [show x - f = toEuclideanCLM (𝕜 := ℝ) G x by rw [hfp.eq_sub]; abel, ← D.matrix_eq]; rfl,
    mulVec_mulVec]; congr 1; symm
  calc D.Ω₁₁⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ * D.Y₁ᵀ * (D.Y₁ * D.Ω₁₁ * D.W₁ᵀ)
      = D.Ω₁₁⁻¹ * ((D.Y₁ᵀ * D.Y₁)⁻¹ * (D.Y₁ᵀ * D.Y₁)) * D.Ω₁₁ * D.W₁ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (D.Ω₁₁⁻¹ * D.Ω₁₁) * D.W₁ᵀ := by
      rw [matrix_inv_mul_self D.isUnit_transpose_Y₁_mul_Y₁, Matrix.mul_one, Matrix.mul_assoc]
    _ = D.W₁ᵀ := by rw [matrix_inv_mul_self D.isUnit_Ω₁₁, Matrix.one_mul]
/-- Fixed-point projection $W_1^\top x = \Omega_{11}^{-1} W_1^\top (x - f)$. -/
theorem fixedPoint_W₁ (D : CoreBlockDecomp G r k) {f x : EuclideanSpace ℝ (Fin d)}
    (hfp : IsFixedPointConsistent G f x) : D.W₁ᵀ *ᵥ x.ofLp = (D.Ω₁₁⁻¹ * D.W₁ᵀ) *ᵥ (x - f).ofLp := by
  rw [show (x - f).ofLp = G *ᵥ x.ofLp by
    rw [show x - f = toEuclideanCLM (𝕜 := ℝ) G x by rw [hfp.eq_sub]; abel]; rfl,
    mulVec_mulVec, Matrix.mul_assoc, D.transpose_W₁_mul_self, ← Matrix.mul_assoc,
    matrix_inv_mul_self D.isUnit_Ω₁₁, Matrix.one_mul]
/-- Range-whitened error identity for $m > 0$ along $Y_1^\top (x - x_m)$. -/
theorem proj_range_error_eq (D : CoreBlockDecomp G r k) (S₀ : Matrix (Fin d) (Fin d) ℝ)
    {f x : EuclideanSpace ℝ (Fin d)} (hfp : IsFixedPointConsistent G f x)
    (x₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m) :
    ((CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ m)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ * D.Y₁ᵀ) *ᵥ
        (x - stationaryIterate G f x₀ m).ofLp =
      ((CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * D.W₁ᵀ) *ᵥ (x - x₀).ofLp := by
  rw [show (x - stationaryIterate G f x₀ m).ofLp = (D.Y₁ * D.Ω₁₁ ^ m * D.W₁ᵀ) *ᵥ (x - x₀).ofLp by
    rw [stationaryIterate_error_eq hfp x₀ m, D.pow_eq hm]; rfl, mulVec_mulVec]; congr 1
  rw [show (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ m)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ * D.Y₁ᵀ *
      (D.Y₁ * D.Ω₁₁ ^ m * D.W₁ᵀ) = (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * ((D.Ω₁₁ ^ m)⁻¹ *
      (((D.Y₁ᵀ * D.Y₁)⁻¹ * (D.Y₁ᵀ * D.Y₁)) * D.Ω₁₁ ^ m)) * D.W₁ᵀ by simp only [Matrix.mul_assoc],
    matrix_inv_mul_self D.isUnit_transpose_Y₁_mul_Y₁, Matrix.one_mul,
    matrix_inv_mul_self (D.isUnit_Ω₁₁.pow m), Matrix.mul_one]
/-- Null-space projection $W_2^\top (x - x_m) = W_2^\top (x - f)$ for $m > 0$. -/
theorem transpose_W₂_mulVec_sub_stationaryIterate (D : CoreBlockDecomp G r k)
    (f x x₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m) :
    D.W₂ᵀ *ᵥ (x - stationaryIterate G f x₀ m).ofLp = D.W₂ᵀ *ᵥ (x - f).ofLp := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hiter : (stationaryIterate G f x₀ (j + 1)).ofLp =
      G ^ (j + 1) *ᵥ x₀.ofLp + ((∑ i ∈ Finset.range j, G ^ (i + 1) *ᵥ f.ofLp) + f.ofLp) := by
    rw [stationaryIterate_eq_pow_add_geomSum, Finset.sum_range_succ', pow_zero, map_one,
      one_apply_eq_self]; simp only [ofLp_add, ofLp_sum, toEuclideanCLM_apply]; rfl
  rw [ofLp_sub, mulVec_sub, hiter, mulVec_add, mulVec_add, mulVec_mulVec,
    D.transpose_W₂_mul_pow (Nat.succ_pos j), zero_mulVec, zero_add, mulVec_sum,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [mulVec_mulVec, D.transpose_W₂_mul_pow (Nat.succ_pos i), zero_mulVec],
    zero_add, ← mulVec_sub, ← ofLp_sub]
/-- Null-space fixed-point equation $W_2^\top x = W_2^\top f$. -/
theorem fixedPoint_W₂ (D : CoreBlockDecomp G r k) {f x : EuclideanSpace ℝ (Fin d)}
    (hfp : IsFixedPointConsistent G f x) : D.W₂ᵀ *ᵥ x.ofLp = D.W₂ᵀ *ᵥ f.ofLp := by
  have h0 : D.W₂ᵀ *ᵥ (x - f).ofLp = 0 := by
    rw [show (x - f).ofLp = G *ᵥ x.ofLp by
      rw [show x - f = toEuclideanCLM (𝕜 := ℝ) G x by rw [hfp.eq_sub]; abel]; rfl,
      mulVec_mulVec, D.transpose_W₂_mul_self, zero_mulVec]
  rw [ofLp_sub, mulVec_sub] at h0; exact sub_eq_zero.mp h0
/-- Exact null-space error annihilation $W_2^\top (x - x_m) = 0$ for $m > 0$. -/
theorem proj_null_error_eq_zero (D : CoreBlockDecomp G r k) {f x : EuclideanSpace ℝ (Fin d)}
    (hfp : IsFixedPointConsistent G f x) (x₀ : EuclideanSpace ℝ (Fin d)) {m : ℕ} (hm : 0 < m) :
    D.W₂ᵀ *ᵥ (x - stationaryIterate G f x₀ m).ofLp = 0 := by
  rw [D.transpose_W₂_mulVec_sub_stationaryIterate f x x₀ hm, ofLp_sub, mulVec_sub,
    D.fixedPoint_W₂ hfp, sub_self]
end CoreBlockDecomp

/-! ### 5. Strong Calibration of Complex- and Real-Diagonalizable Stationary Methods -/
/-- Singular strong calibration for a stationary method with `CoreBlockDecomp G r (d - r)`. -/
theorem isStronglyCalibratedSingular_of_coreBlockDecomp {d r : ℕ} (hr_pos : 0 < r) (hr_lt : r < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ} (D : CoreBlockDecomp G r (d - r))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x) :
    IsStronglyCalibratedSingular (r := r) (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (f b) x₀ m) (stationaryCov G S₀) := by
  refine isStronglyCalibratedSingular_of_basis hr_pos hr_lt (multivariateGaussian x₀ S₀) A
    _ (stationaryCov G S₀) fun m hm ↦ ?_
  have hY₁_range : LinearMap.range D.Y₁.mulVecLin =
      LinearMap.range (stationaryCov G S₀ m).mulVecLin := by
    rw [stationaryCov_def]; exact (D.range_pow_mul_posDef_mul_transpose_pow hS₀ hm).symm
  have hW₂_ker : LinearMap.range D.W₂.mulVecLin =
      LinearMap.ker (stationaryCov G S₀ m).mulVecLin := by
    rw [stationaryCov_def]; exact (D.ker_pow_mul_posDef_mul_transpose_pow hS₀ hm).symm
  have hpdY₁ : (D.Y₁ᵀ * stationaryCov G S₀ m * D.Y₁).PosDef := by
    rw [stationaryCov_def]
    exact D.posDef_transpose_mul_cov_mul hS₀ hm (by rwa [← stationaryCov_def])
  let L_proj := (D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ m * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁)
  have hae_Z : (fun x ↦ D.Y₁ᵀ.toEuclideanLin
      (x - stationaryIterate G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m)) =ᵐ[
      multivariateGaussian x₀ S₀] fun x ↦
      D.Y₁ᵀ.toEuclideanLin (toEuclideanCLM (𝕜 := ℝ) (G ^ m) (x - x₀)) :=
    hfp.mono fun x hx ↦ by dsimp only; rw [stationaryIterate_error_eq hx x₀ m]
  have hZ : AEMeasurable (fun x ↦
      D.Y₁ᵀ.toEuclideanLin (x - stationaryIterate G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m))
      (multivariateGaussian x₀ S₀) :=
    (D.Y₁ᵀ.toEuclideanLin.toContinuousLinearMap.measurable.comp
      ((toEuclideanCLM (𝕜 := ℝ) (G ^ m)).measurable.comp
        (measurable_id.sub measurable_const))).aemeasurable.congr hae_Z.symm
  refine ⟨posSemidef_stationaryCov G hS₀.posSemidef m, by
    rw [stationaryCov_def]; exact D.rank_pow_mul_posDef_mul_transpose_pow hS₀ hm,
    D.Y₁, D.W₂, hY₁_range, hW₂_ker, hpdY₁,
    (map_inv_sqrtFactor_eq_stdGaussian_iff (multivariateGaussian x₀ S₀) hZ hpdY₁
      (D.isLeftSqrtFactor_proj_stationaryCov hS₀ hm)).mp ?_, ?_⟩
  · let K : Matrix (Fin r) (Fin d) ℝ := (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * D.W₁ᵀ
    have hae : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L_proj⁻¹
        (D.Y₁ᵀ.toEuclideanLin (x - stationaryIterate G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ m))) =ᵐ[
        multivariateGaussian x₀ S₀] fun x ↦ K.toEuclideanLin (x - x₀) := by
      filter_upwards [hfp] with x hx
      change L_proj⁻¹.toEuclideanLin (D.Y₁ᵀ.toEuclideanLin _) = K.toEuclideanLin (x - x₀)
      rw [toEuclideanLin_comp_apply, D.inv_proj_stationaryCov_sqrtFactor hS₀ m]
      ext i; exact congrFun (D.proj_range_error_eq S₀ hx x₀ hm) i
    rw [Measure.map_congr hae, show (fun x : EuclideanSpace ℝ (Fin d) ↦ K.toEuclideanLin (x - x₀)) =
      fun x ↦ K.toEuclideanLin x + (-K.toEuclideanLin x₀) by funext x; rw [map_sub, sub_eq_add_neg]]
    have hB₀ := D.posDef_transpose_W₁_mul_posDef_mul_W₁ hS₀
    rw [multivariateGaussian_map_toEuclideanLin_add x₀ hS₀.posSemidef K (-K.toEuclideanLin x₀),
      add_neg_cancel, show K * S₀ * Kᵀ = (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.W₁ᵀ * S₀ * D.W₁) *
        ((CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹)ᵀ by
        simp only [K, transpose_mul, transpose_transpose, Matrix.mul_assoc],
      (isLeftSqrtFactor_cfc_sqrt hB₀.posSemidef).inv_mul_mul_inv_transpose hB₀]
  · exact hfp.mono fun x hx ↦ by ext i; exact congrFun (D.proj_null_error_eq_zero hx x₀ hm) i
/-- Singular strong calibration ($0 < \mathrm{rank}(G) < d$) for complex-diagonalizable $G$. -/
theorem isStronglyCalibratedSingular_of_isComplexDiagonalizable {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x)
    (hG_diag : IsComplexDiagonalizable G) (hr_pos : 0 < G.rank) (hr_lt : G.rank < d) :
    IsStronglyCalibratedSingular (r := G.rank) (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (f b) x₀ m) (stationaryCov G S₀) := by
  obtain ⟨_, _, _, _, _, _, D, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_realJordanForm_of_isComplexDiagonalizable hG_diag
  exact isStronglyCalibratedSingular_of_coreBlockDecomp hr_pos hr_lt x₀ hS₀ A D f hfp
/-- Singular strong calibration ($0 < \mathrm{rank}(G) < d$) for real-diagonalizable `G`. -/
theorem isStronglyCalibratedSingular_of_isDiagonalizable {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x)
    (hG_diag : G.IsDiagonalizable) (hr_pos : 0 < G.rank) (hr_lt : G.rank < d) :
    IsStronglyCalibratedSingular (r := G.rank) (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (f b) x₀ m) (stationaryCov G S₀) :=
  isStronglyCalibratedSingular_of_isComplexDiagonalizable x₀ hS₀ A f hfp
    (IsDiagonalizable.isComplexDiagonalizable hG_diag) hr_pos hr_lt
/-- Unified strong calibration predicate across $0 < r \le d$ for $b$-independent covariances. -/
def IsStronglyCalibratedGaussian {d r : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (0 < r ∧ r = d ∧ IsStronglyCalibratedNonsingular μ₀ A meanSeq (fun m _ ↦ covSeq m)) ∨
    IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq
/-- Definitional unfolding of `IsStronglyCalibratedGaussian`. -/
theorem isStronglyCalibratedGaussian_def {d r : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedGaussian (r := r) μ₀ A meanSeq covSeq ↔
      (0 < r ∧ r = d ∧ IsStronglyCalibratedNonsingular μ₀ A meanSeq (fun m _ ↦ covSeq m)) ∨
        IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq := by rfl
@[simp] theorem isStronglyCalibratedGaussian_iff {d r : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ)
    (meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (covSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) :
    IsStronglyCalibratedGaussian (r := r) μ₀ A meanSeq covSeq ↔
      (0 < r ∧ r = d ∧ IsStronglyCalibratedNonsingular μ₀ A meanSeq (fun m _ ↦ covSeq m)) ∨
        IsStronglyCalibratedSingular (r := r) μ₀ A meanSeq covSeq := by rfl
/-- Unified strong calibration across $0 < \mathrm{rank}(G) \le d$ for complex-diagonalizable $G$.
-/
theorem isStronglyCalibratedGaussian_of_isComplexDiagonalizable {d : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin d) (Fin d) ℝ}
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent G (f (toEuclideanCLM (𝕜 := ℝ) A x)) x)
    (hG_diag : IsComplexDiagonalizable G) (hr_pos : 0 < G.rank) :
    IsStronglyCalibratedGaussian (r := G.rank) (multivariateGaussian x₀ S₀) A
      (fun m b ↦ stationaryIterate G (f b) x₀ m) (stationaryCov G S₀) := by
  rw [isStronglyCalibratedGaussian_iff]
  rcases Nat.eq_or_lt_of_le G.rank_le_width with hr_eq | hr_lt
  · exact Or.inl ⟨hr_pos, hr_eq, isStronglyCalibratedNonsingular_stationary x₀ hS₀ A
      (isUnit_of_rank_eq_fin hr_eq) f hfp⟩
  · exact Or.inr (isStronglyCalibratedSingular_of_isComplexDiagonalizable x₀ hS₀ A f hfp
      hG_diag hr_pos hr_lt)
/-- Non-degenerate rank-2 witness on `EuclideanSpace ℝ (Fin 3)` for `exampleRotationFin3`. -/
theorem example_singular_complexDiagonalizable_calibrated_fin3 (x₀ : EuclideanSpace ℝ (Fin 3)) :
    IsUnit (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧ (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
    IsComplexDiagonalizable exampleRotationFin3 ∧ ¬ exampleRotationFin3.IsDiagonalizable ∧
    exampleRotationFin3.rank = 2 ∧ ‖toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3‖ < 1 ∧
    IsStronglyCalibratedSingular (r := 2)
      (multivariateGaussian x₀ (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1
      (fun m b ↦ stationaryIterate exampleRotationFin3
        (toEuclideanCLM (𝕜 := ℝ) (1 - exampleRotationFin3) b) x₀ m)
      (stationaryCov exampleRotationFin3 1) := by
  obtain ⟨hCD, hnRD, hrank, hr_pos, hr_lt⟩ := example_rank2_rotation_fin3
  have hle : ‖toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3‖ ≤ 3 / 4 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    have he0 : (@finSumFinEquiv 2 1).symm 0 = Sum.inl 0 := by decide
    have he1 : (@finSumFinEquiv 2 1).symm 1 = Sum.inl 1 := by decide
    have he2 : (@finSumFinEquiv 2 1).symm 2 = Sum.inr 0 := by decide
    let w := toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3 v
    have hw : ∀ i : Fin 3, w.ofLp i = ![1 / 2 * v.ofLp 0 + 1 / 2 * v.ofLp 1,
        -(1 / 2) * v.ofLp 0 + 1 / 2 * v.ofLp 1, 0] i := fun i ↦ by
      fin_cases i <;> (change (exampleRotationFin3 *ᵥ v.ofLp) _ = _) <;>
        simp [mulVec, dotProduct, Fin.sum_univ_three, exampleRotationFin3_def, he0, he1, he2]
    have hsq : ‖w‖ ^ 2 ≤ ((3 / 4 : ℝ) * ‖v‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
      change w.ofLp 0 ^ 2 + w.ofLp 1 ^ 2 + w.ofLp 2 ^ 2 ≤
        (3 / 4) ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2)
      rw [hw 0, hw 1, hw 2]; dsimp; nlinarith [sq_nonneg (v.ofLp 0 - v.ofLp 1),
        sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1), sq_nonneg (v.ofLp 2)]
    nlinarith [norm_nonneg w, norm_nonneg v]
  have hcal := isStronglyCalibratedSingular_of_isComplexDiagonalizable x₀ Matrix.PosDef.one
    (1 : Matrix (Fin 3) (Fin 3) ℝ) (toEuclideanCLM (𝕜 := ℝ) (1 - exampleRotationFin3))
    (Filter.Eventually.of_forall fun x ↦ by simp [isFixedPointConsistent_iff]) hCD hr_pos hr_lt
  rw [hrank] at hcal; exact ⟨isUnit_one, Matrix.PosDef.one, hCD, hnRD, hrank, by linarith, hcal⟩

/-! ### 6. Chi-Squared Z-Statistic Law and Non-Stationary Strong Calibration -/
/-- Squared Euclidean norm of `stdGaussian (EuclideanSpace ℝ (Fin d))` has law $\chi^2_d$. -/
theorem norm_sq_stdGaussian_eq_chiSquaredMeasure (d : ℕ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map (fun x ↦ ‖x‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (d : ℝ) := by
  have hpi := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) (1 : ℝ≥0)
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ WithLp.toLp 2 =
      fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := funext fun y ↦ by
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
    Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _), hcomp]
  simpa [Measure.map_id] using hpi
/-- Quadratic identity $\mathrm{weightedNorm}\ T^{-1}\ v^2 = \|T^{-1/2} v\|_2^2$ for
positive-definite $T$. -/
theorem weightedNorm_inv_sq_eq_norm_inv_cfc_sqrt_sq {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hT : T.PosDef) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.weightedNorm T⁻¹ v ^ 2 = ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt T)⁻¹ v‖ ^ 2 := by
  have hL := isLeftSqrtFactor_cfc_sqrt hT.posSemidef
  have hU := hL.isUnit hT
  let S : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt T)⁻¹
  have hS_inv : Sᵀ * S = T⁻¹ := by
    rw [show Sᵀ = S by simp [S, transpose_nonsing_inv, transpose_cfc_sqrt],
      ← matrix_mul_inv_of_isUnit hU hU, CFC.sqrt_mul_sqrt_self T hT.posSemidef.nonneg]
  rw [Matrix.weightedNorm_eq_norm_toEuclideanLin hS_inv v]
  rfl
/-- Nonsingular strong calibration implies the Mahalanobis $Z$-statistic is
$\chi^2_d$-distributed. -/
theorem zStatistic_stronglyCalibratedNonsingular {d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} {A : Matrix (Fin d) (Fin d) ℝ}
    {meanSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {covSeq : ℕ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hcal : IsStronglyCalibratedNonsingular μ₀ A meanSeq covSeq) {m : ℕ} (hm : 0 < m) :
    μ₀.map (fun x ↦ Matrix.weightedNorm (covSeq m (toEuclideanCLM (𝕜 := ℝ) A x))⁻¹
        (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) ^ 2) =
      TauCeti.Probability.chiSquaredMeasure (d : ℝ) := by
  obtain ⟨hpd, hwhite⟩ := (isStronglyCalibratedNonsingular_iff _ _ _ _).mp hcal m hm
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (covSeq m (toEuclideanCLM (𝕜 := ℝ) A x)))⁻¹
      (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x))
  have hg_aemeas : AEMeasurable g μ₀ := aemeasurable_of_map_eq_stdGaussian μ₀ hwhite
  rw [show (fun x ↦ Matrix.weightedNorm (covSeq m (toEuclideanCLM (𝕜 := ℝ) A x))⁻¹
        (x - meanSeq m (toEuclideanCLM (𝕜 := ℝ) A x)) ^ 2) =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2) ∘ g from funext fun x ↦
        weightedNorm_inv_sq_eq_norm_inv_cfc_sqrt_sq (hpd _) _,
    ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hg_aemeas, hwhite,
    norm_sq_stdGaussian_eq_chiSquaredMeasure]
/-- Concrete `Fin 2` counterexample showing that an asymmetric right square-root factor
`R₁ᵀ * R₁ = Σ₁` (`IsRightSqrtFactor R₁ (stationaryCov G S₀ 1)`) can fail whitening even for a
strongly calibrated stationary Richardson iteration (`A = I₂`, `ω = 1/2`, `S₀ = !![1, 1; 1, 2]`). -/
theorem exists_rightSqrtFactor_not_stdGaussian :
    ∃ (A G : Matrix (Fin 2) (Fin 2) ℝ) (S₀ R₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      IsUnit A ∧ IsUnit G ∧ ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1 ∧ S₀.PosDef ∧
      IsUnit R₁ ∧ IsRightSqrtFactor R₁ (stationaryCov G S₀ 1) ∧
      IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
        (fun m b ↦ stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹) b) x₀ m)
        (fun m _ ↦ stationaryCov G S₀ m) ∧
      (multivariateGaussian x₀ S₀).map (fun x ↦ toEuclideanCLM (𝕜 := ℝ) R₁⁻¹
        (x - stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹)
          (toEuclideanCLM (𝕜 := ℝ) A x)) x₀ 1)) ≠ multivariateGaussian 0 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let G : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let R₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let R₀inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
  let R₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • R₀
  let R₁inv : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • R₀inv
  have hR₀_mul : R₀ * R₀inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R₀, R₀inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hR₀_unit : IsUnit R₀ := isUnit_iff_exists_inv.mpr ⟨R₀inv, hR₀_mul⟩
  have hR₀S₀ : R₀ᵀ * R₀ = S₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R₀, S₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hS₀ : S₀.PosDef := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hR₀S₀).mp hR₀_unit
  have hG_unit : IsUnit G :=
    ⟨⟨(1 / 2 : ℝ) • 1, (2 : ℝ) • 1, by simp [smul_smul], by simp [smul_smul]⟩, rfl⟩
  have hG_norm : ‖toEuclideanCLM (𝕜 := ℝ) G‖ < 1 := by
    have h1 : ‖(1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
    dsimp [G]; rw [map_smul, map_one, norm_smul, Real.norm_eq_abs]; linarith
  have hR₁_mul : R₁ * R₁inv = 1 := by
    dsimp [R₁, R₁inv]; rw [Matrix.smul_mul, Matrix.mul_smul, hR₀_mul, smul_smul]; norm_num
  have hR₁_unit : IsUnit R₁ := isUnit_iff_exists_inv.mpr ⟨R₁inv, hR₁_mul⟩
  have hR₁_inv : R₁⁻¹ = R₁inv := Matrix.inv_eq_right_inv hR₁_mul
  have hcov1 : stationaryCov G S₀ 1 = (1 / 4 : ℝ) • S₀ := by
    rw [stationaryCov_def, pow_one]
    ext i j; simp [G]; ring
  have hR₁_right : IsRightSqrtFactor R₁ (stationaryCov G S₀ 1) := by
    rw [isRightSqrtFactor_iff, hcov1]
    ext i j; simp [R₁, ← hR₀S₀]; ring
  have hcal := isStronglyCalibratedNonsingular_stationary_inv (0 : EuclideanSpace ℝ (Fin 2))
    hS₀ isUnit_one hG_unit
  refine ⟨A, G, S₀, R₁, 0, isUnit_one, hG_unit, hG_norm, hS₀, hR₁_unit, hR₁_right, hcal, ?_⟩
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ toEuclideanCLM (𝕜 := ℝ) R₁⁻¹
      (x - stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹)
        (toEuclideanCLM (𝕜 := ℝ) A x)) 0 1)) =
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) R₀inv x := by
    funext x
    have herr : x - stationaryIterate G (toEuclideanCLM (𝕜 := ℝ) ((1 - G) * A⁻¹)
        (toEuclideanCLM (𝕜 := ℝ) A x)) 0 1 = toEuclideanCLM (𝕜 := ℝ) G x := by
      rw [stationaryIterate_error_eq (isFixedPointConsistent_of_inv isUnit_one rfl rfl) 0 1,
        pow_one, sub_zero]
    rw [herr, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, hR₁_inv]
    congr 1
    dsimp [R₁inv, G]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  rw [hfun, show (fun x : EuclideanSpace ℝ (Fin 2) ↦ toEuclideanCLM (𝕜 := ℝ) R₀inv x) =
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) R₀inv x + 0 from funext fun _ ↦ by simp,
    multivariateGaussian_map_affine 0 hS₀.posSemidef R₀inv 0, map_zero, zero_add]
  intro heq
  have hcov := congrArg TauCeti.covMatrix heq
  rw [TauCeti.Probability.covMatrix_multivariateGaussian 0
      (posSemidef_mul_mul_transpose hS₀.posSemidef R₀inv),
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one] at hcov
  have h01 := congrFun (congrFun hcov 0) 1
  simp [R₀inv, S₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01
/-- Nonsingular strong calibration for non-stationary linear methods with nonsingular
$\hat{G}_m$. -/
theorem isStronglyCalibratedNonsingular_nonStationary {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef) (A : Matrix (Fin d) (Fin d) ℝ)
    (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ) (hG : ∀ m > 0, IsUnit (nonStationaryGHat GSeq m))
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ k, ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x) :
    IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
      (fun m b ↦ nonStationaryIterate GSeq (fun k ↦ fSeq k b) m x₀)
      (fun m _ ↦ nonStationaryCov GSeq S₀ m) := by
  rw [isStronglyCalibratedNonsingular_iff]; intro m hm
  let M := nonStationaryGHat GSeq m; have hM := hG m hm
  have hpd : (nonStationaryCov GSeq S₀ m).PosDef := by
    simpa [nonStationaryCov_def, stationaryCov_def] using posDef_stationaryCov hS₀ hM 1
  have hL : IsLeftSqrtFactor (M * CFC.sqrt S₀) (nonStationaryCov GSeq S₀ m) := by
    simpa [nonStationaryCov_def, stationaryCov_def] using
      isLeftSqrtFactor_pow_mul_cfc_sqrt M hS₀.posSemidef 1
  have hfp_all : ∀ᵐ x ∂multivariateGaussian x₀ S₀, ∀ k,
      IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x :=
    ae_all_iff.mpr hfp
  have hae_Z : (fun x ↦ x - nonStationaryIterate GSeq
      (fun k ↦ fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) m x₀) =ᵐ[multivariateGaussian x₀ S₀]
      fun x ↦ toEuclideanCLM (𝕜 := ℝ) M (x - x₀) :=
    hfp_all.mono fun x hx ↦ nonStationaryIterate_error_eq GSeq _ m (fun k _ ↦ hx k) x₀
  have hZ : AEMeasurable (fun x ↦ x - nonStationaryIterate GSeq
      (fun k ↦ fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) m x₀) (multivariateGaussian x₀ S₀) :=
    ((toEuclideanCLM (𝕜 := ℝ) M).measurable.comp
      (measurable_id.sub measurable_const)).aemeasurable.congr hae_Z.symm
  refine ⟨fun _ ↦ hpd, (map_inv_sqrtFactor_eq_stdGaussian_iff _ hZ hpd hL).mp ?_⟩
  have hae : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) (M * CFC.sqrt S₀)⁻¹
      (x - nonStationaryIterate GSeq (fun k ↦ fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) m x₀)) =ᵐ[
      multivariateGaussian x₀ S₀] fun x ↦ toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S₀)⁻¹ (x - x₀) := by
    filter_upwards [hfp_all] with x hx
    rw [nonStationaryIterate_error_eq GSeq _ m (fun k _ ↦ hx k) x₀,
      matrix_mul_inv_of_isUnit hM ((isLeftSqrtFactor_cfc_sqrt hS₀.posSemidef).isUnit hS₀),
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      Matrix.mul_assoc, matrix_inv_mul_self hM, Matrix.mul_one]
  rw [Measure.map_congr hae, multivariateGaussian_map_inv_cfc_sqrt_sub x₀ hS₀]
/-- Singular strong calibration for non-stationary linear methods when each $\hat{G}_m$ is
complex-diagonalizable of fixed rank $0 < r < d$. -/
theorem isStronglyCalibratedSingular_nonStationary {d r : ℕ} (hr_pos : 0 < r) (hr_lt : r < d)
    (x₀ : EuclideanSpace ℝ (Fin d)) {S₀ : Matrix (Fin d) (Fin d) ℝ} (hS₀ : S₀.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (GSeq : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (hG_diag : ∀ m > 0, IsComplexDiagonalizable (nonStationaryGHat GSeq m))
    (hG_rank : ∀ m > 0, (nonStationaryGHat GSeq m).rank = r)
    (fSeq : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfp : ∀ k, ∀ᵐ x ∂multivariateGaussian x₀ S₀,
      IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x) :
    IsStronglyCalibratedSingular (r := r) (multivariateGaussian x₀ S₀) A
      (fun m b ↦ nonStationaryIterate GSeq (fun k ↦ fSeq k b) m x₀)
      (nonStationaryCov GSeq S₀) := by
  refine isStronglyCalibratedSingular_of_basis hr_pos hr_lt (multivariateGaussian x₀ S₀) A
    _ (nonStationaryCov GSeq S₀) fun m hm ↦ ?_
  let M := nonStationaryGHat GSeq m
  obtain ⟨_, _, _, _, _, _, D₀, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_realJordanForm_of_isComplexDiagonalizable (hG_diag m hm)
  have hr_eq : M.rank = r := hG_rank m hm
  let D : CoreBlockDecomp M r (d - r) := hr_eq ▸ D₀
  have hcov_eq : nonStationaryCov GSeq S₀ m = M ^ 1 * S₀ * (M ^ 1)ᵀ := by
    rw [nonStationaryCov_def, pow_one]
  refine ⟨posSemidef_nonStationaryCov GSeq hS₀.posSemidef m, by
    rw [hcov_eq]; exact D.rank_pow_mul_posDef_mul_transpose_pow hS₀ one_pos, D.Y₁, D.W₂,
    by rw [hcov_eq]; exact (D.range_pow_mul_posDef_mul_transpose_pow hS₀ one_pos).symm,
    by rw [hcov_eq]; exact (D.ker_pow_mul_posDef_mul_transpose_pow hS₀ one_pos).symm,
    (by
      rw [hcov_eq]; exact D.posDef_transpose_mul_cov_mul hS₀ one_pos
        (D.range_pow_mul_posDef_mul_transpose_pow hS₀ one_pos).symm), ?_, ?_⟩
  · have hcov_s : nonStationaryCov GSeq S₀ m = stationaryCov M S₀ 1 := by
      rw [nonStationaryCov_def, stationaryCov_def, pow_one]
    have hpdY₁ : (D.Y₁ᵀ * nonStationaryCov GSeq S₀ m * D.Y₁).PosDef := by
      rw [hcov_s, stationaryCov_def]
      exact D.posDef_transpose_mul_cov_mul hS₀ one_pos
        (D.range_pow_mul_posDef_mul_transpose_pow hS₀ one_pos).symm
    have hL : IsLeftSqrtFactor ((D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ 1 * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))
        (D.Y₁ᵀ * nonStationaryCov GSeq S₀ m * D.Y₁) := by
      rw [hcov_s]; exact D.isLeftSqrtFactor_proj_stationaryCov hS₀ one_pos
    have hfp_all : ∀ᵐ x ∂multivariateGaussian x₀ S₀, ∀ k,
        IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x :=
      ae_all_iff.mpr hfp
    have hae_Z : (fun x ↦ D.Y₁ᵀ.toEuclideanLin (x - nonStationaryIterate GSeq
        (fun k ↦ fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) m x₀)) =ᵐ[multivariateGaussian x₀ S₀]
        fun x ↦ D.Y₁ᵀ.toEuclideanLin (toEuclideanCLM (𝕜 := ℝ) M (x - x₀)) :=
      hfp_all.mono fun x hx ↦ by
        dsimp only
        rw [nonStationaryIterate_error_eq GSeq _ m (fun k _ ↦ hx k) x₀]
    have hZ : AEMeasurable (fun x ↦ D.Y₁ᵀ.toEuclideanLin (x - nonStationaryIterate GSeq
        (fun k ↦ fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) m x₀)) (multivariateGaussian x₀ S₀) :=
      (D.Y₁ᵀ.toEuclideanLin.toContinuousLinearMap.measurable.comp
        ((toEuclideanCLM (𝕜 := ℝ) M).measurable.comp
          (measurable_id.sub measurable_const))).aemeasurable.congr hae_Z.symm
    rw [← (map_inv_sqrtFactor_eq_stdGaussian_iff (multivariateGaussian x₀ S₀) hZ hpdY₁ hL)]
    let L_proj := (D.Y₁ᵀ * D.Y₁) * D.Ω₁₁ ^ 1 * CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁)
    let K : Matrix (Fin r) (Fin d) ℝ := (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * D.W₁ᵀ
    have hae : (fun x ↦ toEuclideanCLM (𝕜 := ℝ) L_proj⁻¹ (D.Y₁ᵀ.toEuclideanLin (x -
        nonStationaryIterate GSeq (fun k ↦ fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) m x₀))) =ᵐ[
        multivariateGaussian x₀ S₀] fun x ↦ K.toEuclideanLin (x - x₀) := by
      filter_upwards [hfp_all] with x hx
      change L_proj⁻¹.toEuclideanLin (D.Y₁ᵀ.toEuclideanLin _) = K.toEuclideanLin (x - x₀)
      rw [toEuclideanLin_comp_apply, D.inv_proj_stationaryCov_sqrtFactor hS₀ 1,
        nonStationaryIterate_error_eq GSeq _ m (fun k _ ↦ hx k) x₀]
      ext i
      change (((CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ 1)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ * D.Y₁ᵀ) *ᵥ
        (M *ᵥ (x - x₀).ofLp)) i = (K *ᵥ (x - x₀).ofLp) i
      have hM_id : (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ 1)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ *
          D.Y₁ᵀ * M = K := by
        calc (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ 1)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ *
              D.Y₁ᵀ * M
            = (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁ ^ 1)⁻¹ * (D.Y₁ᵀ * D.Y₁)⁻¹ *
              D.Y₁ᵀ * (D.Y₁ * D.Ω₁₁ * D.W₁ᵀ) := congrArg (_ * ·) D.matrix_eq
          _ = (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.Ω₁₁⁻¹ *
                (((D.Y₁ᵀ * D.Y₁)⁻¹ * (D.Y₁ᵀ * D.Y₁)) * D.Ω₁₁)) * D.W₁ᵀ := by
              rw [pow_one]; simp only [Matrix.mul_assoc]
          _ = K := by
            rw [matrix_inv_mul_self D.isUnit_transpose_Y₁_mul_Y₁, Matrix.one_mul,
              matrix_inv_mul_self D.isUnit_Ω₁₁, Matrix.mul_one]
      rw [mulVec_mulVec, hM_id]
    have hB₀ := D.posDef_transpose_W₁_mul_posDef_mul_W₁ hS₀
    rw [Measure.map_congr hae,
      show (fun x : EuclideanSpace ℝ (Fin d) ↦ K.toEuclideanLin (x - x₀)) =
        fun x ↦ K.toEuclideanLin x + (-K.toEuclideanLin x₀) by
          funext x; rw [map_sub, sub_eq_add_neg],
      multivariateGaussian_map_toEuclideanLin_add x₀ hS₀.posSemidef K (-K.toEuclideanLin x₀),
      add_neg_cancel, show K * S₀ * Kᵀ = (CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹ * (D.W₁ᵀ * S₀ * D.W₁) *
        ((CFC.sqrt (D.W₁ᵀ * S₀ * D.W₁))⁻¹)ᵀ by
        simp only [K, transpose_mul, transpose_transpose, Matrix.mul_assoc],
      (isLeftSqrtFactor_cfc_sqrt hB₀.posSemidef).inv_mul_mul_inv_transpose hB₀]
  · have hfp_all : ∀ᵐ x ∂multivariateGaussian x₀ S₀, ∀ k,
        IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x :=
      ae_all_iff.mpr hfp
    filter_upwards [hfp_all] with x hx
    ext i
    rw [nonStationaryIterate_error_eq GSeq _ m (fun k _ ↦ hx k) x₀]
    change (D.W₂ᵀ *ᵥ (M *ᵥ (x - x₀).ofLp)) i = 0
    rw [mulVec_mulVec, D.transpose_W₂_mul_self, zero_mulVec]; rfl

/-- Non-degenerate non-stationary nonsingular calibration witness on `EuclideanSpace ℝ (Fin 2)`.
-/
theorem example_nonStationary_nonsingular_fin2 (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ (A S₀ : Matrix (Fin 2) (Fin 2) ℝ) (GSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
      (fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      GSeq 0 ≠ GSeq 1 ∧ IsUnit A ∧ S₀.PosDef ∧
      (∀ m > 0, IsUnit (nonStationaryGHat GSeq m) ∧
        ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ < 1) ∧
      (∀ k x, IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x) ∧
      IsStronglyCalibratedNonsingular (multivariateGaussian x₀ S₀) A
        (fun m b ↦ nonStationaryIterate GSeq (fun k ↦ fSeq k b) m x₀)
        (fun m _ ↦ nonStationaryCov GSeq S₀ m) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let dStep : ℕ → Fin 2 → ℝ := fun k ↦ if Even k then ![1 / 2, 1 / 3] else ![1 / 3, 1 / 2]
  let GSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ Matrix.diagonal (dStep k)
  let fSeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun k b ↦
    toEuclideanCLM (𝕜 := ℝ) (1 - GSeq k) b
  have hS₀ : S₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG_ne : GSeq 0 ≠ GSeq 1 := by
    intro h; have h0 := congrFun (congrFun h 0) 0
    simp [GSeq, dStep] at h0
  have hd_pos : ∀ k i, 0 < dStep k i := fun k i ↦ by
    dsimp [dStep]; split_ifs <;> fin_cases i <;> norm_num
  have hd_le : ∀ k i, dStep k i ≤ 1 / 2 := fun k i ↦ by
    dsimp [dStep]; split_ifs <;> fin_cases i <;> norm_num
  have hGHat_diag : ∀ m : ℕ, ∃ d : Fin 2 → ℝ,
      (∀ i, 0 < d i) ∧ (∀ i, d i ≤ (1 / 2 : ℝ) ^ m) ∧
      nonStationaryGHat GSeq m = Matrix.diagonal d := by
    intro m; induction m with
    | zero =>
      refine ⟨1, fun _ ↦ zero_lt_one, fun _ ↦ by simp, ?_⟩
      rw [nonStationaryGHat_zero]; exact Matrix.diagonal_one.symm
    | succ m ih =>
      obtain ⟨d, hd_p, hd_l, hM⟩ := ih
      refine ⟨fun i ↦ dStep m i * d i, fun i ↦ mul_pos (hd_pos m i) (hd_p i), fun i ↦ ?_, ?_⟩
      · rw [pow_succ']
        exact mul_le_mul (hd_le m i) (hd_l i) (hd_p i).le (by norm_num)
      · rw [nonStationaryGHat_succ, hM, Matrix.diagonal_mul_diagonal]
  have hGHat_prop : ∀ m > 0, IsUnit (nonStationaryGHat GSeq m) ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ < 1 := by
    intro m hm
    obtain ⟨d, hd_p, hd_l, hM⟩ := hGHat_diag m
    have hunit : IsUnit (nonStationaryGHat GSeq m) := by
      rw [hM]
      refine ⟨⟨Matrix.diagonal d, Matrix.diagonal (fun i ↦ (d i)⁻¹), ?_, ?_⟩, rfl⟩ <;>
        · rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij; simp [(hd_p i).ne']
          · simp [hij]
    have hnorm : ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ ≤ (1 / 2 : ℝ) ^ m := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      have hv : ∀ i : Fin 2,
          (toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) v).ofLp i = d i * v.ofLp i :=
        fun i ↦ by rw [hM]; change (Matrix.diagonal d *ᵥ v.ofLp) i = _; rw [Matrix.mulVec_diagonal]
      have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      have hsq : ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) v‖ ^ 2 ≤
          ((1 / 2 : ℝ) ^ m * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        change (toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) v).ofLp 0 ^ 2 +
            (toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) v).ofLp 1 ^ 2 ≤
          ((1 / 2 : ℝ) ^ m) ^ 2 * (v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2)
        rw [hv 0, hv 1, mul_pow, mul_pow]
        have h0sq : d 0 ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 :=
          sq_le_sq' (by linarith [hd_p 0, hpow_nonneg]) (hd_l 0)
        have h1sq : d 1 ^ 2 ≤ ((1 / 2 : ℝ) ^ m) ^ 2 :=
          sq_le_sq' (by linarith [hd_p 1, hpow_nonneg]) (hd_l 1)
        have h0mul := mul_le_mul_of_nonneg_right h0sq (sq_nonneg (v.ofLp 0))
        have h1mul := mul_le_mul_of_nonneg_right h1sq (sq_nonneg (v.ofLp 1))
        linarith
      have hrhs_nonneg : 0 ≤ (1 / 2 : ℝ) ^ m * ‖v‖ := mul_nonneg hpow_nonneg (norm_nonneg v)
      nlinarith [norm_nonneg (toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m) v), hrhs_nonneg]
    have hpow_lt : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hm.ne'
    exact ⟨hunit, hnorm.trans_lt hpow_lt⟩
  have hfp : ∀ k x, IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x :=
    fun k x ↦ by simp [A, fSeq, isFixedPointConsistent_iff]
  exact ⟨A, S₀, GSeq, fSeq, hG_ne, isUnit_one, hS₀, hGHat_prop, hfp,
    isStronglyCalibratedNonsingular_nonStationary x₀ hS₀ A GSeq
      (fun m hm ↦ (hGHat_prop m hm).1) fSeq fun k ↦ Filter.Eventually.of_forall (hfp k)⟩

/-- Non-degenerate rank-2 non-stationary complex-diagonalizable calibration witness on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem example_nonStationary_singular_fin3 (x₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ (A S₀ : Matrix (Fin 3) (Fin 3) ℝ) (GSeq : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
      (fSeq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      GSeq 0 ≠ GSeq 1 ∧ IsUnit A ∧ S₀.PosDef ∧
      (∀ m > 0, IsComplexDiagonalizable (nonStationaryGHat GSeq m) ∧
        (nonStationaryGHat GSeq m).rank = 2 ∧
        ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ < 1) ∧
      (∀ k x, IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x) ∧
      IsStronglyCalibratedSingular (r := 2) (multivariateGaussian x₀ S₀) A
        (fun m b ↦ nonStationaryIterate GSeq (fun k ↦ fSeq k b) m x₀)
        (nonStationaryCov GSeq S₀) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := 1
  let S₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
  let c : ℕ → ℝ := fun k ↦ if Even k then 1 else 1 / 2
  let GSeq : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun k ↦ c k • exampleRotationFin3
  let fSeq : ℕ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun k b ↦
    toEuclideanCLM (𝕜 := ℝ) (1 - GSeq k) b
  have hS₀ : S₀.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hG_ne : GSeq 0 ≠ GSeq 1 := by
    intro h
    have he0 : (@finSumFinEquiv 2 1).symm 0 = Sum.inl 0 := by decide
    have h00 := congrFun (congrFun h 0) 0
    simp [GSeq, c, exampleRotationFin3_def, he0, realJordanBlock2_apply] at h00
  have hGHat_eq : ∀ m,
      nonStationaryGHat GSeq m = (∏ k ∈ Finset.range m, c k) • exampleRotationFin3 ^ m := by
    intro m; induction m with
    | zero => rw [nonStationaryGHat_zero, Finset.prod_range_zero, pow_zero, one_smul]
    | succ m ih =>
      rw [nonStationaryGHat_succ, ih, Finset.prod_range_succ, pow_succ']
      dsimp only [GSeq]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (c m)]
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; split_ifs <;> norm_num
  have hc_le : ∀ k, c k ≤ 1 := fun k ↦ by dsimp [c]; split_ifs <;> norm_num
  obtain ⟨hCD_rot, _, hrank_rot, _, _⟩ := example_rank2_rotation_fin3
  have hrot_norm : ‖toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3‖ < 1 :=
    (example_singular_complexDiagonalizable_calibrated_fin3 0).2.2.2.2.2.1
  have hCD_complex := isComplexDiagonalizable_iff_isComplexificationDiagonalizable.mp hCD_rot
  obtain ⟨P, d, hPd⟩ := Matrix.isComplexificationDiagonalizable_iff.mp hCD_complex
  obtain ⟨_, _, _, _, _, _, D₀, _, _, _, _, _, _, _, _, _, _⟩ :=
    exists_realJordanForm_of_isComplexDiagonalizable hCD_rot
  have hprod_le : ∀ n : ℕ, ∏ k ∈ Finset.range n, c k ≤ 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      nlinarith [hc_pos n, hc_le n]
  have hGHat_prop : ∀ m > 0, IsComplexDiagonalizable (nonStationaryGHat GSeq m) ∧
      (nonStationaryGHat GSeq m).rank = 2 ∧
      ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ < 1 := by
    intro m hm
    let α : ℝ := ∏ k ∈ Finset.range m, c k
    have hα_pos : 0 < α := Finset.prod_pos fun k _ ↦ hc_pos k
    have hα_le : α ≤ 1 := hprod_le m
    have hM_eq : nonStationaryGHat GSeq m = α • exampleRotationFin3 ^ m := hGHat_eq m
    have hpow_diag : ∀ k : ℕ,
        P⁻¹.1 * (exampleRotationFin3.map Complex.ofReal) ^ k * P.1 =
          Matrix.diagonal (fun i ↦ d i ^ k) := by
      intro k; induction k with
      | zero => simp [Matrix.diagonal_one]
      | succ k ih =>
        rw [pow_succ]
        calc P⁻¹.1 * ((exampleRotationFin3.map Complex.ofReal) ^ k *
              exampleRotationFin3.map Complex.ofReal) * P.1
            = (P⁻¹.1 * (exampleRotationFin3.map Complex.ofReal) ^ k * P.1) *
                (P⁻¹.1 * exampleRotationFin3.map Complex.ofReal * P.1) := by
              simp only [Matrix.mul_assoc, P.mul_inv_cancel_left]
          _ = Matrix.diagonal (fun i ↦ d i ^ k) * Matrix.diagonal d := by rw [ih, hPd]
          _ = Matrix.diagonal (fun i ↦ d i ^ (k + 1)) := by
              rw [Matrix.diagonal_mul_diagonal]; rfl
    have hCD_m : IsComplexDiagonalizable (nonStationaryGHat GSeq m) := by
      rw [isComplexDiagonalizable_iff_isComplexificationDiagonalizable,
        Matrix.isComplexificationDiagonalizable_iff]
      refine ⟨P, fun i ↦ (α : ℂ) * d i ^ m, ?_⟩
      have hmap_pow : ∀ k : ℕ, (exampleRotationFin3 ^ k).map Complex.ofReal =
          exampleRotationFin3.map Complex.ofReal ^ k := fun k ↦ by
        induction k with
        | zero => ext i j; by_cases hij : i = j <;> simp [hij]
        | succ k ih =>
          rw [pow_succ, pow_succ, ← ih]
          ext i j; simp [Matrix.mul_apply]
      rw [hM_eq, show (α • exampleRotationFin3 ^ m).map Complex.ofReal =
          (α : ℂ) • (exampleRotationFin3.map Complex.ofReal) ^ m by
        rw [← hmap_pow m]; ext i j; simp]
      rw [Matrix.mul_smul, Matrix.smul_mul, hpow_diag m]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hrank_m : (nonStationaryGHat GSeq m).rank = 2 := by
      rw [hM_eq]
      have hrange_smul : LinearMap.range (α • exampleRotationFin3 ^ m).mulVecLin =
          LinearMap.range (exampleRotationFin3 ^ m).mulVecLin := by
        ext y; constructor
        · rintro ⟨x, rfl⟩
          exact ⟨α • x, by
            ext i; change (exampleRotationFin3 ^ m *ᵥ (α • x)) i =
              ((α • exampleRotationFin3 ^ m) *ᵥ x) i
            rw [mulVec_smul, smul_mulVec]⟩
        · rintro ⟨x, rfl⟩
          exact ⟨α⁻¹ • x, by
            ext i; change ((α • exampleRotationFin3 ^ m) *ᵥ (α⁻¹ • x)) i =
              (exampleRotationFin3 ^ m *ᵥ x) i
            rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]⟩
      change Module.finrank ℝ (LinearMap.range (α • exampleRotationFin3 ^ m).mulVecLin) = 2
      rw [hrange_smul]
      exact (D₀.toPow hm).rank_eq.trans hrank_rot
    have hnorm_pow : ∀ k : ℕ, ‖toEuclideanCLM (𝕜 := ℝ) (exampleRotationFin3 ^ k)‖ ≤
        ‖toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3‖ ^ k := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, pow_zero, map_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by simp
      | succ k ih =>
        rw [pow_succ, pow_succ, map_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
    have hnorm_m : ‖toEuclideanCLM (𝕜 := ℝ) (nonStationaryGHat GSeq m)‖ < 1 := by
      rw [hM_eq, map_smul, norm_smul, Real.norm_of_nonneg hα_pos.le]
      have hpow_lt : ‖toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3‖ ^ m < 1 :=
        pow_lt_one₀ (norm_nonneg _) hrot_norm hm.ne'
      calc α * ‖toEuclideanCLM (𝕜 := ℝ) (exampleRotationFin3 ^ m)‖
          ≤ 1 * ‖toEuclideanCLM (𝕜 := ℝ) exampleRotationFin3‖ ^ m :=
            mul_le_mul hα_le (hnorm_pow m) (norm_nonneg _) zero_le_one
        _ < 1 := by simpa using hpow_lt
    exact ⟨hCD_m, hrank_m, hnorm_m⟩
  have hfp : ∀ k x, IsFixedPointConsistent (GSeq k) (fSeq k (toEuclideanCLM (𝕜 := ℝ) A x)) x :=
    fun k x ↦ by simp [A, fSeq, isFixedPointConsistent_iff]
  exact ⟨A, S₀, GSeq, fSeq, hG_ne, isUnit_one, hS₀, hGHat_prop, hfp,
    isStronglyCalibratedSingular_nonStationary (by norm_num) (by norm_num) x₀ hS₀ A GSeq
      (fun m hm ↦ (hGHat_prop m hm).1) (fun m hm ↦ (hGHat_prop m hm).2.1) fSeq
      fun k ↦ Filter.Eventually.of_forall (hfp k)⟩

end Papers.arxiv_2012_12615
