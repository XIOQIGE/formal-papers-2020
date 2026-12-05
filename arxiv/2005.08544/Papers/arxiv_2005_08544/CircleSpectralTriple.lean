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

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2005_08544.OperatorSystemSpectralTriple
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import PaperLib.Analysis.UnboundedOperator.Multiplication
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Circle Spectral Triple and Fejér Convolution

This module formalizes the base spectral triple `(C^∞(S¹), L²(S¹), -i d/dx)` of `S¹ = ℝ / 2πℤ`,
weak-`*` compatibility of its Connes metric (`AgreesWithWeakStar`), and the Fejér kernel and
first-moment convergence from Section 3.1 (eq. (2)) of Walter D. van Suijlekom, *Gromov--Hausdorff
convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`).

## Source correspondence

- `OpSystGHconvV6.tex`, Section 3.1 (`L335-426`, `arXiv:2005.08544`):
  - Equation (2): `circleSpectralTriple`, `circleDirac`, `circleOpSys`, `circleSmoothSubspace`.
  - Lipschitz comparison (`[C89, Prop. 1]`): `norm_sub_le_norm_circleDeriv_mul_dist`,
    `lipSeminorm_circleSpectralTriple_eq_sSup`, `circleSpectralTriple_agreesWithWeakStar`.
  - Fejér kernel `F_n`, convolution `F_n * f`, and `γ_n → 0`: `circleFejerKernel`,
    `circleFejerConv`, `circleFejerFirstMoment`, `tendsto_circleFejerFirstMoment`,
    `norm_sub_circleFejerConv_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Topology
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Base Circle Space and Multiplication Operator System -/

section MultiplicationAlgebra

/-- The circle `S¹ = ℝ / (2πℤ)` with its geodesic quotient metric. -/
abbrev CircleSpace : Type := AddCircle (2 * Real.pi)

/-- The Hilbert space `L²(S¹, dθ / 2π)` equipped with normalized Haar probability measure. -/
abbrev CircleH : Type := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi))

private abbrev circleHaar : Measure CircleSpace := AddCircle.haarAddCircle (T := 2 * Real.pi)

private def toLinf (f : C(CircleSpace, ℂ)) : Lp ℂ (⊤ : ℝ≥0∞) circleHaar :=
  ContinuousMap.toLp (E := ℂ) (⊤ : ℝ≥0∞) circleHaar ℂ f

private lemma coeFn_toLinf (f : C(CircleSpace, ℂ)) : toLinf f =ᵐ[circleHaar] f :=
  ContinuousMap.coeFn_toLp (E := ℂ) (p := (⊤ : ℝ≥0∞)) (𝕜 := ℂ) circleHaar f

private lemma toLinf_one : toLinf (1 : C(CircleSpace, ℂ)) = 1 := by
  rw [show (1 : Lp ℂ (⊤ : ℝ≥0∞) circleHaar) = algebraMap ℂ _ 1 from (map_one _).symm,
    MeasureTheory.Lp.algebraMap_eq_const]
  refine Lp.ext ?_
  filter_upwards [coeFn_toLinf (1 : C(CircleSpace, ℂ)),
    Lp.coeFn_const (⊤ : ℝ≥0∞) circleHaar (1 : ℂ)] with x hx₁ hx₂
  simpa using hx₁.trans hx₂.symm

private lemma toLinf_mul (f g : C(CircleSpace, ℂ)) : toLinf (f * g) = toLinf f * toLinf g := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLinf (f * g), coeFn_toLinf f, coeFn_toLinf g,
    MeasureTheory.Lp.coeFn_mul (toLinf f) (toLinf g)] with x hfg hf hg hmul
  rw [hfg, hmul, Pi.mul_apply, hf, hg]; rfl

private lemma toLinf_star (f : C(CircleSpace, ℂ)) : toLinf (star f) = star (toLinf f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_toLinf (star f), coeFn_toLinf f,
    MeasureTheory.Lp.coeFn_star (toLinf f)] with x hsf hf hst
  rw [hsf, hst, Pi.star_apply, hf]; rfl

/-- Faithful `⋆`-algebra representation `C(S¹) →⋆ₐ[ℂ] B(L²(S¹))` by pointwise multiplication. -/
def circleOpMul : C(CircleSpace, ℂ) →⋆ₐ[ℂ] (CircleH →L[ℂ] CircleH) where
  toFun f := MeasureTheory.Lp.multiplicationOperator (toLinf f)
  map_one' := by
    rw [toLinf_one, show (1 : Lp ℂ (⊤ : ℝ≥0∞) circleHaar) = algebraMap ℂ _ 1 from
        (map_one _).symm, MeasureTheory.Lp.multiplicationOperator_algebraMap, one_smul]
    rfl
  map_mul' f g := by
    rw [toLinf_mul, ← MeasureTheory.Lp.multiplicationOperator_comp_multiplicationOperator]; rfl
  map_zero' := by simp [toLinf]
  map_add' f g := by simp [toLinf, map_add]
  commutes' c := by
    have hsm : toLinf (algebraMap ℂ C(CircleSpace, ℂ) c) =
        algebraMap ℂ (Lp ℂ (⊤ : ℝ≥0∞) circleHaar) c := by
      rw [Algebra.algebraMap_eq_smul_one, show toLinf (c • 1) = c • toLinf 1 from map_smul _ c 1,
        toLinf_one, ← Algebra.algebraMap_eq_smul_one]
    rw [hsm, MeasureTheory.Lp.multiplicationOperator_algebraMap]; rfl
  map_star' f := by rw [toLinf_star, ← MeasureTheory.Lp.adjoint_multiplicationOperator]; rfl

theorem circleOpMul_def (f : C(CircleSpace, ℂ)) :
    circleOpMul f = MeasureTheory.Lp.multiplicationOperator
      (ContinuousMap.toLp (⊤ : ℝ≥0∞) (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ f) := by
  rfl

@[simp]
theorem circleOpMul_apply_ae (f : C(CircleSpace, ℂ)) (ψ : CircleH) :
    circleOpMul f ψ =ᵐ[AddCircle.haarAddCircle (T := 2 * Real.pi)] fun x ↦ f x * ψ x := by
  change MeasureTheory.Lp.multiplicationOperator (toLinf f) ψ =ᵐ[circleHaar] _
  filter_upwards [MeasureTheory.Lp.multiplicationOperator_ae (toLinf f) ψ,
    coeFn_toLinf f] with x hx hf
  simpa [smul_eq_mul, hf] using hx

@[simp]
theorem norm_circleOpMul (f : C(CircleSpace, ℂ)) : ‖circleOpMul f‖ = ‖f‖ := by
  change ‖MeasureTheory.Lp.multiplicationOperator (E := ℂ) (toLinf f)‖ = ‖f‖
  rw [MeasureTheory.Lp.norm_multiplicationOperator]
  have hle : ‖toLinf f‖ ≤ ‖f‖ := by
    have hb := ContinuousMap.toLp_norm_le (p := (⊤ : ℝ≥0∞)) (μ := circleHaar) (𝕜 := ℂ) (E := ℂ)
    have h1 : (measureUnivNNReal circleHaar : ℝ) ^ (⊤ : ℝ≥0∞).toReal⁻¹ = 1 := by simp
    exact ((ContinuousMap.toLp (E := ℂ) (⊤ : ℝ≥0∞) circleHaar ℂ).le_opNorm f).trans
      (mul_le_of_le_one_left (norm_nonneg f) (hb.trans_eq h1))
  refine le_antisymm hle ((ContinuousMap.norm_le f (norm_nonneg (toLinf f))).mpr fun x ↦ ?_)
  by_contra! hlt
  have hU_pos : 0 < circleHaar {y : CircleSpace | ‖toLinf f‖ < ‖f y‖} :=
    (isOpen_lt continuous_const f.continuous.norm).measure_pos circleHaar ⟨x, hlt⟩
  have hae : ∀ᵐ y ∂circleHaar, ‖f y‖ ≤ ‖toLinf f‖ := by
    filter_upwards [coeFn_toLinf f, MeasureTheory.Lp.ae_norm_le_norm_top (toLinf f)]
      with y hy₁ hy₂
    rwa [← hy₁]
  exact hU_pos.ne' (measure_mono_null (fun y hy ↦ by simpa [not_le] using hy) (ae_iff.mp hae))

theorem circleOpMul_injective : Function.Injective circleOpMul := fun _ _ hfg ↦ by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_circleOpMul, map_sub, hfg, sub_self, norm_zero]

private lemma nonneg_of_ball_integral_nonneg {g : CircleSpace → ℝ} (hg : Continuous g)
    (hball : ∀ x₀ r, 0 < r → 0 ≤ ∫ x in Metric.ball x₀ r, g x ∂circleHaar)
    (x₀ : CircleSpace) : 0 ≤ g x₀ := by
  by_contra! hlt
  obtain ⟨r, hr, hsub⟩ := Metric.continuousAt_iff.mp hg.continuousAt (-g x₀ / 2) (by linarith)
  have hpos_m : 0 < circleHaar.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _ ⟨x₀, Metric.mem_ball_self hr⟩).ne'
      (measure_ne_top _ _)
  have hle : (∫ x in Metric.ball x₀ r, g x ∂circleHaar) ≤
      circleHaar.real (Metric.ball x₀ r) * (g x₀ / 2) := by
    refine (setIntegral_mono_on
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
      (integrableOn_const (by finiteness) :
        IntegrableOn (fun _ ↦ g x₀ / 2) (Metric.ball x₀ r) circleHaar)
      Metric.isOpen_ball.measurableSet fun x hx ↦ ?_).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])
    have := abs_lt.mp (Real.dist_eq _ _ ▸ hsub hx)
    linarith
  have := hball x₀ r hr
  nlinarith

/-- Positivity of `circleOpMul f` is equivalent to pointwise nonnegativity of `f`. -/
theorem nonneg_circleOpMul_iff (f : C(CircleSpace, ℂ)) :
    0 ≤ circleOpMul f ↔ ∀ x : CircleSpace, 0 ≤ f x := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro hpos
    have hball (x₀ : CircleSpace) (r : ℝ) (hr : 0 < r) :
        0 ≤ ∫ x in Metric.ball x₀ r, f x ∂circleHaar := by
      have hs : MeasurableSet (Metric.ball x₀ r) := Metric.isOpen_ball.measurableSet
      have hμs : circleHaar (Metric.ball x₀ r) ≠ (⊤ : ℝ≥0∞) := measure_ne_top _ _
      set ψ : CircleH := MeasureTheory.indicatorConstLp 2 hs hμs (1 : ℂ)
      have hψ := hpos ψ
      have hinner : ⟪circleOpMul f ψ, ψ⟫_ℂ = conj (∫ x in Metric.ball x₀ r, f x ∂circleHaar) := by
        rw [← inner_conj_symm (circleOpMul f ψ) ψ,
          MeasureTheory.L2.inner_indicatorConstLp_one hs hμs (circleOpMul f ψ),
          ← integral_conj, ← integral_conj]
        refine setIntegral_congr_ae hs ?_
        filter_upwards [circleOpMul_apply_ae f ψ,
          MeasureTheory.indicatorConstLp_coeFn_mem (p := 2) (hs := hs) (hμs := hμs)
            (c := (1 : ℂ))] with y hy hy1 hys
        rw [hy, hy1 hys, mul_one]
      rw [hinner] at hψ
      refine Complex.nonneg_iff.mpr ⟨by simpa [Complex.conj_re] using hψ.2, ?_⟩
      have him := congrArg Complex.im hψ.1
      simp only [Complex.conj_im, RCLike.re_to_complex, Complex.ofReal_im] at him
      linarith
    have hint (x₀ r) : IntegrableOn f (Metric.ball x₀ r) circleHaar :=
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn
    have hre := nonneg_of_ball_integral_nonneg (Complex.continuous_re.comp f.continuous)
      fun x₀ r hr ↦ by
        change 0 ≤ ∫ x in Metric.ball x₀ r, Complex.reCLM (f x) ∂circleHaar
        rw [Complex.reCLM.integral_comp_comm (hint x₀ r), Complex.reCLM_apply]
        exact (Complex.nonneg_iff.mp (hball x₀ r hr)).1
    have him1 := nonneg_of_ball_integral_nonneg (Complex.continuous_im.comp f.continuous)
      fun x₀ r hr ↦ by
        change 0 ≤ ∫ x in Metric.ball x₀ r, Complex.imCLM (f x) ∂circleHaar
        rw [Complex.imCLM.integral_comp_comm (hint x₀ r), Complex.imCLM_apply]
        linarith [(Complex.nonneg_iff.mp (hball x₀ r hr)).2]
    have him2 := nonneg_of_ball_integral_nonneg ((Complex.continuous_im.comp f.continuous).neg)
      fun x₀ r hr ↦ by
        change 0 ≤ ∫ x in Metric.ball x₀ r, -Complex.imCLM (f x) ∂circleHaar
        rw [integral_neg, Complex.imCLM.integral_comp_comm (hint x₀ r), Complex.imCLM_apply]
        linarith [(Complex.nonneg_iff.mp (hball x₀ r hr)).2]
    refine fun x₀ ↦ Complex.nonneg_iff.mpr ⟨hre x₀, ?_⟩
    have h1 : 0 ≤ (f x₀).im := him1 x₀
    have h2 : (f x₀).im ≤ 0 := by simpa using him2 x₀
    linarith
  · intro hf ψ
    have heq : ∫ a, ⟪circleOpMul f ψ a, ψ a⟫_ℂ ∂circleHaar =
        ∫ x, (((f x).re * ‖ψ x‖ ^ 2 : ℝ) : ℂ) ∂circleHaar := by
      refine integral_congr_ae ?_
      filter_upwards [circleOpMul_apply_ae f ψ] with x hx
      have hfx : f x = ((f x).re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp (hf x)).2.symm
      rw [hx, RCLike.inner_apply, hfx, map_mul, Complex.conj_ofReal]
      have hmul : ψ x * conj (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc ψ x * ((f x).re * conj (ψ x))
          = (f x).re * (ψ x * conj (ψ x)) := by ring
        _ = (((f x).re * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]; push_cast; rfl
    have hinner : ⟪circleOpMul f ψ, ψ⟫_ℂ =
        ((∫ x, (f x).re * ‖ψ x‖ ^ 2 ∂circleHaar : ℝ) : ℂ) := by
      rw [MeasureTheory.L2.inner_def, heq]; exact integral_ofReal
    rw [hinner]
    refine ⟨by simp, ?_⟩
    simpa using integral_nonneg fun x ↦
      mul_nonneg (Complex.nonneg_iff.mp (hf x)).1 (sq_nonneg _)

/-- The commutative operator system `C(S¹) ⊆ B(L²(S¹))`. -/
def circleOpSys : OperatorSubsystem (CircleH →L[ℂ] CircleH) :=
  OperatorSubsystem.ofStarSubalgebra circleOpMul.range

theorem mem_circleOpSys_iff (T : CircleH →L[ℂ] CircleH) :
    T ∈ circleOpSys ↔ ∃ f : C(CircleSpace, ℂ), circleOpMul f = T := by
  change T ∈ OperatorSubsystem.ofStarSubalgebra circleOpMul.range ↔ _
  rw [OperatorSubsystem.mem_ofStarSubalgebra]; rfl

/-- Isometric linear identification `C(S¹) →ₗ[ℂ] circleOpSys`. -/
def circleOpOfContinuous : C(CircleSpace, ℂ) →ₗ[ℂ] circleOpSys where
  toFun f := ⟨circleOpMul f, (mem_circleOpSys_iff _).mpr ⟨f, rfl⟩⟩
  map_add' f g := Subtype.ext (circleOpMul.map_add f g)
  map_smul' c f := Subtype.ext (map_smul circleOpMul c f)

private def circleOpEquiv : C(CircleSpace, ℂ) ≃ₗ[ℂ] circleOpSys :=
  LinearEquiv.ofBijective circleOpOfContinuous
    ⟨fun _ _ h ↦ circleOpMul_injective (congrArg Subtype.val h),
     fun ⟨_, hT⟩ ↦ by obtain ⟨f, rfl⟩ := (mem_circleOpSys_iff _).mp hT; exact ⟨f, rfl⟩⟩

/-- Inverse linear identification `circleOpSys →ₗ[ℂ] C(S¹)`. -/
def continuousOfCircleOp : circleOpSys →ₗ[ℂ] C(CircleSpace, ℂ) :=
  circleOpEquiv.symm.toLinearMap

@[simp] theorem coe_circleOpOfContinuous (f : C(CircleSpace, ℂ)) :
    ((circleOpOfContinuous f : circleOpSys) : CircleH →L[ℂ] CircleH) = circleOpMul f := by rfl

@[simp] theorem continuousOfCircleOp_circleOpOfContinuous (f : C(CircleSpace, ℂ)) :
    continuousOfCircleOp (circleOpOfContinuous f) = f := circleOpEquiv.symm_apply_apply f

@[simp] theorem circleOpOfContinuous_continuousOfCircleOp (x : circleOpSys) :
    circleOpOfContinuous (continuousOfCircleOp x) = x := circleOpEquiv.apply_symm_apply x

theorem norm_circleOpOfContinuous (f : C(CircleSpace, ℂ)) :
    ‖circleOpOfContinuous f‖ = ‖f‖ := by
  rw [← OperatorSubsystem.norm_coe, coe_circleOpOfContinuous, norm_circleOpMul]

@[simp] theorem norm_continuousOfCircleOp (x : circleOpSys) : ‖continuousOfCircleOp x‖ = ‖x‖ := by
  conv_rhs => rw [← circleOpOfContinuous_continuousOfCircleOp x, norm_circleOpOfContinuous]

theorem nonneg_circleOpOfContinuous_iff (f : C(CircleSpace, ℂ)) :
    0 ≤ circleOpOfContinuous f ↔ ∀ x : CircleSpace, 0 ≤ f x := by
  rw [OperatorSubsystem.nonneg_iff_coe_nonneg, coe_circleOpOfContinuous, nonneg_circleOpMul_iff]

theorem nonneg_iff_continuousOfCircleOp_nonneg (x : circleOpSys) :
    0 ≤ x ↔ ∀ t : CircleSpace, 0 ≤ continuousOfCircleOp x t := by
  conv_lhs => rw [← circleOpOfContinuous_continuousOfCircleOp x]
  exact nonneg_circleOpOfContinuous_iff (continuousOfCircleOp x)

@[simp] theorem circleOpOfContinuous_one : circleOpOfContinuous 1 = 1 :=
  Subtype.ext <| by rw [coe_circleOpOfContinuous, OperatorSubsystem.coe_one, map_one]

@[simp] theorem continuousOfCircleOp_one : continuousOfCircleOp 1 = 1 := by
  rw [← circleOpOfContinuous_one, continuousOfCircleOp_circleOpOfContinuous]

@[simp] theorem circleOpOfContinuous_star (f : C(CircleSpace, ℂ)) :
    circleOpOfContinuous (star f) = star (circleOpOfContinuous f) :=
  Subtype.ext <| by
    rw [coe_circleOpOfContinuous, OperatorSubsystem.coe_star, coe_circleOpOfContinuous, map_star]

@[simp] theorem continuousOfCircleOp_star (x : circleOpSys) :
    continuousOfCircleOp (star x) = star (continuousOfCircleOp x) := by
  conv_lhs => rw [← circleOpOfContinuous_continuousOfCircleOp x, ← circleOpOfContinuous_star]
  exact continuousOfCircleOp_circleOpOfContinuous _

theorem circleOpOfContinuous_injective : Function.Injective circleOpOfContinuous :=
  circleOpEquiv.injective

theorem continuousOfCircleOp_injective : Function.Injective continuousOfCircleOp :=
  circleOpEquiv.symm.injective

theorem circleOpOfContinuous_surjective : Function.Surjective circleOpOfContinuous :=
  circleOpEquiv.surjective

theorem continuousOfCircleOp_surjective : Function.Surjective continuousOfCircleOp :=
  circleOpEquiv.symm.surjective

theorem continuous_circleOpOfContinuous : Continuous circleOpOfContinuous :=
  AddMonoidHomClass.continuous_of_bound circleOpOfContinuous 1 fun f ↦ by
    rw [norm_circleOpOfContinuous, one_mul]

theorem continuous_continuousOfCircleOp : Continuous continuousOfCircleOp :=
  AddMonoidHomClass.continuous_of_bound continuousOfCircleOp 1 fun x ↦ by
    rw [norm_continuousOfCircleOp, one_mul]

end MultiplicationAlgebra

/-! ### 2. Smooth Functions `C^∞(S¹)` and Differentiation -/

section SmoothFunctions

/-- Predicate expressing that `f : C(CircleSpace, ℂ)` is `C^∞`-smooth on `ℝ`. -/
def IsSmoothCircle (f : C(CircleSpace, ℂ)) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (t : CircleSpace))

theorem isSmoothCircle_iff (f : C(CircleSpace, ℂ)) :
    IsSmoothCircle f ↔ ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (t : CircleSpace)) := by rfl

/-- The submodule `C^∞(S¹)` inside `C(CircleSpace, ℂ)`. -/
def circleSmoothSubmodule : Submodule ℂ C(CircleSpace, ℂ) where
  carrier := {f | IsSmoothCircle f}
  zero_mem' := by simpa [IsSmoothCircle] using contDiff_const (c := (0 : ℂ))
  add_mem' {f g} hf hg := by
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (t : CircleSpace)) := hf
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ g (t : CircleSpace)) := hg
    exact hf'.add hg'
  smul_mem' c {f} hf := by
    have hf' : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (t : CircleSpace)) := hf
    exact contDiff_const.smul hf'

theorem mem_circleSmoothSubmodule_iff (f : C(CircleSpace, ℂ)) :
    f ∈ circleSmoothSubmodule ↔ IsSmoothCircle f := by rfl

private lemma isSmoothCircle_contDiff {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ f (t : CircleSpace)) :=
  (isSmoothCircle_iff f).mp ((mem_circleSmoothSubmodule_iff f).mp hf)

/-- The smooth dense subspace `ℰ = C^∞(S¹)` inside `circleOpSys`. -/
def circleSmoothSubspace : Submodule ℂ circleOpSys :=
  circleSmoothSubmodule.map circleOpOfContinuous

theorem mem_circleSmoothSubspace_iff (x : circleOpSys) :
    x ∈ circleSmoothSubspace ↔ continuousOfCircleOp x ∈ circleSmoothSubmodule :=
  ⟨fun ⟨_, hf, h⟩ ↦ by subst h; simpa using hf,
   fun hx ↦ ⟨continuousOfCircleOp x, hx, circleOpOfContinuous_continuousOfCircleOp x⟩⟩

@[simp] theorem circleOpOfContinuous_mem_circleSmoothSubspace_iff (f : C(CircleSpace, ℂ)) :
    circleOpOfContinuous f ∈ circleSmoothSubspace ↔ f ∈ circleSmoothSubmodule := by
  rw [mem_circleSmoothSubspace_iff, continuousOfCircleOp_circleOpOfContinuous]

theorem one_mem_circleSmoothSubmodule : (1 : C(CircleSpace, ℂ)) ∈ circleSmoothSubmodule := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ ↦ (1 : ℂ)); exact contDiff_const

theorem one_mem_circleSmoothSubspace : (1 : circleOpSys) ∈ circleSmoothSubspace := by
  rw [← circleOpOfContinuous_one, circleOpOfContinuous_mem_circleSmoothSubspace_iff]
  exact one_mem_circleSmoothSubmodule

theorem mul_mem_circleSmoothSubmodule {f g : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) (hg : g ∈ circleSmoothSubmodule) :
    f * g ∈ circleSmoothSubmodule :=
  (isSmoothCircle_contDiff hf).mul (isSmoothCircle_contDiff hg)

theorem star_mem_circleSmoothSubmodule {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) : star f ∈ circleSmoothSubmodule :=
  Complex.conjCLE.contDiff.comp (isSmoothCircle_contDiff hf)

theorem fourier_mem_circleSmoothSubmodule (k : ℤ) :
    fourier (T := 2 * Real.pi) k ∈ circleSmoothSubmodule := by
  have hfun : (fun t : ℝ ↦ fourier (T := 2 * Real.pi) k (t : CircleSpace)) =
      fun t : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) := by
    ext t; rw [fourier_coe_apply]; congr 1
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    field_simp [hpi]; push_cast; ring
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ fourier (T := 2 * Real.pi) k (t : CircleSpace))
  rw [hfun]; exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem dense_circleSmoothSubmodule :
    Dense (circleSmoothSubmodule : Set C(CircleSpace, ℂ)) := by
  have hspan : Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))) ≤
      circleSmoothSubmodule :=
    Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ fourier_mem_circleSmoothSubmodule k
  have htop : (circleSmoothSubmodule : Submodule ℂ C(CircleSpace, ℂ)).topologicalClosure = ⊤ :=
    eq_top_iff.mpr <| span_fourier_closure_eq_top.symm.le.trans <|
      Submodule.topologicalClosure_mono hspan
  rw [dense_iff_closure_eq]
  exact congrArg (fun S : Submodule ℂ C(CircleSpace, ℂ) ↦ (S : Set C(CircleSpace, ℂ))) htop

theorem dense_circleSmoothSubspace : Dense (circleSmoothSubspace : Set circleOpSys) := by
  rw [Metric.dense_iff]; intro y ε hε
  obtain ⟨g, hdist, hg⟩ := Metric.dense_iff.mp dense_circleSmoothSubmodule
    (continuousOfCircleOp y) ε hε
  refine ⟨circleOpOfContinuous g, ?_, (circleOpOfContinuous_mem_circleSmoothSubspace_iff g).mpr hg⟩
  rw [Metric.mem_ball, dist_eq_norm, ← circleOpOfContinuous_continuousOfCircleOp y, ← map_sub,
    norm_circleOpOfContinuous]
  simpa [Metric.mem_ball, dist_eq_norm] using hdist

private lemma periodic_lift_deriv (f : C(CircleSpace, ℂ)) :
    Function.Periodic (deriv (fun u : ℝ ↦ f (u : CircleSpace))) (2 * Real.pi) := fun t ↦ by
  have hfun : (fun u : ℝ ↦ f ((u + 2 * Real.pi : ℝ) : CircleSpace)) =
      fun u : ℝ ↦ f (u : CircleSpace) := by
    ext u; rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
  have hd := (deriv_comp_add_const (fun u : ℝ ↦ f (u : CircleSpace)) (2 * Real.pi) t).symm
  rw [hd, hfun]

/-- Differentiation `f ↦ f'` on `C(S¹, ℂ)`, returning the continuous periodic derivative when `f`
has a continuous everywhere derivative on `ℝ`, and `0` otherwise. -/
def circleDeriv (f : C(CircleSpace, ℂ)) : C(CircleSpace, ℂ) := by
  classical
  exact if h : Differentiable ℝ (fun u : ℝ ↦ f (u : CircleSpace)) ∧
      Continuous (deriv (fun u : ℝ ↦ f (u : CircleSpace))) then
    { toFun := (periodic_lift_deriv f).lift, continuous_toFun := h.2.quotient_lift _ }
  else 0

theorem circleDeriv_coe_eq (f : C(CircleSpace, ℂ))
    (hd : Differentiable ℝ (fun u : ℝ ↦ f (u : CircleSpace)))
    (hc : Continuous (deriv (fun u : ℝ ↦ f (u : CircleSpace)))) (t : ℝ) :
    circleDeriv f (t : CircleSpace) = deriv (fun u : ℝ ↦ f (u : CircleSpace)) t := by
  classical
  dsimp only [circleDeriv]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hd, hc⟩)

theorem circleDeriv_coe_of_mem {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule)
    (t : ℝ) : circleDeriv f (t : CircleSpace) = deriv (fun u : ℝ ↦ f (u : CircleSpace)) t :=
  circleDeriv_coe_eq f ((isSmoothCircle_contDiff hf).differentiable (by simp))
    ((isSmoothCircle_contDiff hf).continuous_deriv (by simp)) t

theorem hasDerivAt_of_mem_circleSmoothSubmodule {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (u : CircleSpace)) (circleDeriv f (t : CircleSpace)) t := by
  rw [circleDeriv_coe_of_mem hf]
  exact ((isSmoothCircle_contDiff hf).differentiable (by simp) t).hasDerivAt

theorem circleDeriv_add {f g : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) (hg : g ∈ circleSmoothSubmodule) :
    circleDeriv (f + g) = circleDeriv f + circleDeriv g := by
  ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [ContinuousMap.add_apply, circleDeriv_coe_of_mem (circleSmoothSubmodule.add_mem hf hg),
    circleDeriv_coe_of_mem hf, circleDeriv_coe_of_mem hg]
  exact deriv_add ((isSmoothCircle_contDiff hf).differentiable (by simp) t)
    ((isSmoothCircle_contDiff hg).differentiable (by simp) t)

theorem circleDeriv_smul (c : ℂ) {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule) :
    circleDeriv (c • f) = c • circleDeriv f := by
  ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [ContinuousMap.smul_apply, smul_eq_mul,
    circleDeriv_coe_of_mem (circleSmoothSubmodule.smul_mem c hf), circleDeriv_coe_of_mem hf]
  exact deriv_const_mul c ((isSmoothCircle_contDiff hf).differentiable (by simp) t)

theorem circleDeriv_mem_circleSmoothSubmodule {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) : circleDeriv f ∈ circleSmoothSubmodule := by
  have hfun : (fun t : ℝ ↦ circleDeriv f (t : CircleSpace)) =
      deriv (fun u : ℝ ↦ f (u : CircleSpace)) := funext (circleDeriv_coe_of_mem hf)
  change ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ circleDeriv f (t : CircleSpace))
  rw [hfun]; exact (contDiff_infty_iff_deriv.mp (isSmoothCircle_contDiff hf)).2

@[simp] theorem circleDeriv_fourier (k : ℤ) :
    circleDeriv (fourier (T := 2 * Real.pi) k) =
      ((k : ℂ) * Complex.I) • fourier (T := 2 * Real.pi) k := by
  ext x; obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [circleDeriv_coe_of_mem (fourier_mem_circleSmoothSubmodule k), ContinuousMap.smul_apply,
    smul_eq_mul, (hasDerivAt_fourier (2 * Real.pi) k t).deriv]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp [hpi]; push_cast; ring

theorem fourierCoeff_circleDeriv {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule)
    (k : ℤ) : fourierCoeff (circleDeriv f) k = (k : ℂ) * Complex.I * fourierCoeff f k := by
  have h0 : (0 : ℝ) < 0 + 2 * Real.pi := by simpa using Real.two_pi_pos
  have hper : f ((2 * Real.pi : ℝ) : CircleSpace) = f ((0 : ℝ) : CircleSpace) := by
    simp [AddCircle.coe_period]
  have hcont : Continuous (fun t : ℝ ↦ circleDeriv f (t : CircleSpace)) :=
    (circleDeriv f).continuous.comp (AddCircle.continuous_mk' _)
  rcases eq_or_ne k 0 with rfl | hk
  · rw [Int.cast_zero, zero_mul, zero_mul, fourierCoeff_eq_intervalIntegral (circleDeriv f) 0 0]
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_of_mem_circleSmoothSubmodule hf t)
      (hcont.intervalIntegrable 0 (2 * Real.pi))
    simp only [neg_zero, fourier_zero, smul_eq_mul, one_mul, zero_add]
    rw [hint, hper, sub_self, smul_zero]
  · have hfc : fourierCoeff f k = fourierCoeffOn h0 (fun t : ℝ ↦ f (t : CircleSpace)) k := by
      rw [fourierCoeff_eq_intervalIntegral f k 0, fourierCoeffOn_eq_integral]
      simp only [fourier_coe_apply, zero_add, sub_zero, one_div, smul_eq_mul]
    have hdfc : fourierCoeff (circleDeriv f) k =
        fourierCoeffOn h0 (fun t : ℝ ↦ circleDeriv f (t : CircleSpace)) k := by
      rw [fourierCoeff_eq_intervalIntegral (circleDeriv f) k 0, fourierCoeffOn_eq_integral]
      simp only [fourier_coe_apply, zero_add, sub_zero, one_div, smul_eq_mul]
    have hibp := fourierCoeffOn_of_hasDerivAt h0 hk
      (fun t _ ↦ hasDerivAt_of_mem_circleSmoothSubmodule hf t)
      (hcont.intervalIntegrable 0 (0 + 2 * Real.pi))
    rw [← hfc, ← hdfc] at hibp
    simp only [zero_add, hper, sub_self, mul_zero, zero_sub] at hibp
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [hibp]; push_cast; field_simp [hpi, hk']; ring

theorem summable_norm_mul_fourierCoeff_of_isSmoothCircle {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) : Summable (fun k : ℤ ↦ ‖(k : ℂ) * fourierCoeff f k‖) := by
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le
    ((isSmoothCircle_contDiff hf).of_le (by simp) :
      ContDiff ℝ (3 : ℕ) (fun t : ℝ ↦ f (t : CircleSpace)))
  have hdom : Summable (fun k : ℤ ↦ max 0 C / (k : ℝ) ^ 2) :=
    ((Real.summable_one_div_int_pow.mpr (by norm_num : (1 : ℕ) < 2)).const_smul
      (max 0 C)).congr fun k ↦ by simp [smul_eq_mul, div_eq_mul_inv]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hle : |(k : ℝ)| * ‖fourierCoeff f k‖ ≤ C / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc |(k : ℝ)| * ‖fourierCoeff f k‖ * (k : ℝ) ^ 2
          = |(k : ℝ)| ^ 3 * ‖fourierCoeff f k‖ := by rw [← sq_abs (k : ℝ)]; ring
        _ ≤ C := hC k
    have hmax : C / (k : ℝ) ^ 2 ≤ max 0 C / (k : ℝ) ^ 2 := by gcongr; exact le_max_right 0 C
    simpa [norm_mul, Complex.norm_intCast] using hle.trans hmax

theorem summable_norm_fourierCoeff_of_isSmoothCircle {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) : Summable (fun k : ℤ ↦ ‖fourierCoeff f k‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_mul_fourierCoeff_of_isSmoothCircle hf).add
      (summable_of_ne_finset_zero (s := {0}) (f := fun k : ℤ ↦ if k = 0 then ‖fourierCoeff f 0‖
        else 0) fun _ hk ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hk (by simpa using h))))
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hk
    calc ‖fourierCoeff f k‖ ≤ ‖(k : ℂ)‖ * ‖fourierCoeff f k‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ = ‖(k : ℂ) * fourierCoeff f k‖ := (norm_mul _ _).symm
      _ ≤ _ := by simp [hk]

theorem summable_fourierCoeff_of_isSmoothCircle {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) : Summable (fourierCoeff f) :=
  (summable_norm_fourierCoeff_of_isSmoothCircle hf).of_norm

end SmoothFunctions

/-! ### 3. Unbounded Dirac Operator `D = -i d/dx` and `circleSpectralTriple` -/

section DiracAndTriple

/-- The unbounded self-adjoint Dirac operator `D = -i d/dx` on `CircleH = L²(S¹)`, diagonalized
in the Fourier basis `fourierBasis` with eigenvalue `k : ℤ` on `fourier k`. -/
def circleDirac : CircleH →ₗ.[ℂ] CircleH :=
  LinearPMap.unitaryConj (fourierBasis (T := 2 * Real.pi)).repr.symm
    (MeasureTheory.lpDiagonalOp (fun k : ℤ ↦ (k : ℂ)))

theorem mem_circleDirac_domain_iff (ψ : CircleH) :
    ψ ∈ circleDirac.domain ↔
      Memℓp (fun k : ℤ ↦ (k : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr ψ k) 2 := by
  change ψ ∈ (LinearPMap.unitaryConj _ _).domain ↔ _
  rw [LinearPMap.mem_unitaryConj_domain_iff, LinearIsometryEquiv.symm_symm,
    MeasureTheory.lpDiagonalOp_domain, MeasureTheory.mem_lpDiagonalOpDomain_iff]

theorem fourierBasis_repr_circleDirac (ψ : circleDirac.domain) (k : ℤ) :
    (fourierBasis (T := 2 * Real.pi)).repr (circleDirac ψ) k =
      (k : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) k := by
  have h := LinearPMap.unitaryConj_apply (fourierBasis (T := 2 * Real.pi)).repr.symm
    (MeasureTheory.lpDiagonalOp (fun j : ℤ ↦ (j : ℂ))) ψ
  change (fourierBasis (T := 2 * Real.pi)).repr
      (LinearPMap.unitaryConj (fourierBasis (T := 2 * Real.pi)).repr.symm
        (MeasureTheory.lpDiagonalOp (fun j : ℤ ↦ (j : ℂ))) ψ) k = _
  rw [h, LinearIsometryEquiv.apply_symm_apply]
  exact MeasureTheory.lpDiagonalOp_apply _ _ k

theorem fourierBasis_mem_circleDirac_domain (k : ℤ) :
    fourierBasis (T := 2 * Real.pi) k ∈ circleDirac.domain := by
  rw [mem_circleDirac_domain_iff]
  have hsingle : (fun j : ℤ ↦ (j : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr
      (fourierBasis (T := 2 * Real.pi) k) j) =
      (lp.single (E := fun _ : ℤ ↦ ℂ) 2 k (k : ℂ) : ℤ → ℂ) := by
    ext j; rw [HilbertBasis.repr_self, lp.single_apply]
    by_cases hjk : j = k <;> simp [lp.single_apply, hjk]
  rw [hsingle]; exact lp.memℓp _

theorem circleDirac_fourierBasis (k : ℤ) :
    circleDirac ⟨fourierBasis (T := 2 * Real.pi) k, fourierBasis_mem_circleDirac_domain k⟩ =
      (k : ℂ) • fourierBasis (T := 2 * Real.pi) k := by
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective; ext j
  rw [fourierBasis_repr_circleDirac, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self]
  by_cases hjk : j = k <;> simp [lp.single_apply, hjk]

theorem isSelfAdjoint_circleDirac : IsSelfAdjoint circleDirac :=
  MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal (fun k : ℤ ↦ (k : ℝ))
    (fourierBasis (T := 2 * Real.pi)).repr.symm

theorem hasCompactResolvent_circleDirac : circleDirac.HasCompactResolvent := by
  rw [isSelfAdjoint_circleDirac.hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := Complex.I) (by simp)]
  have hreal : ∀ k : ℤ, ((k : ℂ)).im = 0 := fun k ↦ Complex.intCast_im k
  have hres := LinearPMap.resolvent_unitaryConj
    (D := MeasureTheory.lpDiagonalOp (fun k : ℤ ↦ (k : ℂ)))
    (fourierBasis (T := 2 * Real.pi)).repr.symm
    (MeasureTheory.lpDiagonalOp_mem_resolventSet hreal (by simp : Complex.I.im ≠ 0))
  change IsCompactOperator (circleDirac.resolvent Complex.I)
  rw [circleDirac, hres]
  have hd_mem : Memℓp (fun k : ℤ ↦ (Complex.I - (k : ℂ))⁻¹) (⊤ : ℝ≥0∞) := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    dsimp only; rw [norm_inv]
    exact inv_le_one_of_one_le₀
      ((show (1 : ℝ) = |(Complex.I - (k : ℂ)).im| by simp).trans_le (Complex.abs_im_le_norm _))
  let d : lp (fun _ : ℤ ↦ ℂ) (⊤ : ℝ≥0∞) := ⟨fun k ↦ (Complex.I - (k : ℂ))⁻¹, hd_mem⟩
  have hdiag : (MeasureTheory.lpDiagonalOp (fun k : ℤ ↦ (k : ℂ))).resolvent Complex.I =
      lp.diagonalCLM d := by
    ext x k
    rw [MeasureTheory.lpDiagonalOp_resolvent_apply hreal (by simp) x k, lp.diagonalCLM_apply]
  have hd_tendsto : Tendsto (fun k : ℤ ↦ ‖d k‖) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_cofinite]
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine (Finset.finite_toSet (Finset.Icc (-(N : ℤ)) N)).subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), not_lt]
      at hk
    have hre : |(k : ℝ)| ≤ ‖Complex.I - (k : ℂ)‖ := by
      simpa using Complex.abs_re_le_norm (Complex.I - (k : ℂ))
    have hlt_int : |k| < (N : ℤ) := by
      exact_mod_cast (hre.trans (by simpa [d] using inv_anti₀ hε hk)).trans_lt hN
    have ⟨h1, h2⟩ := abs_lt.mp hlt_int
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h1.le, h2.le⟩)
  let U := (fourierBasis (T := 2 * Real.pi)).repr.symm
  have hconj : (U.conjStarAlgEquiv (lp.diagonalCLM (p := 2) d) : CircleH →L[ℂ] CircleH) =
      U.toLinearIsometry.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) d).comp U.symm.toLinearIsometry.toContinuousLinearMap) := by
    ext x; simp [LinearIsometryEquiv.conjStarAlgEquiv_apply]
  rw [hdiag, hconj]
  exact ((lp.isCompactOperator_diagonalCLM d hd_tendsto).comp_clm
    U.symm.toLinearIsometry.toContinuousLinearMap).clm_comp U.toLinearIsometry.toContinuousLinearMap

private lemma circleOpMul_fourier_eq_fourierLp_smul (m : ℤ) (ψ : CircleH) :
    circleOpMul (fourier (T := 2 * Real.pi) m) ψ =
      fourierLp (T := 2 * Real.pi) (⊤ : ℝ≥0∞) m • ψ := by
  have htoLp :
      toLinf (fourier (T := 2 * Real.pi) m) = fourierLp (T := 2 * Real.pi) (⊤ : ℝ≥0∞) m := by
    refine Lp.ext ?_
    filter_upwards [coeFn_toLinf (fourier (T := 2 * Real.pi) m),
      coeFn_fourierLp (T := 2 * Real.pi) (⊤ : ℝ≥0∞) m] with x hx₁ hx₂
    exact hx₁.trans hx₂.symm
  change MeasureTheory.Lp.multiplicationOperator (toLinf (fourier m)) ψ = _
  rw [htoLp, MeasureTheory.Lp.multiplicationOperator_apply]

private lemma circleOpMul_fourier_mem_domain (m : ℤ) (ψ : circleDirac.domain) :
    circleOpMul (fourier (T := 2 * Real.pi) m) (ψ : CircleH) ∈ circleDirac.domain := by
  rw [mem_circleDirac_domain_iff, circleOpMul_fourier_eq_fourierLp_smul]
  have hcoeff (k : ℤ) :
      (fourierBasis (T := 2 * Real.pi)).repr
        (fourierLp (T := 2 * Real.pi) (⊤ : ℝ≥0∞) m • (ψ : CircleH)) k =
        (fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) (k - m) := by
    rw [fourierBasis_repr, TauCeti.fourierCoeff_fourierLp_smul, fourierBasis_repr]
  have hsum_ψ : Summable (fun j : ℤ ↦
      ‖(j : ℂ)‖ ^ 2 * ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2) :=
    (MeasureTheory.mem_lpDiagonalOpDomain_iff_summable (fun k : ℤ ↦ (k : ℂ)) _).mp
      ((mem_circleDirac_domain_iff (ψ : CircleH)).mp ψ.2)
  have hsum_l2 : Summable (fun j : ℤ ↦
      ‖(m : ℂ)‖ ^ 2 * ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2) :=
    (((lp.memℓp ((fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH))).summable
      (by norm_num)).const_smul (‖(m : ℂ)‖ ^ 2)).congr fun j ↦ by
        rw [smul_eq_mul, ENNReal.toReal_ofNat, Real.rpow_two]
  have hsum_shift : Summable (fun j : ℤ ↦
      ‖((j + m : ℤ) : ℂ)‖ ^ 2 *
        ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_)
      ((hsum_ψ.add hsum_l2).const_smul 2)
    have htri : ‖((j + m : ℤ) : ℂ)‖ ^ 2 ≤ 2 * (‖(j : ℂ)‖ ^ 2 + ‖(m : ℂ)‖ ^ 2) := by
      have hsq : ‖(j : ℂ) + m‖ ^ 2 ≤ (‖(j : ℂ)‖ + ‖(m : ℂ)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have h2 : (‖(j : ℂ)‖ + ‖(m : ℂ)‖) ^ 2 ≤ 2 * (‖(j : ℂ)‖ ^ 2 + ‖(m : ℂ)‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(j : ℂ)‖ - ‖(m : ℂ)‖)]
      simpa using hsq.trans h2
    calc ‖((j + m : ℤ) : ℂ)‖ ^ 2 * ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2
        ≤ (2 * (‖(j : ℂ)‖ ^ 2 + ‖(m : ℂ)‖ ^ 2)) *
            ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2 := by gcongr
      _ = 2 • (‖(j : ℂ)‖ ^ 2 * ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2 +
            ‖(m : ℂ)‖ ^ 2 * ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2) := by
          simp; ring
  have hs_k : Summable (fun k : ℤ ↦
      ‖(k : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr
        (fourierLp (T := 2 * Real.pi) (⊤ : ℝ≥0∞) m • (ψ : CircleH)) k‖ ^ (2 : ℝ≥0∞).toReal) := by
    rw [← (Equiv.addRight m).summable_iff]
    refine hsum_shift.congr fun j ↦ ?_
    change ‖((j + m : ℤ) : ℂ)‖ ^ 2 *
        ‖(fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) j‖ ^ 2 =
      ‖((j + m : ℤ) : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr
        (fourierLp (T := 2 * Real.pi) (⊤ : ℝ≥0∞) m • (ψ : CircleH)) (j + m)‖ ^ (2 : ℝ≥0∞).toReal
    rw [hcoeff (j + m), add_sub_cancel_right, norm_mul, ENNReal.toReal_ofNat, Real.rpow_two,
      mul_pow]
  exact (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr hs_k

private lemma circleDirac_comm_fourier (m : ℤ) (ψ : circleDirac.domain) :
    circleDirac ⟨circleOpMul (fourier (T := 2 * Real.pi) m) (ψ : CircleH),
        circleOpMul_fourier_mem_domain m ψ⟩ =
      circleOpMul (fourier (T := 2 * Real.pi) m) (circleDirac ψ) +
        (m : ℂ) • circleOpMul (fourier (T := 2 * Real.pi) m) (ψ : CircleH) := by
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective; ext k
  have hrep_m (φ : CircleH) :
      (fourierBasis (T := 2 * Real.pi)).repr (circleOpMul (fourier (T := 2 * Real.pi) m) φ) k =
        (fourierBasis (T := 2 * Real.pi)).repr φ (k - m) := by
    rw [circleOpMul_fourier_eq_fourierLp_smul, fourierBasis_repr,
      TauCeti.fourierCoeff_fourierLp_smul, fourierBasis_repr]
  rw [fourierBasis_repr_circleDirac, hrep_m (ψ : CircleH), map_add, map_smul]
  change (k : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr (ψ : CircleH) (k - m) =
    (fourierBasis (T := 2 * Real.pi)).repr (circleOpMul (fourier m) (circleDirac ψ)) k +
      (m : ℂ) * (fourierBasis (T := 2 * Real.pi)).repr (circleOpMul (fourier m) (ψ : CircleH)) k
  rw [hrep_m (circleDirac ψ), hrep_m (ψ : CircleH), fourierBasis_repr_circleDirac]
  push_cast; ring

private lemma circleDirac_comm_smooth_aux {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule)
    (ψ : circleDirac.domain) :
    ∃ hmem : circleOpMul f (ψ : CircleH) ∈ circleDirac.domain,
      circleDirac ⟨circleOpMul f (ψ : CircleH), hmem⟩ =
        circleOpMul f (circleDirac ψ) +
          circleOpMul ((-Complex.I) • circleDeriv f) (ψ : CircleH) := by
  let fsum : Finset ℤ → C(CircleSpace, ℂ) := fun s ↦ ∑ m ∈ s, fourierCoeff f m • fourier m
  let gsum : Finset ℤ → C(CircleSpace, ℂ) :=
    fun s ↦ ∑ m ∈ s, ((m : ℂ) * fourierCoeff f m) • fourier m
  have hdom_s (s : Finset ℤ) : circleOpMul (fsum s) (ψ : CircleH) ∈ circleDirac.domain := by
    rw [map_sum, sum_apply]
    exact Submodule.sum_mem _ fun m _ ↦ by
      rw [map_smul, smul_apply]
      exact circleDirac.domain.smul_mem _ (circleOpMul_fourier_mem_domain m ψ)
  have heq_s (s : Finset ℤ) :
      circleDirac ⟨circleOpMul (fsum s) (ψ : CircleH), hdom_s s⟩ =
        circleOpMul (fsum s) (circleDirac ψ) + circleOpMul (gsum s) (ψ : CircleH) := by
    have hlin : (⟨circleOpMul (fsum s) (ψ : CircleH), hdom_s s⟩ : circleDirac.domain) =
        ∑ m ∈ s, fourierCoeff f m •
          (⟨circleOpMul (fourier (T := 2 * Real.pi) m) (ψ : CircleH),
            circleOpMul_fourier_mem_domain m ψ⟩ : circleDirac.domain) :=
      Subtype.ext <| by
        simp only [fsum, map_sum, map_smul, sum_apply, smul_apply, Submodule.coe_sum,
          SetLike.val_smul]
    rw [hlin]
    change circleDirac.toFun _ = _
    rw [map_sum]
    have hstep : ∀ m ∈ s,
        circleDirac.toFun (fourierCoeff f m •
          (⟨circleOpMul (fourier (T := 2 * Real.pi) m) (ψ : CircleH),
            circleOpMul_fourier_mem_domain m ψ⟩ : circleDirac.domain)) =
        fourierCoeff f m • circleOpMul (fourier m) (circleDirac ψ) +
          ((m : ℂ) * fourierCoeff f m) • circleOpMul (fourier m) (ψ : CircleH) := fun m _ ↦ by
      change circleDirac _ = _
      rw [circleDirac.map_smul, circleDirac_comm_fourier, smul_add, smul_smul,
        mul_comm (fourierCoeff f m) (m : ℂ)]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    simp only [fsum, gsum, map_sum, map_smul, sum_apply, smul_apply]
  have hf_sum : Tendsto fsum atTop (𝓝 f) :=
    hasSum_fourier_series_of_summable (summable_fourierCoeff_of_isSmoothCircle hf)
  have hg_coeff (m : ℤ) : fourierCoeff ((-Complex.I) • circleDeriv f) m =
      (m : ℂ) * fourierCoeff f m := by
    change fourierCoeff (fun x ↦ (-Complex.I) * circleDeriv f x) m = _
    rw [fourierCoeff.const_mul, fourierCoeff_circleDeriv hf m]
    calc (-Complex.I) * ((m : ℂ) * Complex.I * fourierCoeff f m)
        = (-(Complex.I * Complex.I)) * ((m : ℂ) * fourierCoeff f m) := by ring
      _ = (m : ℂ) * fourierCoeff f m := by simp [Complex.I_mul_I]
  have hg_sum : Tendsto gsum atTop (𝓝 ((-Complex.I) • circleDeriv f)) := by
    have hs : Tendsto (fun s : Finset ℤ ↦
        ∑ m ∈ s, fourierCoeff ((-Complex.I) • circleDeriv f) m • fourier m)
        atTop (𝓝 ((-Complex.I) • circleDeriv f)) :=
      hasSum_fourier_series_of_summable (summable_fourierCoeff_of_isSmoothCircle
        (circleSmoothSubmodule.smul_mem (-Complex.I) (circleDeriv_mem_circleSmoothSubmodule hf)))
    exact hs.congr fun s ↦ Finset.sum_congr rfl fun m _ ↦ by rw [hg_coeff m]
  have hcont_mul : Continuous (fun h : C(CircleSpace, ℂ) ↦ circleOpMul h) :=
    AddMonoidHomClass.continuous_of_bound circleOpMul.toLinearMap 1
      fun h ↦ by simp [norm_circleOpMul]
  have hlim1 : Tendsto (fun s ↦ circleOpMul (fsum s) (ψ : CircleH)) atTop
      (𝓝 (circleOpMul f (ψ : CircleH))) :=
    (((ContinuousLinearMap.apply ℂ CircleH (ψ : CircleH)).continuous.comp hcont_mul).tendsto
      f).comp hf_sum
  have hlim2 : Tendsto (fun s ↦ circleDirac ⟨circleOpMul (fsum s) (ψ : CircleH), hdom_s s⟩)
      atTop (𝓝 (circleOpMul f (circleDirac ψ) +
        circleOpMul ((-Complex.I) • circleDeriv f) (ψ : CircleH))) := by
    simp_rw [heq_s]
    exact ((((ContinuousLinearMap.apply ℂ CircleH (circleDirac ψ)).continuous.comp
        hcont_mul).tendsto f).comp hf_sum).add
      ((((ContinuousLinearMap.apply ℂ CircleH (ψ : CircleH)).continuous.comp hcont_mul).tendsto
        ((-Complex.I) • circleDeriv f)).comp hg_sum)
  have hpair := isSelfAdjoint_circleDirac.isClosed.mem_of_tendsto (hlim1.prodMk_nhds hlim2)
    (Eventually.of_forall fun s ↦ (circleDirac.mem_graph_iff).mpr ⟨⟨_, hdom_s s⟩, rfl, rfl⟩)
  obtain ⟨⟨x, hx⟩, hxf, hyf⟩ := (circleDirac.mem_graph_iff).mp hpair
  dsimp only at hxf hyf; subst hxf; exact ⟨hx, hyf⟩

theorem isOperatorLipschitz_circleOpMul {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule) :
    circleDirac.IsOperatorLipschitz (circleOpMul f) := by
  refine ⟨fun ψ ↦ (circleDirac_comm_smooth_aux hf ψ).choose, ‖circleDeriv f‖, norm_nonneg _,
    fun ψ ↦ ?_⟩
  rw [sub_eq_iff_eq_add'.mpr (circleDirac_comm_smooth_aux hf ψ).choose_spec]
  exact ((circleOpMul _).le_opNorm _).trans_eq <| by
    rw [norm_circleOpMul, norm_smul, norm_neg, Complex.norm_I, one_mul]

theorem commutatorCLM_circleDirac {f : C(CircleSpace, ℂ)} (hf : f ∈ circleSmoothSubmodule) :
    circleDirac.commutatorCLM isSelfAdjoint_circleDirac.dense_domain
        (isOperatorLipschitz_circleOpMul hf) =
      circleOpMul ((-Complex.I) • circleDeriv f) :=
  circleDirac.commutatorCLM_unique isSelfAdjoint_circleDirac.dense_domain
    (isOperatorLipschitz_circleOpMul hf) fun ψ ↦
    (sub_eq_iff_eq_add'.mpr (circleDirac_comm_smooth_aux hf ψ).choose_spec).symm

theorem isOperatorLipschitz_circleSmoothSubspace (x : circleSmoothSubspace) :
    circleDirac.IsOperatorLipschitz ((x : circleOpSys) : CircleH →L[ℂ] CircleH) := by
  have heq : ((x : circleOpSys) : CircleH →L[ℂ] CircleH) =
      circleOpMul (continuousOfCircleOp x.1) := by
    conv_lhs => rw [← circleOpOfContinuous_continuousOfCircleOp x.1, coe_circleOpOfContinuous]
  rw [heq]; exact isOperatorLipschitz_circleOpMul ((mem_circleSmoothSubspace_iff x.1).mp x.2)

/-- The canonical operator system spectral triple `(C^∞(S¹), L²(S¹), -i d/dx)` of the circle
(Section 3.1, equation (2)). -/
@[expose] def circleSpectralTriple : OperatorSystemSpectralTriple CircleH where
  opSys := circleOpSys
  denseSubspace := circleSmoothSubspace
  dense_denseSubspace := dense_circleSmoothSubspace
  dirac := circleDirac
  isSelfAdjoint_dirac := isSelfAdjoint_circleDirac
  hasCompactResolvent_dirac := hasCompactResolvent_circleDirac
  isOperatorLipschitz_mem := isOperatorLipschitz_circleSmoothSubspace

theorem commutatorCLM_circleSpectralTriple (f : C(CircleSpace, ℂ))
    (hf : f ∈ circleSmoothSubmodule) :
    circleSpectralTriple.commutatorCLM
        ⟨circleOpOfContinuous f,
          (circleOpOfContinuous_mem_circleSmoothSubspace_iff f).mpr hf⟩ =
      circleOpMul ((-Complex.I) • circleDeriv f) := by
  refine DFunLike.coe_injective (Continuous.ext_on isSelfAdjoint_circleDirac.dense_domain
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) fun ψ hψ ↦ ?_)
  have h1 := OperatorSystemSpectralTriple.commutatorCLM_apply_coe circleSpectralTriple
    ⟨circleOpOfContinuous f, (circleOpOfContinuous_mem_circleSmoothSubspace_iff f).mpr hf⟩ ⟨ψ, hψ⟩
  have h2 := LinearPMap.commutatorCLM_apply_coe circleDirac isSelfAdjoint_circleDirac.dense_domain
    (isOperatorLipschitz_circleOpMul hf) ⟨ψ, hψ⟩
  rw [← commutatorCLM_circleDirac hf, h2]
  exact h1

@[simp] theorem lipSeminorm_circleSpectralTriple (f : C(CircleSpace, ℂ))
    (hf : f ∈ circleSmoothSubmodule) :
    circleSpectralTriple.lipSeminorm (circleOpOfContinuous f) = ‖circleDeriv f‖ := by
  have hmem : (circleOpOfContinuous f : circleSpectralTriple.opSys) ∈
      circleSpectralTriple.denseSubspace :=
    (circleOpOfContinuous_mem_circleSmoothSubspace_iff f).mpr hf
  rw [circleSpectralTriple.lipSeminorm_of_mem hmem,
    commutatorCLM_circleSpectralTriple f hf, norm_circleOpMul, norm_smul, norm_neg,
    Complex.norm_I, one_mul]

end DiracAndTriple

/-! ### 4. Geodesic Lipschitz Constant and Weak-`*` Compatibility -/

section LipschitzAndWeakStar

/-- Geodesic Lipschitz bound `‖f x - f y‖ ≤ ‖f'‖ * dist x y` on `CircleSpace`. -/
theorem norm_sub_le_norm_circleDeriv_mul_dist {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) (x y : CircleSpace) :
    ‖f x - f y‖ ≤ ‖circleDeriv f‖ * dist x y := by
  let rep := AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (x - y)
  have hrep_coe : (rep.1 : CircleSpace) = x - y := AddCircle.coe_equivIoc
  have hrep_abs : |rep.1| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos Real.two_pi_pos, abs_le]; exact ⟨by linarith [rep.2.1], by linarith [rep.2.2]⟩
  have hdist : dist x y = |rep.1| := by
    rw [dist_eq_norm, ← hrep_coe,
      (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr hrep_abs]
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hx_eq : x = ((u + rep.1 : ℝ) : CircleSpace) := by
    rw [AddCircle.coe_add, hrep_coe, add_sub_cancel]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s : ℝ ↦ f (s : CircleSpace))
    (fun s _ ↦ (hasDerivAt_of_mem_circleSmoothSubmodule hf s).differentiableAt)
    (fun s _ ↦ by
      rw [(hasDerivAt_of_mem_circleSmoothSubmodule hf s).deriv]
      exact ContinuousMap.norm_coe_le_norm (circleDeriv f) (s : CircleSpace))
    convex_univ (Set.mem_univ u) (Set.mem_univ (u + rep.1))
  rwa [← hx_eq, show (u + rep.1) - u = rep.1 by ring, Real.norm_eq_abs, ← hdist] at hmvt

/-- Exact equality between Connes's Lipschitz seminorm `‖[D, f]‖` and the geodesic Lipschitz
constant on `CircleSpace` (`[C89, Prop. 1]`). -/
theorem lipSeminorm_circleSpectralTriple_eq_sSup (f : C(CircleSpace, ℂ))
    (hf : f ∈ circleSmoothSubmodule) :
    circleSpectralTriple.lipSeminorm (circleOpOfContinuous f) =
      sSup { r : ℝ | ∃ x y : CircleSpace, x ≠ y ∧ r = ‖f x - f y‖ / dist x y } := by
  rw [lipSeminorm_circleSpectralTriple f hf]
  let S : Set ℝ := { r : ℝ | ∃ x y : CircleSpace, x ≠ y ∧ r = ‖f x - f y‖ / dist x y }
  have hne : (0 : CircleSpace) ≠ (Real.pi : CircleSpace) := fun h ↦ by
    have h0 : (0 : ℝ) ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.two_pi_pos]⟩
    have hpi : Real.pi ∈ Set.Ico 0 (0 + 2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    linarith [(AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hpi).mp h, Real.pi_pos]
  have hS_ne : S.Nonempty := ⟨_, 0, (Real.pi : CircleSpace), hne, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖circleDeriv f‖, fun _ ⟨x, y, _, hr⟩ ↦ hr ▸
    div_le_of_le_mul₀ dist_nonneg (norm_nonneg _) (norm_sub_le_norm_circleDeriv_mul_dist hf x y)⟩
  have hS_nonneg : 0 ≤ sSup S := Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦
    hr ▸ div_nonneg (norm_nonneg _) dist_nonneg
  refine le_antisymm ?_ (csSup_le hS_ne fun _ ⟨x, y, _, hr⟩ ↦ hr ▸
    div_le_of_le_mul₀ dist_nonneg (norm_nonneg _) (norm_sub_le_norm_circleDeriv_mul_dist hf x y))
  refine (ContinuousMap.norm_le (circleDeriv f) hS_nonneg).mpr fun x ↦ ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  let hseq : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hseq_pos (n : ℕ) : 0 < hseq n := by positivity
  have hseq_le (n : ℕ) : |hseq n| ≤ |2 * Real.pi| / 2 := by
    rw [abs_of_pos (hseq_pos n), abs_of_pos Real.two_pi_pos]
    have h1 : hseq n ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith [Real.two_le_pi]
  have hdist (n : ℕ) : dist ((t + hseq n : ℝ) : CircleSpace) (t : CircleSpace) = hseq n := by
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left,
      (AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) Real.two_pi_pos.ne').mpr (hseq_le n),
      abs_of_pos (hseq_pos n)]
  have hne_n (n : ℕ) : ((t + hseq n : ℝ) : CircleSpace) ≠ (t : CircleSpace) := by
    intro heq
    have hd0 : dist ((t + hseq n : ℝ) : CircleSpace) (t : CircleSpace) = 0 := by
      rw [heq, dist_self]
    rw [hdist n] at hd0
    exact (hseq_pos n).ne' hd0
  have hbound (n : ℕ) :
      ‖(hseq n)⁻¹ • (f ((t + hseq n : ℝ) : CircleSpace) - f (t : CircleSpace))‖ ≤ sSup S := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hseq_pos n)), inv_mul_eq_div]
    exact le_csSup hS_bdd ⟨((t + hseq n : ℝ) : CircleSpace), (t : CircleSpace), hne_n n,
      by rw [hdist n]⟩
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_of_mem_circleSmoothSubmodule hf t)
  have hseq_tend : Tendsto hseq atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
     Eventually.of_forall fun n ↦ (hseq_pos n).ne'⟩
  exact le_of_tendsto ((hslope.comp hseq_tend).norm) (Eventually.of_forall hbound)

/-- The circle spectral triple's Connes metric is finite, separates states, and induces the
weak-`*` topology on `circleOpSys.stateSpace` (`AgreesWithWeakStar`). -/
theorem circleSpectralTriple_agreesWithWeakStar : circleSpectralTriple.AgreesWithWeakStar := by
  let B₀ : Set C(CircleSpace, ℂ) :=
    { g : C(CircleSpace, ℂ) | ∃ f ∈ circleSmoothSubmodule, ‖circleDeriv f‖ ≤ 1 ∧
      g = f - (f 0) • (1 : C(CircleSpace, ℂ)) }
  have hB₀_val : ∀ g ∈ B₀, ∀ x : CircleSpace, g x ∈ Metric.closedBall (0 : ℂ) Real.pi := by
    rintro g ⟨f, hf, hder, rfl⟩ x
    simp only [Metric.mem_closedBall, dist_zero_right, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    calc ‖f x - f 0‖ ≤ ‖circleDeriv f‖ * dist x 0 := norm_sub_le_norm_circleDeriv_mul_dist hf x 0
      _ ≤ 1 * ‖x‖ := by rw [dist_zero_right]; exact mul_le_mul_of_nonneg_right hder (norm_nonneg _)
      _ ≤ Real.pi := by
          rw [one_mul]; simpa [abs_of_pos Real.two_pi_pos] using
            AddCircle.norm_le_half_period (2 * Real.pi) (x := x) Real.two_pi_pos.ne'
  let K₀ : Set (BoundedContinuousFunction CircleSpace ℂ) :=
    BoundedContinuousFunction.mkOfCompact '' B₀
  have hK₀_compact : IsCompact (closure K₀) := by
    refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : ℂ) Real.pi)
      (isCompact_closedBall 0 Real.pi) K₀
      (fun _ x ⟨g, hg, hgx⟩ ↦ hgx ▸ hB₀_val g hg x) ?_
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    rintro y hy ⟨_, g, ⟨f, hf, hder, rfl⟩, rfl⟩
    rw [dist_eq_norm]
    change ‖(f x - f 0 * 1) - (f y - f 0 * 1)‖ < ε
    rw [show (f x - f 0 * 1) - (f y - f 0 * 1) = f x - f y by ring]
    calc ‖f x - f y‖ ≤ ‖circleDeriv f‖ * dist x y := norm_sub_le_norm_circleDeriv_mul_dist hf x y
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hder dist_nonneg
      _ < ε := by simpa [dist_comm] using hy
  let eBCF : BoundedContinuousFunction CircleSpace ℂ →L[ℂ] circleSpectralTriple.opSys :=
    (circleOpOfContinuous.comp
      (ContinuousMap.linearIsometryBoundedOfCompact CircleSpace ℂ ℂ).symm.toLinearMap).mkContinuous
      1 fun g ↦ by
        change ‖circleOpOfContinuous g.toContinuousMap‖ ≤ 1 * ‖g‖
        rw [norm_circleOpOfContinuous, one_mul]; rfl
  let B₁ : Set circleSpectralTriple.opSys := circleOpOfContinuous '' B₀
  have hB₁_tb : TotallyBounded B₁ := by
    have hB₁_eq : B₁ = eBCF '' K₀ := by
      ext x; simp only [B₁, K₀, Set.mem_image]
      exact ⟨fun ⟨g, hg, hx⟩ ↦ ⟨BoundedContinuousFunction.mkOfCompact g, ⟨g, hg, rfl⟩, hx⟩,
        fun ⟨_, ⟨g, hg, rfl⟩, hx⟩ ↦ ⟨g, hg, hx⟩⟩
    rw [hB₁_eq]
    exact (hK₀_compact.image eBCF.continuous).totallyBounded.subset (Set.image_mono subset_closure)
  refine circleSpectralTriple.agreesWithWeakStar_of_totallyBounded hB₁_tb fun x hx ↦ ?_
  let x₀ : circleOpSys := x.1
  let f : C(CircleSpace, ℂ) := continuousOfCircleOp x₀
  have hf : f ∈ circleSmoothSubmodule := (mem_circleSmoothSubspace_iff x₀).mp x.2
  have hder : ‖circleDeriv f‖ ≤ 1 := by
    have hxeq : (circleOpOfContinuous f : circleSpectralTriple.opSys) = x.1 :=
      circleOpOfContinuous_continuousOfCircleOp x₀
    rwa [← lipSeminorm_circleSpectralTriple f hf, hxeq]
  let g : C(CircleSpace, ℂ) := f - (f 0) • (1 : C(CircleSpace, ℂ))
  refine ⟨circleOpOfContinuous g, ⟨g, ⟨f, hf, hder, rfl⟩, rfl⟩, f 0, ?_⟩
  change x₀ = circleOpOfContinuous g + (f 0) • (1 : circleOpSys)
  dsimp only [g]
  rw [map_sub, map_smul, circleOpOfContinuous_one, circleOpOfContinuous_continuousOfCircleOp,
    sub_add_cancel]

end LipschitzAndWeakStar

/-! ### 5. Fejér Kernel and First-Moment Convergence on `CircleSpace` -/

section FejerKernel

private def rescaledUnitCircle : CircleSpace ≃+ UnitAddCircle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

private def rescaledUnitCircleHomeo : CircleSpace ≃ₜ UnitAddCircle :=
  AddCircle.homeomorphAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero

private lemma rescaledUnitCircle_mp :
    MeasurePreserving rescaledUnitCircleHomeo.toMeasurableEquiv
      circleHaar (AddCircle.haarAddCircle (T := 1)) :=
  AddMonoidHom.measurePreserving (f := rescaledUnitCircle.toAddMonoidHom)
    rescaledUnitCircleHomeo.continuous rescaledUnitCircle.surjective
    (by simp [MeasureTheory.IsProbabilityMeasure.measure_univ])

private lemma fourier_rescaledUnitCircle (k : ℤ) (x : CircleSpace) :
    fourier (T := 1) k (rescaledUnitCircle x) = fourier (T := 2 * Real.pi) k x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change fourier (T := 1) k ((t * ((2 * Real.pi)⁻¹ * 1) : ℝ) : UnitAddCircle) =
    fourier (T := 2 * Real.pi) k (t : CircleSpace)
  rw [fourier_coe_apply, fourier_coe_apply]; congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

private lemma norm_rescaledUnitCircle (x : CircleSpace) :
    ‖rescaledUnitCircle x‖ = (2 * Real.pi)⁻¹ * ‖x‖ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖((t * ((2 * Real.pi)⁻¹ * 1) : ℝ) : UnitAddCircle)‖ = _
  have h := AddCircle.norm_coe_mul (2 * Real.pi) t (2 * Real.pi)⁻¹
  rw [inv_mul_cancel₀ Real.two_pi_pos.ne', abs_inv, abs_of_pos Real.two_pi_pos] at h
  simpa [mul_comm t] using h

/-- The Fejér kernel `F_n` on `CircleSpace = AddCircle (2 * π)`. -/
def circleFejerKernel (n : ℕ) (x : CircleSpace) : ℝ :=
  PaperLib.AddCircle.fejerKernel n (rescaledUnitCircle x)

theorem circleFejerKernel_def (n : ℕ) (x : CircleSpace) :
    circleFejerKernel n x =
      PaperLib.AddCircle.fejerKernel n
        (AddCircle.equivAddCircle (2 * Real.pi) 1 Real.two_pi_pos.ne' one_ne_zero x) := by rfl

theorem circleFejerKernel_nonneg (n : ℕ) (x : CircleSpace) : 0 ≤ circleFejerKernel n x :=
  PaperLib.AddCircle.fejerKernel_nonneg n (rescaledUnitCircle x)

@[fun_prop] theorem continuous_circleFejerKernel (n : ℕ) : Continuous (circleFejerKernel n) :=
  (PaperLib.AddCircle.continuous_fejerKernel n).comp rescaledUnitCircleHomeo.continuous

theorem integral_circleFejerKernel {n : ℕ} (hn : 0 < n) :
    ∫ x : CircleSpace, circleFejerKernel n x ∂AddCircle.haarAddCircle (T := 2 * Real.pi) = 1 := by
  change ∫ x : CircleSpace,
      PaperLib.AddCircle.fejerKernel n (rescaledUnitCircleHomeo.toMeasurableEquiv x)
      ∂circleHaar = 1
  rw [rescaledUnitCircle_mp.integral_comp' (PaperLib.AddCircle.fejerKernel n),
    AddCircle.integral_haarAddCircle (T := 1), inv_one, one_smul]
  exact PaperLib.AddCircle.integral_fejerKernel hn

theorem fourierCoeff_circleFejerKernel (n : ℕ) (k : ℤ) :
    fourierCoeff (fun x : CircleSpace ↦ (circleFejerKernel n x : ℂ)) k =
      if k.natAbs < n then ((1 - (k.natAbs : ℝ) / n : ℝ) : ℂ) else 0 := by
  have heq : (fun x : CircleSpace ↦ fourier (T := 2 * Real.pi) (-k) x *
      (circleFejerKernel n x : ℂ)) =
      fun x ↦ fourier (T := 1) (-k) (rescaledUnitCircleHomeo.toMeasurableEquiv x) *
        (PaperLib.AddCircle.fejerKernel n (rescaledUnitCircleHomeo.toMeasurableEquiv x) : ℂ) := by
    ext x
    change _ = fourier (T := 1) (-k) (rescaledUnitCircle x) *
      (PaperLib.AddCircle.fejerKernel n (rescaledUnitCircle x) : ℂ)
    rw [fourier_rescaledUnitCircle, circleFejerKernel]
  change ∫ x, fourier (T := 2 * Real.pi) (-k) x • (circleFejerKernel n x : ℂ) ∂circleHaar = _
  simp_rw [smul_eq_mul]
  rw [heq, rescaledUnitCircle_mp.integral_comp'
      (fun u : UnitAddCircle ↦
        fourier (T := 1) (-k) u * (PaperLib.AddCircle.fejerKernel n u : ℂ))]
  have hfc := PaperLib.AddCircle.fourierCoeff_fejerKernel n k
  simp only [fourierCoeff, smul_eq_mul] at hfc
  rw [hfc, PaperLib.AddCircle.bartlettWeight_def]
  split_ifs <;> simp

theorem circleFejerKernel_eq_sum {n : ℕ} (_hn : 0 < n) (x : CircleSpace) :
    (circleFejerKernel n x : ℂ) =
      ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        ((1 - (k.natAbs : ℝ) / n : ℝ) : ℂ) * fourier (T := 2 * Real.pi) k x := by
  change (PaperLib.AddCircle.fejerKernel n (rescaledUnitCircle x) : ℂ) = _
  rw [PaperLib.AddCircle.ofReal_fejerKernel_eq_sum_bartlettWeight]
  simp_rw [fourier_rescaledUnitCircle]
  have hsub : Finset.Icc (-(n : ℤ) + 1) (n - 1) ⊆ Finset.Icc (-(n : ℤ)) n := by
    intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hlt : k.natAbs < n := by zify; cases abs_cases k <;> omega
    rw [PaperLib.AddCircle.bartlettWeight_of_lt hlt]
  · intro k hk hkn
    rw [Finset.mem_Icc] at hk hkn
    have hle : n ≤ k.natAbs := by zify; cases abs_cases k <;> omega
    simp [PaperLib.AddCircle.bartlettWeight_of_le hle]

/-- Convolution with the Fejér kernel on `C(CircleSpace, ℂ)`. -/
def circleFejerConv (n : ℕ) (f : C(CircleSpace, ℂ)) : C(CircleSpace, ℂ) where
  toFun x := ∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * f (x - y) ∂circleHaar
  continuous_toFun := MeasureTheory.continuous_of_dominated
    (bound := fun y : CircleSpace ↦ ‖circleFejerKernel n y‖ * ‖f‖)
    (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun _ ↦ Eventually.of_forall fun y ↦ by
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _) (norm_nonneg _))
    (((continuous_circleFejerKernel n).norm.mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (Eventually.of_forall fun _ ↦ by fun_prop)

theorem circleFejerConv_apply (n : ℕ) (f : C(CircleSpace, ℂ)) (x : CircleSpace) :
    circleFejerConv n f x =
      ∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * f (x - y)
        ∂AddCircle.haarAddCircle (T := 2 * Real.pi) := by rfl

theorem circleFejerConv_eq_sum_fourierCoeff {n : ℕ} (hn : 0 < n) (f : C(CircleSpace, ℂ))
    (x : CircleSpace) :
    circleFejerConv n f x =
      ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        ((1 - (k.natAbs : ℝ) / n : ℝ) : ℂ) * fourierCoeff f k * fourier (T := 2 * Real.pi) k x := by
  rw [circleFejerConv_apply]
  have hfun : (fun y : CircleSpace ↦ (circleFejerKernel n y : ℂ) * f (x - y)) =
      fun y ↦ ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        ((1 - (k.natAbs : ℝ) / n : ℝ) : ℂ) * (fourier (T := 2 * Real.pi) k y * f (x - y)) := by
    ext y; rw [circleFejerKernel_eq_sum hn y, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, MeasureTheory.integral_finsetSum _
    (fun _ _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mul_assoc]; congr 1
  rw [← integral_sub_left_eq_self
    (fun z : CircleSpace ↦ fourier (T := 2 * Real.pi) k z * f (x - z)) circleHaar x]
  have hfour (z : CircleSpace) :
      fourier (T := 2 * Real.pi) k (x - z) * f (x - (x - z)) =
        fourier (T := 2 * Real.pi) k x * (fourier (T := 2 * Real.pi) (-k) z * f z) := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [← AddCircle.coe_sub, ← AddCircle.coe_sub, sub_sub_cancel, fourier_coe_apply,
      fourier_coe_apply, fourier_coe_apply]
    push_cast
    rw [show 2 * Real.pi * Complex.I * k * (t - s) / (2 * Real.pi) =
        2 * Real.pi * Complex.I * k * t / (2 * Real.pi) +
          2 * Real.pi * Complex.I * (-k) * s / (2 * Real.pi) by ring, Complex.exp_add]
    ring
  simp_rw [hfour, integral_const_mul, mul_comm (fourier (T := 2 * Real.pi) k x)]; rfl

theorem fourierCoeff_circleFejerConv (n : ℕ) (f : C(CircleSpace, ℂ)) (k : ℤ) :
    fourierCoeff (circleFejerConv n f) k =
      fourierCoeff (fun y : CircleSpace ↦ (circleFejerKernel n y : ℂ)) k * fourierCoeff f k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hz : circleFejerConv 0 f = 0 := by ext x; simp [circleFejerConv_apply, circleFejerKernel]
    have hzk : (fun y : CircleSpace ↦ (circleFejerKernel 0 y : ℂ)) = 0 := by
      ext y; simp [circleFejerKernel]
    rw [hz, hzk]; simp [fourierCoeff]
  · have hsum_fn : (circleFejerConv n f : CircleSpace → ℂ) =
        ∑ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), fun x : CircleSpace ↦
          (((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * fourierCoeff f m) *
            fourier (T := 2 * Real.pi) m x := by
      ext x; simp [circleFejerConv_eq_sum_fourierCoeff hn f x]
    have hint : ∀ m ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1), Integrable (fun x : CircleSpace ↦
        (((1 - (m.natAbs : ℝ) / n : ℝ) : ℂ) * fourierCoeff f m) *
          fourier (T := 2 * Real.pi) m x) circleHaar :=
      fun _ _ ↦ Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
    rw [hsum_fn, congr_fun (fourierCoeff.sum _ _ hint) k, Finset.sum_apply,
      fourierCoeff_circleFejerKernel]
    simp_rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
    by_cases hk : k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1)
    · have hlt : k.natAbs < n := by
        rw [Finset.mem_Icc] at hk; zify; cases abs_cases k <;> omega
      rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [hmk.symm]) (fun h ↦ absurd hk h)]
      simp [hlt]
    · have hge : ¬ k.natAbs < n := by
        rw [Finset.mem_Icc] at hk; zify; cases abs_cases k <;> omega
      rw [Finset.sum_eq_zero fun m hm ↦ by have hmk : k ≠ m := fun h ↦ hk (h ▸ hm); simp [hmk]]
      simp [hge]

theorem norm_circleFejerConv_le (n : ℕ) (f : C(CircleSpace, ℂ)) : ‖circleFejerConv n f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
  rw [circleFejerConv_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [circleFejerKernel]
  · calc ‖∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * f (x - y) ∂circleHaar‖
        ≤ ∫ y : CircleSpace, ‖(circleFejerKernel n y : ℂ) * f (x - y)‖ ∂circleHaar :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : CircleSpace, circleFejerKernel n y * ‖f‖ ∂circleHaar := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((continuous_circleFejerKernel n).mul continuous_const).integrable_of_hasCompactSupport
              (.of_compactSpace _)) (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (circleFejerKernel_nonneg n y)]
          exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm f _)
            (circleFejerKernel_nonneg n y)
      _ = ‖f‖ := by rw [integral_mul_const, integral_circleFejerKernel hn, one_mul]

theorem circleFejerConv_nonneg (n : ℕ) {f : C(CircleSpace, ℂ)} (hf : ∀ x : CircleSpace, 0 ≤ f x) :
    ∀ x : CircleSpace, 0 ≤ circleFejerConv n f x := fun x ↦ by
  rw [circleFejerConv_apply]
  have hreal : (fun y : CircleSpace ↦ (circleFejerKernel n y : ℂ) * f (x - y)) =
      fun y ↦ ((circleFejerKernel n y * (f (x - y)).re : ℝ) : ℂ) := by
    ext y
    have hfeq : f (x - y) = ((f (x - y)).re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp (hf (x - y))).2.symm
    rw [hfeq]; push_cast; rfl
  rw [hreal, show (∫ y, ((circleFejerKernel n y * (f (x - y)).re : ℝ) : ℂ) ∂circleHaar) =
      ((∫ y, circleFejerKernel n y * (f (x - y)).re ∂circleHaar : ℝ) : ℂ) from integral_ofReal]
  exact Complex.nonneg_iff.mpr ⟨integral_nonneg fun y ↦
    mul_nonneg (circleFejerKernel_nonneg n y) (Complex.nonneg_iff.mp (hf (x - y))).1, rfl⟩

@[simp] theorem circleFejerConv_one {n : ℕ} (hn : 0 < n) :
    circleFejerConv n (1 : C(CircleSpace, ℂ)) = 1 := by
  ext x; rw [circleFejerConv_apply]; simp only [ContinuousMap.one_apply, mul_one]
  rw [show (∫ y, (circleFejerKernel n y : ℂ) ∂circleHaar) =
      ((∫ y, circleFejerKernel n y ∂circleHaar : ℝ) : ℂ) from integral_ofReal,
    integral_circleFejerKernel hn, Complex.ofReal_one]

theorem circleFejerConv_add (n : ℕ) (f g : C(CircleSpace, ℂ)) :
    circleFejerConv n (f + g) = circleFejerConv n f + circleFejerConv n g := by
  ext x; simp only [circleFejerConv_apply, ContinuousMap.add_apply, mul_add]
  exact integral_add
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))

theorem circleFejerConv_smul (n : ℕ) (c : ℂ) (f : C(CircleSpace, ℂ)) :
    circleFejerConv n (c • f) = c • circleFejerConv n f := by
  ext x
  simp only [circleFejerConv_apply, ContinuousMap.smul_apply, smul_eq_mul,
    show ∀ y, (circleFejerKernel n y : ℂ) * (c * f (x - y)) =
      c * ((circleFejerKernel n y : ℂ) * f (x - y)) by intro y; ring]
  exact integral_const_mul _ _

theorem circleFejerConv_mem_circleSmoothSubmodule (n : ℕ) (f : C(CircleSpace, ℂ)) :
    circleFejerConv n f ∈ circleSmoothSubmodule := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show circleFejerConv 0 f = 0 from by ext x; simp [circleFejerConv_apply, circleFejerKernel]]
    exact circleSmoothSubmodule.zero_mem
  · have hsum : circleFejerConv n f = ∑ k ∈ Finset.Icc (-(n : ℤ) + 1) (n - 1),
        (((1 - (k.natAbs : ℝ) / n : ℝ) : ℂ) * fourierCoeff f k) • fourier (T := 2 * Real.pi) k := by
      ext x; rw [circleFejerConv_eq_sum_fourierCoeff hn f x]
      simp [ContinuousMap.sum_apply, smul_eq_mul, mul_assoc]
    rw [hsum]
    exact circleSmoothSubmodule.sum_mem fun k _ ↦
      circleSmoothSubmodule.smul_mem _ (fourier_mem_circleSmoothSubmodule k)

theorem circleDeriv_circleFejerConv (n : ℕ) {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) :
    circleDeriv (circleFejerConv n f) = circleFejerConv n (circleDeriv f) := by
  rw [← sub_eq_zero]
  refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero _ fun k ↦ ?_
  have hint1 : Integrable (circleDeriv (circleFejerConv n f)) circleHaar :=
    (circleDeriv _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint2 : Integrable (circleFejerConv n (circleDeriv f)) circleHaar :=
    (circleFejerConv n _).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hneg : fourierCoeff (-⇑(circleFejerConv n (circleDeriv f))) k =
      -fourierCoeff (circleFejerConv n (circleDeriv f)) k := by
    rw [show (-⇑(circleFejerConv n (circleDeriv f))) =
        fun x ↦ (-1 : ℂ) * circleFejerConv n (circleDeriv f) x from by ext x; simp,
      fourierCoeff.const_mul, neg_one_mul]
  have hsub :
      fourierCoeff (⇑(circleDeriv (circleFejerConv n f) - circleFejerConv n (circleDeriv f))) k =
      fourierCoeff (circleDeriv (circleFejerConv n f)) k -
        fourierCoeff (circleFejerConv n (circleDeriv f)) k := by
    simpa [sub_eq_add_neg, hneg] using congr_fun (fourierCoeff.add hint1 hint2.neg) k
  rw [hsub, fourierCoeff_circleDeriv (circleFejerConv_mem_circleSmoothSubmodule n f) k,
    fourierCoeff_circleFejerConv, fourierCoeff_circleFejerConv, fourierCoeff_circleDeriv hf k]
  ring

theorem norm_circleDeriv_circleFejerConv_le (n : ℕ) {f : C(CircleSpace, ℂ)}
    (hf : f ∈ circleSmoothSubmodule) : ‖circleDeriv (circleFejerConv n f)‖ ≤ ‖circleDeriv f‖ := by
  rw [circleDeriv_circleFejerConv n hf]; exact norm_circleFejerConv_le n (circleDeriv f)

/-- The first moment `γ_n = (2π)⁻¹ ∫_{-π}^π F_n(y) |y| dy` of the Fejér kernel on `CircleSpace`. -/
def circleFejerFirstMoment (n : ℕ) : ℝ :=
  ∫ y : CircleSpace, circleFejerKernel n y * dist (0 : CircleSpace) y
    ∂AddCircle.haarAddCircle (T := 2 * Real.pi)

theorem circleFejerFirstMoment_def (n : ℕ) :
    circleFejerFirstMoment n = ∫ y : CircleSpace, circleFejerKernel n y * dist (0 : CircleSpace) y
      ∂AddCircle.haarAddCircle (T := 2 * Real.pi) := by rfl

theorem circleFejerFirstMoment_nonneg (n : ℕ) : 0 ≤ circleFejerFirstMoment n := by
  rw [circleFejerFirstMoment_def]
  exact integral_nonneg fun y ↦ mul_nonneg (circleFejerKernel_nonneg n y) dist_nonneg

/-- The Fejér first moments `γ_n` converge to `0` as `n → ∞`. -/
theorem tendsto_circleFejerFirstMoment : Tendsto circleFejerFirstMoment atTop (𝓝 0) := by
  have hbound (n : ℕ) (hn : 0 < n) :
      circleFejerFirstMoment n ≤ (4 * Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [circleFejerFirstMoment_def]
    have hpull : (fun y : CircleSpace ↦ circleFejerKernel n y * dist (0 : CircleSpace) y) =
        fun y ↦ (2 * Real.pi) *
          (PaperLib.AddCircle.fejerKernel n (rescaledUnitCircleHomeo.toMeasurableEquiv y) *
            ‖rescaledUnitCircleHomeo.toMeasurableEquiv y‖) := by
      ext y
      change circleFejerKernel n y * dist (0 : CircleSpace) y =
        (2 * Real.pi) *
          (PaperLib.AddCircle.fejerKernel n (rescaledUnitCircle y) * ‖rescaledUnitCircle y‖)
      rw [circleFejerKernel, dist_zero_left, norm_rescaledUnitCircle]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
      field_simp [h2pi]
    rw [hpull, integral_const_mul, rescaledUnitCircle_mp.integral_comp'
        (fun u : UnitAddCircle ↦ PaperLib.AddCircle.fejerKernel n u * ‖u‖),
      AddCircle.integral_haarAddCircle (T := 1), inv_one, one_smul]
    have hsqrt : ∫ u : UnitAddCircle, PaperLib.AddCircle.fejerKernel n u * ‖u‖ ≤
        ∫ u : UnitAddCircle, PaperLib.AddCircle.fejerKernel n u * ‖u‖ ^ (1 / 2 : ℝ) := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun u ↦
          mul_nonneg (PaperLib.AddCircle.fejerKernel_nonneg n u) (norm_nonneg u))
        (((PaperLib.AddCircle.continuous_fejerKernel n).mul
          (continuous_norm.rpow_const fun _ ↦
            Or.inr (by norm_num))).integrable_of_hasCompactSupport
          (.of_compactSpace _)) (Eventually.of_forall fun u ↦ ?_)
      have hu1 : ‖u‖ ≤ 1 :=
        (AddCircle.norm_le_half_period 1 (x := u) one_ne_zero).trans (by norm_num)
      have hpow : ‖u‖ ≤ ‖u‖ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        nlinarith [Real.sq_sqrt (norm_nonneg u), Real.sqrt_nonneg ‖u‖, norm_nonneg u]
      exact mul_le_mul_of_nonneg_left hpow (PaperLib.AddCircle.fejerKernel_nonneg n u)
    have hfrac := PaperLib.AddCircle.integral_fejerKernel_mul_norm_rpow_le hn
      (α := 1 / 2) (by norm_num) (by norm_num)
    norm_num at hfrac
    calc (2 * Real.pi) * ∫ u : UnitAddCircle, PaperLib.AddCircle.fejerKernel n u * ‖u‖
        ≤ (2 * Real.pi) *
            ∫ u : UnitAddCircle, PaperLib.AddCircle.fejerKernel n u * ‖u‖ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt Real.two_pi_pos.le
      _ ≤ (2 * Real.pi) * (2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac Real.two_pi_pos.le
      _ = (4 * Real.pi) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
    (Eventually.of_forall circleFejerFirstMoment_nonneg) (eventually_gt_atTop 0 |>.mono hbound)
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  simpa using h0.const_mul (4 * Real.pi)

/-- Uniform approximation rate `‖f - F_n * f‖ ≤ γ_n * ‖[D, f]‖` for `f ∈ C^∞(S¹)`. -/
theorem norm_sub_circleFejerConv_le {n : ℕ} (hn : 0 < n) (f : C(CircleSpace, ℂ))
    (hf : f ∈ circleSmoothSubmodule) :
    ‖f - circleFejerConv n f‖ ≤
      circleFejerFirstMoment n * circleSpectralTriple.lipSeminorm (circleOpOfContinuous f) := by
  rw [lipSeminorm_circleSpectralTriple f hf]
  refine (ContinuousMap.norm_le _
    (mul_nonneg (circleFejerFirstMoment_nonneg n) (norm_nonneg _))).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, circleFejerConv_apply]
  have hfx : f x = ∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * f x ∂circleHaar := by
    rw [integral_mul_const, show (∫ y, (circleFejerKernel n y : ℂ) ∂circleHaar) =
        ((∫ y, circleFejerKernel n y ∂circleHaar : ℝ) : ℂ) from integral_ofReal,
      integral_circleFejerKernel hn, Complex.ofReal_one, one_mul]
  have hdiff : f x - ∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * f (x - y) ∂circleHaar =
      ∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * (f x - f (x - y)) ∂circleHaar := by
    conv_lhs => rw [hfx]
    rw [← integral_sub
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hdiff]
  calc ‖∫ y : CircleSpace, (circleFejerKernel n y : ℂ) * (f x - f (x - y)) ∂circleHaar‖
      ≤ ∫ y : CircleSpace, ‖(circleFejerKernel n y : ℂ) * (f x - f (x - y))‖ ∂circleHaar :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : CircleSpace, circleFejerKernel n y * (‖circleDeriv f‖ * dist (0 : CircleSpace) y)
          ∂circleHaar := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((continuous_circleFejerKernel n).mul
            (continuous_const.mul
              (continuous_const.dist continuous_id))).integrable_of_hasCompactSupport
            (.of_compactSpace _)) (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (circleFejerKernel_nonneg n y)]
        refine mul_le_mul_of_nonneg_left ?_ (circleFejerKernel_nonneg n y)
        have hdist : dist x (x - y) = dist (0 : CircleSpace) y := by
          rw [dist_eq_norm, dist_eq_norm, sub_sub_cancel, zero_sub, norm_neg]
        simpa [hdist] using norm_sub_le_norm_circleDeriv_mul_dist hf x (x - y)
    _ = circleFejerFirstMoment n * ‖circleDeriv f‖ := by
        simp_rw [mul_left_comm (circleFejerKernel n _) ‖circleDeriv f‖]
        rw [integral_const_mul, mul_comm, circleFejerFirstMoment_def]

end FejerKernel

end

end Papers.arxiv_2005_08544
