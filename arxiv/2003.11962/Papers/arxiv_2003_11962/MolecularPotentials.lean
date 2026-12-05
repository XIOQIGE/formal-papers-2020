module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_11962.ThreeAtomPotential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Three-Atom Stiff Limit, Gradient Geometry, and Radial Divergence

This module formalizes under standard Lean axioms the differential geometry, finite-$\varepsilon$
radial divergence, and stiff-limit convergence for the three-atom molecular benchmark potential
from `arXiv:2003.11962v1`:

* On `threeAtomSlitDomain`, exact gradient `gradient_threeAtomTheta`, norm `(threeAtomRC x)⁻¹`,
  explicit non-unit gradient witness, harmonicity `laplacian_threeAtomTheta`, pointwise
  `effectiveDriftIntegrand`, divergence of `effectiveDiffusionIntegrand threeAtomTheta` under
  `gibbsMeasure` for every finite `ε > 0`, and sharp stiff-limit convergence as `ε → 0⁺` on
  radially truncated fibers `r_c > rMin`.

## Main declarations

* `Papers.arxiv_2003_11962.threeAtomSlitDomain`,
  `Papers.arxiv_2003_11962.isOpen_threeAtomSlitDomain`,
  `Papers.arxiv_2003_11962.volume_threeAtomSlitDomain_compl`,
  `Papers.arxiv_2003_11962.gradient_threeAtomTheta_apply`,
  `Papers.arxiv_2003_11962.gradient_threeAtomTheta`,
  `Papers.arxiv_2003_11962.norm_gradient_threeAtomTheta`,
  `Papers.arxiv_2003_11962.norm_gradient_threeAtomTheta_ne_one_witness`,
  `Papers.arxiv_2003_11962.laplacian_threeAtomTheta`,
  `Papers.arxiv_2003_11962.effectiveDriftIntegrand_threeAtomPotential`,
  `Papers.arxiv_2003_11962.lintegral_effectiveDiffusionIntegrand_threeAtom_eq_top`,
  `Papers.arxiv_2003_11962.not_integrable_effectiveDiffusionIntegrand_threeAtom`,
  `Papers.arxiv_2003_11962.threeAtomTruncatedDiffusionSq`,
  `Papers.arxiv_2003_11962.threeAtomTruncatedDrift`,
  `Papers.arxiv_2003_11962.tendsto_threeAtomTruncatedDiffusionSq_one`,
  `Papers.arxiv_2003_11962.tendsto_threeAtomTruncatedDrift`.

## Source correspondence

* `main2.tex`:
  * , `\eqref{eq:freedriftanalytic}`:
    `threeAtomSlitDomain`, `gradient_threeAtomTheta`, `norm_gradient_threeAtomTheta`,
    `laplacian_threeAtomTheta`, `effectiveDriftIntegrand_threeAtomPotential`,
    `threeAtomTruncatedDiffusionSq`, `threeAtomTruncatedDrift`,
    `tendsto_threeAtomTruncatedDiffusionSq_one`, `tendsto_threeAtomTruncatedDrift`.

## Formalization Notes

* In  around `\eqref{eq:freedriftanalytic}`
  (`main2.tex`, lines 634–641), the paper writes that for
  `ξ₁(x) = θ = atan2(y_c, x_c)` the diffusion coefficient `σ(θ)` is identically `1` "because
  `‖∇ξ₁‖ = 1`", and states the effective drift `b(θ) = -2 k ((θ - π/2)^2 - δθ^2)(θ - π/2)`
  without radial dependence:
  1. On `threeAtomSlitDomain`, `‖∇θ(x)‖ = r_c⁻¹ = (√(x_c^2 + y_c^2))⁻¹`, which is not identically
     `1` (`norm_gradient_threeAtomTheta_ne_one_witness` gives `(1, 2, 0)` with `‖∇θ(x)‖ = 1/2`).
  2. For every finite `ε > 0`, `‖∇θ‖^2 = r_c⁻²` fails to be integrable against the polar weight
     `r_c exp(-(β/(2ε))(r_c - 1)^2)` near `r_c = 0⁺`, so `effectiveDiffusionIntegrand` has
     infinite Gibbs expectation (`lintegral_effectiveDiffusionIntegrand_threeAtom_eq_top` and
     `not_integrable_effectiveDiffusionIntegrand_threeAtom`).
  3. On radially truncated domains `r_c > rMin` with `0 < rMin < 1`, the conditional expectation of
     `r_c⁻²` converges to `1` as `ε → 0⁺` (`tendsto_threeAtomTruncatedDiffusionSq_one`), so the
     formulas in `\eqref{eq:freedriftanalytic}` hold only in the stiff limit `ε → 0⁺` (not at
     finite `ε > 0`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Laplacian Topology

namespace Papers.arxiv_2003_11962

/-! ### Part 3: Gradient, Harmonicity, Finite-ε Divergence, and Stiff Limit -/

section GradientHarmonicityAndStiffLimit

/-- Slit-plane open full-measure domain $\{x \in \mathbb{R}^3 \mid x_c > 0 \lor y_c \neq 0\}$ on
which `threeAtomTheta` is smooth. -/
def threeAtomSlitDomain : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 < x 1 ∨ x 2 ≠ 0}

/-- Openness of `threeAtomSlitDomain`. -/
theorem isOpen_threeAtomSlitDomain : IsOpen threeAtomSlitDomain := by
  have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | 0 < x 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | x 2 ≠ 0} :=
    isOpen_ne_fun (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const
  exact h1.union h2

/-- Full Lebesgue measure of `threeAtomSlitDomain` in $\mathbb{R}^3$. -/
theorem volume_threeAtomSlitDomain_compl : volume threeAtomSlitDomainᶜ = 0 := by
  have hsub : threeAtomSlitDomainᶜ ⊆ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} := by
    intro x hx
    simp only [threeAtomSlitDomain, mem_compl_iff, mem_ofPred_eq, not_or, not_lt,
      not_ne_iff] at hx
    exact hx.2
  have hzero : volume {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} = 0 := by
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
    have hker : {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} =
        (S : Set (EuclideanSpace ℝ (Fin 3))) := by
      ext x
      simp [S, LinearMap.mem_ker]
    rw [hker]
    refine Measure.addHaar_submodule volume S ?_
    intro htop
    have hval : (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
      have hmem : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ S := by
        rw [htop]
        trivial
      exact hmem
    simp at hval
  exact measure_mono_null hsub hzero

private noncomputable def threeAtomToComplexCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 3))) +
    ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp (EuclideanSpace.proj (2 : Fin 3)))

private lemma threeAtomToComplexCLM_apply (x : EuclideanSpace ℝ (Fin 3)) :
    threeAtomToComplexCLM x = (x 1 : ℂ) + (x 2 : ℂ) * Complex.I := by
  simp [threeAtomToComplexCLM, Complex.real_smul]

private lemma threeAtomToComplexCLM_mem_slitPlane {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) : threeAtomToComplexCLM x ∈ Complex.slitPlane := by
  rw [threeAtomToComplexCLM_apply, Complex.mem_slitPlane_iff]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  exact hx

private lemma hasStrictFDerivAt_threeAtomTheta {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) :
    HasStrictFDerivAt threeAtomTheta
      (Complex.imCLM.comp
        (((threeAtomToComplexCLM x)⁻¹ •
          (ContinuousLinearMap.id ℝ ℂ)).comp threeAtomToComplexCLM)) x := by
  have hlog_c :=
    (Complex.hasStrictDerivAt_log (threeAtomToComplexCLM_mem_slitPlane hx)).complexToReal_fderiv
  have hlog : HasStrictFDerivAt (fun y ↦ Complex.log (threeAtomToComplexCLM y))
      (((threeAtomToComplexCLM x)⁻¹ •
        (ContinuousLinearMap.id ℝ ℂ)).comp threeAtomToComplexCLM) x := by
    change HasStrictFDerivAt (fun y ↦ Complex.log (threeAtomToComplexCLM y))
      ((((threeAtomToComplexCLM x)⁻¹ • (1 : ℂ →L[ℂ] ℂ)).restrictScalars ℝ).comp
        threeAtomToComplexCLM) x
    exact hlog_c.comp x threeAtomToComplexCLM.hasStrictFDerivAt
  have him : (fun y ↦ Complex.imCLM (Complex.log (threeAtomToComplexCLM y))) = threeAtomTheta := by
    ext y
    change (Complex.log (threeAtomToComplexCLM y)).im = threeAtomTheta y
    rw [Complex.log_im, threeAtomTheta_apply, threeAtomToComplexCLM_apply]
  rw [← him]
  exact Complex.imCLM.hasStrictFDerivAt.comp x hlog

/-- Coordinate formulas for the gradient of `threeAtomTheta` on `threeAtomSlitDomain`. -/
theorem gradient_threeAtomTheta_apply {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) :
    gradient threeAtomTheta x 0 = 0 ∧
      gradient threeAtomTheta x 1 = -x 2 / ((x 1) ^ 2 + (x 2) ^ 2) ∧
      gradient threeAtomTheta x 2 = x 1 / ((x 1) ^ 2 + (x 2) ^ 2) := by
  have hfd := (hasStrictFDerivAt_threeAtomTheta hx).hasFDerivAt
  have heval (i : Fin 3) :
      (gradient threeAtomTheta x).ofLp i =
        ((threeAtomToComplexCLM x)⁻¹ * threeAtomToComplexCLM (EuclideanSpace.single i 1)).im := by
    have h1 : (gradient threeAtomTheta x).ofLp i =
        inner ℝ (gradient threeAtomTheta x) (EuclideanSpace.single i (1 : ℝ)) := by
      rw [← EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 3) i,
        EuclideanSpace.inner_basisFun_real]
    have h2 : inner ℝ (gradient threeAtomTheta x) (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ threeAtomTheta x (EuclideanSpace.single i (1 : ℝ)) := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)),
        gradient, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2, hfd.fderiv]
    simp
  have hz_inv : (threeAtomToComplexCLM x)⁻¹ =
      ((x 1 / ((x 1) ^ 2 + (x 2) ^ 2) : ℝ) : ℂ) +
        ((-x 2 / ((x 1) ^ 2 + (x 2) ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [threeAtomToComplexCLM_apply, Complex.inv_def, Complex.normSq_add_mul_I]
    apply Complex.ext
    · simp [div_eq_mul_inv]
    · simp [div_eq_mul_inv]
  have hs0 : threeAtomToComplexCLM (EuclideanSpace.single (0 : Fin 3) 1) = 0 := by
    rw [threeAtomToComplexCLM_apply]
    simp
  have hs1 : threeAtomToComplexCLM (EuclideanSpace.single (1 : Fin 3) 1) = 1 := by
    rw [threeAtomToComplexCLM_apply]
    simp
  have hs2 : threeAtomToComplexCLM (EuclideanSpace.single (2 : Fin 3) 1) = Complex.I := by
    rw [threeAtomToComplexCLM_apply]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [heval 0, hs0, mul_zero, Complex.zero_im]
  · rw [heval 1, hz_inv, hs1, mul_one]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  · rw [heval 2, hz_inv, hs2]
    rw [add_mul, mul_assoc, Complex.I_mul_I, mul_neg_one]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.neg_im, neg_zero]

/-- Explicit vector formula for `gradient threeAtomTheta x` on `threeAtomSlitDomain`. -/
theorem gradient_threeAtomTheta {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ threeAtomSlitDomain) :
    gradient threeAtomTheta x =
      !₂[0, -x 2 / ((x 1) ^ 2 + (x 2) ^ 2), x 1 / ((x 1) ^ 2 + (x 2) ^ 2)] := by
  obtain ⟨h0, h1, h2⟩ := gradient_threeAtomTheta_apply hx
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-- Norm of the gradient of `threeAtomTheta` on `threeAtomSlitDomain`:
$\lVert \nabla \theta(x) \rVert = r_c(x)^{-1}$. -/
theorem norm_gradient_threeAtomTheta {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ threeAtomSlitDomain) :
    ‖gradient threeAtomTheta x‖ = (threeAtomRC x)⁻¹ := by
  have hr2_pos : 0 < (x 1) ^ 2 + (x 2) ^ 2 := by
    rcases hx with hx1 | hx2
    · positivity
    · linarith [sq_nonneg (x 1), sq_pos_of_ne_zero hx2]
  have hrc_pos : 0 < threeAtomRC x := Real.sqrt_pos.mpr hr2_pos
  have hsq : ‖gradient threeAtomTheta x‖ ^ 2 = ((threeAtomRC x)⁻¹) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    obtain ⟨h0, h1, h2⟩ := gradient_threeAtomTheta_apply hx
    rw [h0, h1, h2, threeAtomRC_apply]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hr2_pos.le]
    field_simp [hr2_pos.ne']
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hrc_pos.le)).mp hsq

/-- Explicit counterexample showing $\lVert \nabla \theta(x) \rVert \neq 1$ at $x = (1, 2, 0)$ in
`threeAtomSlitDomain`. -/
theorem norm_gradient_threeAtomTheta_ne_one_witness :
    ∃ x ∈ threeAtomSlitDomain, ‖gradient threeAtomTheta x‖ = 1 / 2 ∧
      ‖gradient threeAtomTheta x‖ ≠ 1 := by
  refine ⟨!₂[(1 : ℝ), 2, 0], Or.inl (by norm_num), ?_⟩
  rw [norm_gradient_threeAtomTheta (Or.inl (by norm_num)), threeAtomRC_apply]
  have hsq : √((!₂[(1 : ℝ), 2, 0] 1) ^ 2 + (!₂[(1 : ℝ), 2, 0] 2) ^ 2) = 2 := by
    have h4 : (!₂[(1 : ℝ), 2, 0] 1) ^ 2 + (!₂[(1 : ℝ), 2, 0] 2) ^ 2 = 4 := by norm_num
    rw [h4, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  norm_num

private lemma deriv_threeAtomTheta_coord0 (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 0 1)) t = 0 := by
  have hconst : (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 0 1)) =
      fun _ ↦ threeAtomTheta x := by
    ext s
    simp [threeAtomTheta_apply]
  rw [hconst, deriv_const]

private lemma deriv_threeAtomTheta_coord1 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 1 1)) t =
        -x 2 / ((x 1 + t) ^ 2 + (x 2) ^ 2) := by
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • EuclideanSpace.single 1 1 ∈ threeAtomSlitDomain :=
    (isOpen_threeAtomSlitDomain.preimage
      (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds (by simpa using hx)
  refine hmem_nhds.mono fun t ht ↦ ?_
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (1 : Fin 3) 1)
      (EuclideanSpace.single (1 : Fin 3) 1) t := by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (1 : Fin 3) 1) |>.const_add x
  have hcomp : HasDerivAt (threeAtomTheta ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single 1 1)
      ((Complex.imCLM.comp
        (((threeAtomToComplexCLM (x + t • EuclideanSpace.single 1 1))⁻¹ •
          (ContinuousLinearMap.id ℝ ℂ)).comp threeAtomToComplexCLM))
        (EuclideanSpace.single 1 1)) t :=
    (hasStrictFDerivAt_threeAtomTheta ht).hasFDerivAt.comp_hasDerivAt t hline
  change deriv (threeAtomTheta ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single 1 1) t = _
  rw [hcomp.deriv]
  have hfd := (hasStrictFDerivAt_threeAtomTheta ht).hasFDerivAt
  let xt : EuclideanSpace ℝ (Fin 3) := x + t • EuclideanSpace.single 1 1
  have hval : (Complex.imCLM.comp
      (((threeAtomToComplexCLM xt)⁻¹ • (ContinuousLinearMap.id ℝ ℂ)).comp
        threeAtomToComplexCLM)) (EuclideanSpace.single 1 1) =
      (gradient threeAtomTheta xt).ofLp 1 := by
    have h1 : (gradient threeAtomTheta xt).ofLp 1 =
        inner ℝ (gradient threeAtomTheta xt) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      rw [← EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 3) 1,
        EuclideanSpace.inner_basisFun_real]
    have h2 : inner ℝ (gradient threeAtomTheta xt) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
        fderiv ℝ threeAtomTheta xt (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)),
        gradient, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2, hfd.fderiv]
  have hgrad1 := (gradient_threeAtomTheta_apply ht).2.1
  have hcoord1 : xt 1 = x 1 + t := by simp [xt]
  have hcoord2 : xt 2 = x 2 := by simp [xt]
  rw [hcoord1, hcoord2] at hgrad1
  exact hval.trans hgrad1

private lemma deriv_threeAtomTheta_coord2 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      deriv (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 2 1)) t =
        x 1 / ((x 1) ^ 2 + (x 2 + t) ^ 2) := by
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), x + t • EuclideanSpace.single 2 1 ∈ threeAtomSlitDomain :=
    (isOpen_threeAtomSlitDomain.preimage
      (continuous_const.add (continuous_id.smul continuous_const))).mem_nhds (by simpa using hx)
  refine hmem_nhds.mono fun t ht ↦ ?_
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single (2 : Fin 3) 1)
      (EuclideanSpace.single (2 : Fin 3) 1) t := by
    simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (2 : Fin 3) 1) |>.const_add x
  have hcomp : HasDerivAt (threeAtomTheta ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single 2 1)
      ((Complex.imCLM.comp
        (((threeAtomToComplexCLM (x + t • EuclideanSpace.single 2 1))⁻¹ •
          (ContinuousLinearMap.id ℝ ℂ)).comp threeAtomToComplexCLM))
        (EuclideanSpace.single 2 1)) t :=
    (hasStrictFDerivAt_threeAtomTheta ht).hasFDerivAt.comp_hasDerivAt t hline
  change deriv (threeAtomTheta ∘ fun s : ℝ ↦ x + s • EuclideanSpace.single 2 1) t = _
  rw [hcomp.deriv]
  have hfd := (hasStrictFDerivAt_threeAtomTheta ht).hasFDerivAt
  let xt : EuclideanSpace ℝ (Fin 3) := x + t • EuclideanSpace.single 2 1
  have hval : (Complex.imCLM.comp
      (((threeAtomToComplexCLM xt)⁻¹ • (ContinuousLinearMap.id ℝ ℂ)).comp
        threeAtomToComplexCLM)) (EuclideanSpace.single 2 1) =
      (gradient threeAtomTheta xt).ofLp 2 := by
    have h1 : (gradient threeAtomTheta xt).ofLp 2 =
        inner ℝ (gradient threeAtomTheta xt) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      rw [← EuclideanSpace.basisFun_apply (𝕜 := ℝ) (ι := Fin 3) 2,
        EuclideanSpace.inner_basisFun_real]
    have h2 : inner ℝ (gradient threeAtomTheta xt) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
        fderiv ℝ threeAtomTheta xt (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)),
        gradient, LinearIsometryEquiv.apply_symm_apply]
    rw [h1, h2, hfd.fderiv]
  have hgrad2 := (gradient_threeAtomTheta_apply ht).2.2
  have hcoord1 : xt 1 = x 1 := by simp [xt]
  have hcoord2 : xt 2 = x 2 + t := by simp [xt]
  rw [hcoord1, hcoord2] at hgrad2
  exact hval.trans hgrad2

private lemma contDiffAt_threeAtomTheta {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) : ContDiffAt ℝ 2 threeAtomTheta x := by
  have him : threeAtomTheta = fun y ↦ Complex.imCLM (Complex.log (threeAtomToComplexCLM y)) := by
    ext y; change threeAtomTheta y = (Complex.log (threeAtomToComplexCLM y)).im
    rw [Complex.log_im, threeAtomTheta_apply, threeAtomToComplexCLM_apply]
  rw [him]
  exact Complex.imCLM.contDiff.contDiffAt.comp x
    (((Complex.contDiffAt_log (threeAtomToComplexCLM_mem_slitPlane hx)).restrict_scalars ℝ).comp x
      threeAtomToComplexCLM.contDiff.contDiffAt)

/-- Harmonicity $(\Delta \theta)(x) = 0$ of the three-atom reaction coordinate on
`threeAtomSlitDomain` with respect to Mathlib's canonical Euclidean Laplacian `Δ`. -/
theorem laplacian_threeAtomTheta {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) : (Δ threeAtomTheta) x = 0 := by
  rw [laplacian_eq_sum_deriv_single (contDiffAt_threeAtomTheta hx), Fin.sum_univ_three]
  have hr2 : (x 1) ^ 2 + (x 2) ^ 2 ≠ 0 := by
    rcases hx with hx1 | hx2
    · positivity
    · exact ne_of_gt (by linarith [sq_nonneg (x 1), sq_pos_of_ne_zero hx2])
  have hd0 : deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 0 1)) t) 0 = 0 := by
    simp_rw [deriv_threeAtomTheta_coord0]
    exact deriv_const 0 0
  have hd1 : deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 1 1)) t) 0 =
      2 * x 1 * x 2 / ((x 1) ^ 2 + (x 2) ^ 2) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq (deriv_threeAtomTheta_coord1 hx)]
    have hden : HasDerivAt (fun t : ℝ ↦ (x 1 + t) ^ 2 + (x 2) ^ 2) (2 * x 1) 0 := by
      have h1 := ((hasDerivAt_id 0).const_add (x 1)).pow 2
      have h2 := h1.add_const ((x 2) ^ 2)
      simpa using h2
    have hinv : HasDerivAt (fun t : ℝ ↦ -x 2 / ((x 1 + t) ^ 2 + (x 2) ^ 2))
        (-x 2 * (-(2 * x 1) / ((x 1 + 0) ^ 2 + (x 2) ^ 2) ^ 2)) 0 := by
      simpa [div_eq_mul_inv] using (hden.inv (by simpa using hr2)).const_mul (-x 2)
    rw [hinv.deriv]
    field_simp [hr2]
    ring
  have hd2 : deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ threeAtomTheta (x + s • EuclideanSpace.single 2 1)) t) 0 =
      -(2 * x 1 * x 2) / ((x 1) ^ 2 + (x 2) ^ 2) ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq (deriv_threeAtomTheta_coord2 hx)]
    have hden : HasDerivAt (fun t : ℝ ↦ (x 1) ^ 2 + (x 2 + t) ^ 2) (2 * x 2) 0 := by
      have h1 := ((hasDerivAt_id 0).const_add (x 2)).pow 2
      have h2 := h1.const_add ((x 1) ^ 2)
      simpa using h2
    have hinv : HasDerivAt (fun t : ℝ ↦ x 1 / ((x 1) ^ 2 + (x 2 + t) ^ 2))
        (x 1 * (-(2 * x 2) / ((x 1) ^ 2 + (x 2 + 0) ^ 2) ^ 2)) 0 := by
      simpa [div_eq_mul_inv] using (hden.inv (by simpa using hr2)).const_mul (x 1)
    rw [hinv.deriv]
    field_simp [hr2]
    ring
  rw [hd0, hd1, hd2]
  ring

private lemma hasGradientAt_threeAtomPotential {ε k δθ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ threeAtomSlitDomain) :
    HasGradientAt (threeAtomPotential ε k δθ)
      (!₂[(1 / ε) * (x 0 - 1),
        (1 / ε) * (1 - (threeAtomRC x)⁻¹) * x 1 +
          (2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
            (threeAtomTheta x - Real.pi / 2)) * (-x 2 / ((x 1) ^ 2 + (x 2) ^ 2)),
        (1 / ε) * (1 - (threeAtomRC x)⁻¹) * x 2 +
          (2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
            (threeAtomTheta x - Real.pi / 2)) * (x 1 / ((x 1) ^ 2 + (x 2) ^ 2))]) x := by
  have hr2_pos : 0 < (x 1) ^ 2 + (x 2) ^ 2 := by
    rcases hx with hx1 | hx2
    · positivity
    · linarith [sq_nonneg (x 1), sq_pos_of_ne_zero hx2]
  have hrc_pos : 0 < threeAtomRC x := Real.sqrt_pos.mpr hr2_pos
  have hp0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have hp1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) y)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)) x
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt
  have hp2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    change HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) y)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x
    exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  have hterm1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 / (2 * ε)) * (y 0 - 1) ^ 2)
      ((1 / ε * (x 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x := by
    have hsq := (hp0.sub_const 1).pow 2
    have hmul := hsq.const_mul (1 / (2 * ε))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, PiLp.proj_apply]
    norm_num
    ring
  have hr2_deriv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ (y 1) ^ 2 + (y 2) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        (2 * x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    refine ((hp1.pow 2).add (hp2.pow 2)).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    norm_num
  have hrc_deriv : HasFDerivAt threeAtomRC
      ((x 1 * (threeAtomRC x)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        (x 2 * (threeAtomRC x)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    have hs := hr2_deriv.sqrt hr2_pos.ne'
    have hrc_fun : threeAtomRC = fun y : EuclideanSpace ℝ (Fin 3) ↦ √((y 1) ^ 2 + (y 2) ^ 2) := by
      ext y; exact threeAtomRC_apply y
    rw [hrc_fun]
    refine hs.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    change (1 / (2 * √((x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2))) *
        ((2 * x.ofLp 1) * v.ofLp 1 + (2 * x.ofLp 2) * v.ofLp 2) = _
    rw [← threeAtomRC_apply]
    field_simp [hrc_pos.ne']
  have hterm2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 / (2 * ε)) * (threeAtomRC y - 1) ^ 2)
      (((1 / ε) * (1 - (threeAtomRC x)⁻¹) * x 1) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        ((1 / ε) * (1 - (threeAtomRC x)⁻¹) * x 2) •
          EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
    have hsq := (hrc_deriv.sub_const 1).pow 2
    have hmul := hsq.const_mul (1 / (2 * ε))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
    norm_num
    field_simp [hrc_pos.ne']
  have hθ_fd : HasFDerivAt threeAtomTheta
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (gradient threeAtomTheta x)) x :=
    (hasStrictFDerivAt_threeAtomTheta hx).hasFDerivAt.differentiableAt.hasGradientAt.hasFDerivAt
  have hterm3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        threeAtomAngularPotential k δθ (threeAtomTheta y))
      ((2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
          (threeAtomTheta x - Real.pi / 2)) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (gradient threeAtomTheta x))) x := by
    have hu : HasDerivAt (fun θ : ℝ ↦ (k / 2) * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) ^ 2)
        (2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
          (threeAtomTheta x - Real.pi / 2)) (threeAtomTheta x) := by
      have h1 := ((hasDerivAt_id (threeAtomTheta x)).sub_const (Real.pi / 2)).pow 2
      have h2 := (h1.sub_const (δθ ^ 2)).pow 2
      have h3 := h2.const_mul (k / 2)
      refine h3.congr_deriv ?_
      change k / 2 * (↑2 * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) ^ (2 - 1) *
          (↑2 * (threeAtomTheta x - Real.pi / 2) ^ (2 - 1) * 1)) = _
      norm_num
      ring
    have hu' : HasDerivAt (threeAtomAngularPotential k δθ)
        (2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
          (threeAtomTheta x - Real.pi / 2)) (threeAtomTheta x) := by
      have heq : threeAtomAngularPotential k δθ =
          fun θ : ℝ ↦ (k / 2) * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) ^ 2 := by
        ext θ
        rw [threeAtomAngularPotential_apply]
      rw [heq]
      exact hu
    exact hu'.comp_hasFDerivAt x hθ_fd
  have hsum := (hterm1.add hterm2).add hterm3
  rw [hasGradientAt_iff_hasFDerivAt]
  have hVeq : threeAtomPotential ε k δθ =
      ((fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 / (2 * ε) * (y 0 - 1) ^ 2) +
        fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 / (2 * ε) * (threeAtomRC y - 1) ^ 2) +
        fun y : EuclideanSpace ℝ (Fin 3) ↦ threeAtomAngularPotential k δθ (threeAtomTheta y) := by
    ext v
    simp only [threeAtomPotential_apply, Pi.add_apply, threeAtomXA_apply]
  rw [hVeq]
  refine hsum.congr_fderiv ?_
  ext v
  obtain ⟨hg0, hg1, hg2⟩ := gradient_threeAtomTheta_apply hx
  simp only [add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Matrix.cons_val_fin_one, hg0, hg1, hg2]
  change (1 / ε * (x.ofLp 0 - 1)) * v.ofLp 0 +
      ((1 / ε * (1 - (threeAtomRC x)⁻¹) * x.ofLp 1) * v.ofLp 1 +
        (1 / ε * (1 - (threeAtomRC x)⁻¹) * x.ofLp 2) * v.ofLp 2) +
      (2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
          (threeAtomTheta x - Real.pi / 2)) *
        (v.ofLp 0 * 0 + v.ofLp 1 * (-x.ofLp 2 / (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)) +
          v.ofLp 2 * (x.ofLp 1 / (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2))) =
    v.ofLp 0 * (1 / ε * (x.ofLp 0 - 1)) +
      v.ofLp 1 *
        (1 / ε * (1 - (threeAtomRC x)⁻¹) * x.ofLp 1 +
          2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
            (threeAtomTheta x - Real.pi / 2) * (-x.ofLp 2 / (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2))) +
      v.ofLp 2 *
        (1 / ε * (1 - (threeAtomRC x)⁻¹) * x.ofLp 2 +
          2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
            (threeAtomTheta x - Real.pi / 2) * (x.ofLp 1 / (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2)))
  ring

/-- Pointwise effective drift integrand of `threeAtomTheta` under `threeAtomPotential ε k δθ` on
`threeAtomSlitDomain`. -/
theorem effectiveDriftIntegrand_threeAtomPotential {β ε k δθ : ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ threeAtomSlitDomain) :
    effectiveDriftIntegrand β (threeAtomPotential ε k δθ) threeAtomTheta x =
      -(threeAtomRC x)⁻¹ ^ 2 *
        (2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
          (threeAtomTheta x - Real.pi / 2)) := by
  have hlap := laplacian_threeAtomTheta hx
  have hgV := (hasGradientAt_threeAtomPotential (ε := ε) (k := k) (δθ := δθ) hx).gradient
  have hgθ := gradient_threeAtomTheta hx
  rw [effectiveDriftIntegrand_apply, hlap, mul_zero, add_zero, hgV, hgθ,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  have hr2_pos : 0 < (x 1) ^ 2 + (x 2) ^ 2 := by
    rcases hx with hx1 | hx2
    · positivity
    · linarith [sq_nonneg (x 1), sq_pos_of_ne_zero hx2]
  have hrc_pos : 0 < threeAtomRC x := Real.sqrt_pos.mpr hr2_pos
  have hrc_sq : (threeAtomRC x) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [threeAtomRC_apply, Real.sq_sqrt hr2_pos.le]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail]
  have hr2_ne : (x 1) ^ 2 + (x 2) ^ 2 ≠ 0 := hr2_pos.ne'
  set c : ℝ := 2 * k * ((threeAtomTheta x - Real.pi / 2) ^ 2 - δθ ^ 2) *
    (threeAtomTheta x - Real.pi / 2)
  have hdot :
      -(0 * (1 / ε * (x 0 - 1)) +
        -x 2 / (x 1 ^ 2 + x 2 ^ 2) *
          (1 / ε * (1 - (threeAtomRC x)⁻¹) * x 1 + c * (-x 2 / (x 1 ^ 2 + x 2 ^ 2))) +
        x 1 / (x 1 ^ 2 + x 2 ^ 2) *
          (1 / ε * (1 - (threeAtomRC x)⁻¹) * x 2 + c * (x 1 / (x 1 ^ 2 + x 2 ^ 2)))) =
      -(threeAtomRC x)⁻¹ ^ 2 * c := by
    have hpow : (x 1 ^ 2 + x 2 ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hr2_ne
    have hlhs :
        -(0 * (1 / ε * (x 0 - 1)) +
          -x 2 / (x 1 ^ 2 + x 2 ^ 2) *
            (1 / ε * (1 - (threeAtomRC x)⁻¹) * x 1 + c * (-x 2 / (x 1 ^ 2 + x 2 ^ 2))) +
          x 1 / (x 1 ^ 2 + x 2 ^ 2) *
            (1 / ε * (1 - (threeAtomRC x)⁻¹) * x 2 + c * (x 1 / (x 1 ^ 2 + x 2 ^ 2)))) =
          -(x 1 ^ 2 + x 2 ^ 2) / (x 1 ^ 2 + x 2 ^ 2) ^ 2 * c := by
      field_simp [hr2_ne]
      ring
    rw [hlhs, ← hrc_sq, inv_pow]
    field_simp [hrc_pos.ne']
  exact hdot

private lemma lintegral_Ioc_inv_eq_top :
    ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r⁻¹ = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  have hc_ne : c ≠ ⊤ := hc.ne
  obtain ⟨N, hN⟩ := exists_nat_gt c.toReal
  let m : ℕ := max N 1
  have hm_pos : 0 < (m : ℝ) := by positivity
  have hm_c : c < ENNReal.ofReal (m : ℝ) := by
    rw [← ENNReal.ofReal_toReal hc_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr
      (hN.trans_le (by exact_mod_cast le_max_left N 1))
  refine hm_c.trans_le ?_
  let a : ℝ := Real.exp (-(m : ℝ))
  have ha_pos : 0 < a := Real.exp_pos _
  have ha_le : a ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsub : Ioc a 1 ⊆ Ioc 0 1 := fun r hr ↦ ⟨ha_pos.trans hr.1, hr.2⟩
  have hInt_inv : IntervalIntegrable Inv.inv volume a 1 :=
    (ContinuousOn.inv₀ continuousOn_id fun r hr ↦ by
      have : r ∈ Icc a 1 := by simpa [uIcc_of_le ha_le] using hr
      exact (ha_pos.trans_le this.1).ne').intervalIntegrable
  have hFTC : ∫ r in a..1, r⁻¹ = (m : ℝ) := by
    rw [integral_inv_of_pos ha_pos zero_lt_one, one_div, Real.log_inv, Real.log_exp]
    simp
  rw [intervalIntegral.integral_of_le ha_le] at hFTC
  have hlint_sub : ∫⁻ r in Ioc a 1, ENNReal.ofReal r⁻¹ = ENNReal.ofReal (m : ℝ) := by
    rw [← hFTC]
    exact (ofReal_integral_eq_lintegral_ofReal hInt_inv.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
        inv_nonneg.mpr (ha_pos.trans hr.1).le)).symm
  rw [← hlint_sub]
  exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl

/-- Divergence of the Gibbs expectation of `effectiveDiffusionIntegrand threeAtomTheta` for every
$\beta > 0$, $\varepsilon > 0$, and $k \ge 0$, caused by the $r_c^{-2}$ singularity near $r_c = 0$.
-/
theorem lintegral_effectiveDiffusionIntegrand_threeAtom_eq_top {β ε k : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hk : 0 ≤ k) (δθ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (effectiveDiffusionIntegrand threeAtomTheta x)
        ∂(gibbsMeasure β (threeAtomPotential ε k δθ)) = ⊤ := by
  have hInt := integrable_boltzmannWeight_threeAtomPotential hβ hε hk δθ
  have hZpos : 0 < partitionFunction β (threeAtomPotential ε k δθ) :=
    partitionFunction_threeAtomPotential_pos hβ hε hk δθ
  have hV : Measurable (threeAtomPotential ε k δθ) := measurable_threeAtomPotential ε k δθ
  have hg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ENNReal.ofReal (effectiveDiffusionIntegrand threeAtomTheta x)) := by
    have hg : Measurable (fderiv ℝ threeAtomTheta) := measurable_fderiv ℝ threeAtomTheta
    have hgr : Measurable (gradient threeAtomTheta) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.measurable.comp hg
    exact (hgr.norm.pow_const 2).ennreal_ofReal
  rw [gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
    lintegral_withDensity_eq_lintegral_mul volume
      (measurable_gibbsPDF β hV).ennreal_ofReal hg_meas]
  have hcongr_ae : ∀ᵐ x ∂volume,
      ((fun y ↦ ENNReal.ofReal (gibbsPDF β (threeAtomPotential ε k δθ) y)) *
          (fun y ↦ ENNReal.ofReal (effectiveDiffusionIntegrand threeAtomTheta y))) x =
        ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ *
          (ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) *
            ENNReal.ofReal (threeAtomRC x)⁻¹ ^ 2) := by
    filter_upwards [compl_mem_ae_iff.mpr volume_threeAtomSlitDomain_compl] with x hx
    have hxd : x ∈ threeAtomSlitDomain := by simpa using hx
    have hnorm := norm_gradient_threeAtomTheta hxd
    change ENNReal.ofReal (gibbsPDF β (threeAtomPotential ε k δθ) x) *
        ENNReal.ofReal (effectiveDiffusionIntegrand threeAtomTheta x) = _
    rw [gibbsPDF_apply, effectiveDiffusionIntegrand_apply, hnorm,
      ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le), mul_assoc]
    congr 2
    exact ENNReal.ofReal_pow (inv_nonneg.mpr (Real.sqrt_nonneg _)) 2
  rw [lintegral_congr_ae hcongr_ae]
  have hm_rc_real : Measurable threeAtomRC := by
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous
    exact (((h1.pow 2).add (h2.pow 2)).sqrt).measurable
  have hm_rc :
      Measurable (fun x : EuclideanSpace ℝ (Fin 3) ↦ ENNReal.ofReal (threeAtomRC x)⁻¹ ^ 2) :=
    ((hm_rc_real.inv).ennreal_ofReal).pow_const 2
  have hpull : (∫⁻ x : EuclideanSpace ℝ (Fin 3),
        ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ *
          (ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) *
            ENNReal.ofReal (threeAtomRC x)⁻¹ ^ 2)) =
      ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ *
        ∫⁻ x : EuclideanSpace ℝ (Fin 3),
          ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ) x) *
            ENNReal.ofReal (threeAtomRC x)⁻¹ ^ 2 :=
    lintegral_const_mul _ ((measurable_boltzmannWeight β hV).ennreal_ofReal.mul hm_rc)
  rw [hpull]
  have hZinv_ne : ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZpos)).ne'
  have hZinv_nt : ENNReal.ofReal (partitionFunction β (threeAtomPotential ε k δθ))⁻¹ ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hmp := measurePreserving_threeAtomCoordEquiv
  rw [← hmp.symm.lintegral_comp_emb threeAtomCoordEquiv.symm.measurableEmbedding]
  have hm_prod : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
      ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
          (threeAtomCoordEquiv.symm p)) *
        ENNReal.ofReal (threeAtomRC (threeAtomCoordEquiv.symm p))⁻¹ ^ 2) :=
    ((measurable_boltzmannWeight β hV).comp threeAtomCoordEquiv.symm.measurable).ennreal_ofReal.mul
      (hm_rc.comp threeAtomCoordEquiv.symm.measurable)
  have hm_prod' : AEMeasurable (fun p : ℝ × (ℝ × ℝ) ↦
      ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
          (threeAtomCoordEquiv.symm p)) *
        ENNReal.ofReal (threeAtomRC (threeAtomCoordEquiv.symm p))⁻¹ ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hm_prod.aemeasurable
  rw [Measure.volume_eq_prod, lintegral_prod _ hm_prod']
  have hlow (xa : ℝ) :
      ∫⁻ q : ℝ × ℝ,
          ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
              (threeAtomCoordEquiv.symm (xa, q))) *
            ENNReal.ofReal (threeAtomRC (threeAtomCoordEquiv.symm (xa, q)))⁻¹ ^ 2 ≥
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
          ((∫⁻ r in Ioc (0 : ℝ) 1,
              ENNReal.ofReal (r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))) := by
    rw [← lintegral_comp_polarCoord_symm]
    have hmono : ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 •
            (ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
                (threeAtomCoordEquiv.symm (xa, polarCoord.symm p))) *
              ENNReal.ofReal (threeAtomRC (threeAtomCoordEquiv.symm (xa, polarCoord.symm p)))⁻¹ ^
                2) ≥
        ∫⁻ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
            (ENNReal.ofReal (p.1⁻¹ * Real.exp (-(β / (2 * ε)) * (p.1 - 1) ^ 2)) *
              ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ p.2))) := by
      have hsub : Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
        rintro ⟨r, θ⟩ ⟨hr, hθ⟩
        exact ⟨hr.1, hθ⟩
      refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
      refine setLIntegral_mono_ae' (measurableSet_Ioc.prod measurableSet_Ioo)
        (ae_of_all _ fun ⟨r, θ⟩ ⟨hr, hθ⟩ ↦ ?_)
      dsimp only [smul_eq_mul]
      have hrc : threeAtomRC (threeAtomCoordEquiv.symm (xa, polarCoord.symm (r, θ))) = r := by
        rw [threeAtomRC_apply, threeAtomCoordEquiv_symm_apply]
        change √((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = r
        have : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
          calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
              = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [this, Real.sqrt_sq hr.1.le]
      rw [threeAtom_boltzmannWeight_polar_eq β ε k δθ xa r θ hr.1 hθ, hrc,
        ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_mul (inv_nonneg.mpr hr.1.le),
        ← ENNReal.ofReal_pow (inv_nonneg.mpr hr.1.le)]
      apply le_of_eq
      have hrr : ENNReal.ofReal r * ENNReal.ofReal (r⁻¹ ^ 2) = ENNReal.ofReal r⁻¹ := by
        rw [← ENNReal.ofReal_mul hr.1.le]
        congr 1
        field_simp [hr.1.ne']
      calc ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
            ((ENNReal.ofReal r⁻¹ * ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))) *
              ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)))
          = (ENNReal.ofReal r * ENNReal.ofReal (r⁻¹ ^ 2)) *
              (ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
                (ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) *
                  ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)))) := by
            rw [hrr]; ring
        _ = ENNReal.ofReal r *
              (ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
                (ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) *
                  ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))) *
                ENNReal.ofReal (r⁻¹ ^ 2)) := by ring
    refine le_trans ?_ hmono
    let f1 : ℝ → ℝ≥0∞ :=
      fun r ↦ ENNReal.ofReal (r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))
    let f2 : ℝ → ℝ≥0∞ :=
      fun θ ↦ ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ))
    have hm1 : Measurable f1 :=
      (measurable_id.inv.mul (((measurable_id.sub measurable_const).pow_const 2).const_mul
        (-(β / (2 * ε)))).exp).ennreal_ofReal
    have hmθ : Measurable (fun θ : ℝ ↦ threeAtomAngularPotential k δθ θ) :=
      measurable_const.mul
        ((((measurable_id.sub measurable_const).pow_const 2).sub measurable_const).pow_const 2)
    have hm2 : Measurable f2 := ((hmθ.const_mul (-β)).exp).ennreal_ofReal
    have hsplit : ∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) * (f1 p.1 * f2 p.2) =
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) *
          ∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f1 p.1 * f2 p.2 :=
      lintegral_const_mul _ ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd))
    change _ ≤ ∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) * (f1 p.1 * f2 p.2)
    rw [hsplit]
    have hprod_le :
        (∫⁻ r in Ioc (0 : ℝ) 1, f1 r) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, f2 θ ≤
          ∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f1 p.1 * f2 p.2 := by
      have heq : (∫⁻ p : ℝ × ℝ in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, f1 p.1 * f2 p.2) =
          (∫⁻ r in Ioc (0 : ℝ) 1, f1 r) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, f2 θ := by
        rw [Measure.volume_eq_prod]
        have hm_p : AEMeasurable (fun p : ℝ × ℝ ↦ f1 p.1 * f2 p.2)
            ((volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi)) :=
          ((hm1.comp measurable_fst).mul (hm2.comp measurable_snd)).aemeasurable
        rw [setLIntegral_prod (fun p : ℝ × ℝ ↦ f1 p.1 * f2 p.2) hm_p]
        simp_rw [lintegral_const_mul _ hm2]
        exact lintegral_mul_const _ hm1
      exact heq.ge
    exact mul_le_mul_of_nonneg_left hprod_le zero_le
  have hradial_top : ∫⁻ r in Ioc (0 : ℝ) 1,
      ENNReal.ofReal (r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) = ⊤ := by
    have hlow_r : ∀ r ∈ Ioc (0 : ℝ) 1,
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)))) * ENNReal.ofReal r⁻¹ ≤
          ENNReal.ofReal (r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) := by
      intro r hr
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (r - 1) ^ 2 ≤ 1 := by
        have h1 : -1 ≤ r - 1 := by linarith [hr.1]
        have h2 : r - 1 ≤ 0 := by linarith [hr.2]
        nlinarith
      have hexp : Real.exp (-(β / (2 * ε))) ≤ Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [div_pos hβ (mul_pos zero_lt_two hε)])
      calc Real.exp (-(β / (2 * ε))) * r⁻¹
          = r⁻¹ * Real.exp (-(β / (2 * ε))) := mul_comm _ _
        _ ≤ r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hr.1.le)
    have hmono : ∫⁻ r in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-(β / (2 * ε)))) * ENNReal.ofReal r⁻¹ ≤
        ∫⁻ r in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) :=
      setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ hlow_r)
    have hpull_r : ∫⁻ r in Ioc (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-(β / (2 * ε)))) * ENNReal.ofReal r⁻¹ =
        ENNReal.ofReal (Real.exp (-(β / (2 * ε)))) *
          ∫⁻ r in Ioc (0 : ℝ) 1, ENNReal.ofReal r⁻¹ :=
      lintegral_const_mul _ measurable_id.inv.ennreal_ofReal
    rw [hpull_r, lintegral_Ioc_inv_eq_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'] at hmono
    exact top_unique hmono
  have hang_pos : 0 < ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal (Real.exp (-β * threeAtomAngularPotential k δθ θ)) := by
    have hInt_ang : IntegrableOn (fun θ ↦ Real.exp (-β * threeAtomAngularPotential k δθ θ))
        (Ioo (-Real.pi) Real.pi) volume :=
      (Continuous.continuousOn
        (by simp only [threeAtomAngularPotential_apply]; fun_prop)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hI_ang_pos : 0 < ∫ θ in Ioo (-Real.pi) Real.pi,
        Real.exp (-β * threeAtomAngularPotential k δθ θ) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        hInt_ang]
      have hsup : Function.support (fun θ ↦ Real.exp (-β * threeAtomAngularPotential k δθ θ)) ∩
          Ioo (-Real.pi) Real.pi = Ioo (-Real.pi) Real.pi := by
        ext θ; simp [(Real.exp_pos _).ne']
      rw [hsup, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_ang (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_pos.mpr hI_ang_pos
  have hxa_pos : 0 < ∫⁻ xa : ℝ, ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) := by
    have hInt_xa := integrable_exp_neg_mul_sub_sq (show 0 < β / (2 * ε) by positivity) (c := 1)
    have hI_xa_pos : 0 < ∫ xa : ℝ, Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2) := by
      rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt_xa]
      have hsup : Function.support (fun xa : ℝ ↦ Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) = univ :=
        eq_univ_of_forall fun _ ↦ (Real.exp_pos _).ne'
      rw [hsup]
      exact Measure.measure_univ_pos.mpr (NeZero.ne volume)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_xa (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    exact ENNReal.ofReal_pos.mpr hI_xa_pos
  have hconst_top : ∀ xa : ℝ,
      ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) * ⊤ ≤
        ∫⁻ q : ℝ × ℝ,
          ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
              (threeAtomCoordEquiv.symm (xa, q))) *
            ENNReal.ofReal (threeAtomRC (threeAtomCoordEquiv.symm (xa, q)))⁻¹ ^ 2 := by
    intro xa
    have hlow' := hlow xa
    rw [hradial_top, ENNReal.top_mul hang_pos.ne'] at hlow'
    exact hlow'
  have hm_xa : Measurable (fun xa : ℝ ↦
      ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2))) :=
    (((measurable_id.sub measurable_const).pow_const 2).const_mul
      (-(β / (2 * ε)))).exp.ennreal_ofReal
  have hsum_top :
      ∫⁻ xa : ℝ, ENNReal.ofReal (Real.exp (-(β / (2 * ε)) * (xa - 1) ^ 2)) * ⊤ = ⊤ := by
    rw [lintegral_mul_const _ hm_xa, ENNReal.mul_top hxa_pos.ne']
  have hmain_top :
      ∫⁻ (x : ℝ) (y : ℝ × ℝ),
          ENNReal.ofReal (boltzmannWeight β (threeAtomPotential ε k δθ)
              (threeAtomCoordEquiv.symm (x, y))) *
            ENNReal.ofReal (threeAtomRC (threeAtomCoordEquiv.symm (x, y)))⁻¹ ^ 2 = ⊤ :=
    top_unique (hsum_top ▸ lintegral_mono hconst_top)
  rw [hmain_top, ENNReal.mul_top hZinv_ne]

/-- Non-integrability of `effectiveDiffusionIntegrand threeAtomTheta` under
`gibbsMeasure β (threeAtomPotential ε k δθ)` for every $\beta > 0$, $\varepsilon > 0$, $k \ge 0$. -/
theorem not_integrable_effectiveDiffusionIntegrand_threeAtom {β ε k : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hk : 0 ≤ k) (δθ : ℝ) :
    ¬ Integrable (effectiveDiffusionIntegrand threeAtomTheta)
      (gibbsMeasure β (threeAtomPotential ε k δθ)) := by
  intro hInt
  have hlt := hInt.2
  have hlint : ∫⁻ x, ‖effectiveDiffusionIntegrand threeAtomTheta x‖ₑ
      ∂(gibbsMeasure β (threeAtomPotential ε k δθ)) = ⊤ := by
    have hcongr : ∀ x, ‖effectiveDiffusionIntegrand threeAtomTheta x‖ₑ =
        ENNReal.ofReal (effectiveDiffusionIntegrand threeAtomTheta x) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [hcongr]
    exact lintegral_effectiveDiffusionIntegrand_threeAtom_eq_top hβ hε hk δθ
  rw [HasFiniteIntegral, hlint] at hlt
  exact lt_irrefl ⊤ hlt

/-- Radially truncated squared effective diffusion coefficient $\sigma_{\mathrm{trunc}}^2(\beta,
\varepsilon, r_{\min})$ over $r_c > r_{\min}$. -/
noncomputable def threeAtomTruncatedDiffusionSq (β ε rMin : ℝ) : ℝ :=
  (∫ r in Ioi rMin, r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) /
    (∫ r in Ioi rMin, r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2))

/-- Radially truncated effective drift $b_{\mathrm{trunc}}(\beta, \varepsilon, r_{\min}, k,
\delta\theta, \theta)$. -/
noncomputable def threeAtomTruncatedDrift (β ε rMin k δθ θ : ℝ) : ℝ :=
  -threeAtomTruncatedDiffusionSq β ε rMin *
    (2 * k * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) * (θ - Real.pi / 2))

/-- Definitional unfolding of `threeAtomTruncatedDiffusionSq`. -/
theorem threeAtomTruncatedDiffusionSq_def (β ε rMin : ℝ) :
    threeAtomTruncatedDiffusionSq β ε rMin =
      (∫ r in Ioi rMin, r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) /
        (∫ r in Ioi rMin, r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) := rfl

/-- Definitional unfolding of `threeAtomTruncatedDrift`. -/
theorem threeAtomTruncatedDrift_def (β ε rMin k δθ θ : ℝ) :
    threeAtomTruncatedDrift β ε rMin k δθ θ =
      -threeAtomTruncatedDiffusionSq β ε rMin *
        (2 * k * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) * (θ - Real.pi / 2)) := rfl

private lemma integrableOn_Ioi_gaussian_sub_one {a rMin : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-a * (r - 1) ^ 2)) (Ioi rMin) volume :=
  (integrable_exp_neg_mul_sub_sq ha).integrableOn

private lemma threeAtom_gaussian_Ioi_ratio_eq_one_sub {rMin a : ℝ} (hr0 : 0 < rMin) (ha : 1 ≤ a)
    (φ : ℝ → ℝ) (hφ_meas : Measurable φ) (hφ_bound : ∀ r ∈ Ioi rMin, |φ r| ≤ rMin⁻¹ + r) :
    IntegrableOn (fun r : ℝ ↦ φ r * Real.exp (-a * (r - 1) ^ 2)) (Ioi rMin) volume ∧
      IntegrableOn (fun r : ℝ ↦ Real.exp (-a * (r - 1) ^ 2)) (Ioi rMin) volume := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  refine ⟨?_, integrableOn_Ioi_gaussian_sub_one ha_pos⟩
  have h1 := (integrable_exp_neg_mul_sub_sq ha_pos (c := 1)).const_mul (rMin⁻¹ + 1)
  have h2 : Integrable (fun r : ℝ ↦ |r - 1| * Real.exp (-a * (r - 1) ^ 2)) volume := by
    have hbase : Integrable (fun u : ℝ ↦ |u| * Real.exp (-a * u ^ 2)) volume := by
      have hm : Measurable (fun u : ℝ ↦ |u| * Real.exp (-a * u ^ 2)) :=
        measurable_id.norm.mul ((measurable_id.pow_const 2).const_mul (-a)).exp
      refine (integrable_exp_neg_mul_sq (half_pos ha_pos)).const_mul (2 / √a) |>.mono'
        hm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      have hpos1 : 0 ≤ |u| * Real.exp (-a * u ^ 2) :=
        mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
      have hexp : 1 + (a / 2) * u ^ 2 ≤ Real.exp ((a / 2) * u ^ 2) := by
        linarith [Real.add_one_le_exp ((a / 2) * u ^ 2)]
      have hsq : |u| ≤ (2 / √a) * (1 + (a / 2) * u ^ 2) := by
        have hsqrt_pos : 0 < √a := Real.sqrt_pos.mpr ha_pos
        have hmul : 0 ≤ (√a * |u| - 1) ^ 2 := sq_nonneg _
        have hmul2 : 2 * √a * |u| ≤ a * u ^ 2 + 1 := by
          have : (√a) ^ 2 = a := Real.sq_sqrt ha_pos.le
          nlinarith [sq_abs u]
        have hmul3 : |u| * √a ≤ a * u ^ 2 + 2 := by
          have hpos_u : 0 ≤ √a * |u| := mul_nonneg hsqrt_pos.le (abs_nonneg u)
          linarith
        have hmul4 : |u| * √a ≤ 2 * (1 + (a / 2) * u ^ 2) := by linarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hsqrt_pos]
        exact hmul4
      have hle : |u| * Real.exp (-a * u ^ 2) ≤ (2 / √a) * Real.exp (-(a / 2) * u ^ 2) := by
        have hpos_exp : 0 ≤ Real.exp (-a * u ^ 2) := (Real.exp_pos _).le
        have h1 : |u| ≤ (2 / √a) * Real.exp ((a / 2) * u ^ 2) :=
          hsq.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
        calc |u| * Real.exp (-a * u ^ 2)
            ≤ ((2 / √a) * Real.exp ((a / 2) * u ^ 2)) * Real.exp (-a * u ^ 2) :=
              mul_le_mul_of_nonneg_right h1 hpos_exp
          _ = (2 / √a) * Real.exp (-(a / 2) * u ^ 2) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [Real.norm_of_nonneg hpos1]
      exact hle
    simpa [sub_eq_add_neg] using hbase.comp_sub_right 1
  refine (h1.add h2).integrableOn.mono' ?_ ?_
  · exact (hφ_meas.mul (((measurable_id.sub measurable_const).pow_const 2).const_mul
      (-a)).exp).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hbd := hφ_bound r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hr_pos : 0 < r := hr0.trans hr
    have hr_le : rMin⁻¹ + r ≤ (rMin⁻¹ + 1) + |r - 1| := by
      have : r ≤ 1 + |r - 1| := by linarith [le_abs_self (r - 1)]
      linarith
    dsimp only [Pi.add_apply]
    calc |φ r| * Real.exp (-a * (r - 1) ^ 2)
        ≤ (rMin⁻¹ + r) * Real.exp (-a * (r - 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
      _ ≤ ((rMin⁻¹ + 1) + |r - 1|) * Real.exp (-a * (r - 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hr_le (Real.exp_pos _).le
      _ = (rMin⁻¹ + 1) * Real.exp (-a * (r - 1) ^ 2) +
            |r - 1| * Real.exp (-a * (r - 1) ^ 2) := by ring

private lemma gaussian_Ioi_ratio_tendsto_eval {rMin : ℝ} (hr0 : 0 < rMin) (hr1 : rMin < 1)
    {φ : ℝ → ℝ} (hφ_cont : ContinuousAt φ 1) (hφ_meas : Measurable φ)
    (hφ_bound : ∀ r ∈ Ioi rMin, |φ r| ≤ rMin⁻¹ + r) :
    Tendsto (fun a : ℝ ↦
        (∫ r in Ioi rMin, φ r * Real.exp (-a * (r - 1) ^ 2)) /
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)))
      atTop (𝓝 (φ 1)) := by
  have hsub : ∀ {a : ℝ} (ha : 1 ≤ a),
      |(∫ r in Ioi rMin, φ r * Real.exp (-a * (r - 1) ^ 2)) /
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) - φ 1| =
        |(∫ r in Ioi rMin, (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)) /
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2))| := by
    intro a ha
    have hInt_pair := threeAtom_gaussian_Ioi_ratio_eq_one_sub hr0 ha φ hφ_meas hφ_bound
    have hInt1 := hInt_pair.1
    have hInt2 := hInt_pair.2
    have hden_pos : 0 < ∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt2]
      have hsup : Function.support (fun r : ℝ ↦ Real.exp (-a * (r - 1) ^ 2)) ∩ Ioi rMin =
          Ioi rMin := by
        ext r; simp [(Real.exp_pos _).ne']
      rw [hsup, Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    have hsub_eq : (∫ r in Ioi rMin, (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)) =
        (∫ r in Ioi rMin, φ r * Real.exp (-a * (r - 1) ^ 2)) -
          φ 1 * ∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2) := by
      have hfun : (fun r : ℝ ↦ (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)) =
          fun r ↦ φ r * Real.exp (-a * (r - 1) ^ 2) - φ 1 * Real.exp (-a * (r - 1) ^ 2) := by
        ext r; ring
      rw [hfun, integral_sub hInt1 (hInt2.const_mul (φ 1)), integral_const_mul]
    rw [hsub_eq, sub_div, mul_div_cancel_right₀ _ hden_pos.ne']
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hφ_cont (η / 2) (half_pos hη)
  let δ : ℝ := min δ₀ ((1 - rMin) / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by linarith)
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_gap : δ ≤ (1 - rMin) / 2 := min_le_right _ _
  have hden_low : ∀ {a : ℝ} (ha : 1 ≤ a),
      Real.exp (-a * (δ / 2) ^ 2) * (δ / 2) ≤ ∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2) := by
    intro a ha
    have ha_pos : 0 < a := zero_lt_one.trans_le ha
    have hInt2 := integrableOn_Ioi_gaussian_sub_one (rMin := rMin) ha_pos
    have hsub_set : Ioc 1 (1 + δ / 2) ⊆ Ioi rMin := by
      intro r hr
      exact hr1.trans hr.1
    have hmono1 : ∫ r in Ioc 1 (1 + δ / 2), Real.exp (-a * (r - 1) ^ 2) ≤
        ∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2) :=
      setIntegral_mono_set hInt2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hsub_set.eventuallySubset
    have hmono2 : ∫ r in Ioc 1 (1 + δ / 2), Real.exp (-a * (δ / 2) ^ 2) ≤
        ∫ r in Ioc 1 (1 + δ / 2), Real.exp (-a * (r - 1) ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hInt2.mono_set hsub_set) measurableSet_Ioc fun r hr ↦ ?_
      refine Real.exp_le_exp.mpr ?_
      have h0 : 0 ≤ r - 1 := by linarith [hr.1]
      have h1 : r - 1 ≤ δ / 2 := by linarith [hr.2]
      have hsq : (r - 1) ^ 2 ≤ (δ / 2) ^ 2 := by nlinarith
      nlinarith [ha_pos]
    have hconst : ∫ r in Ioc 1 (1 + δ / 2), Real.exp (-a * (δ / 2) ^ 2) =
        Real.exp (-a * (δ / 2) ^ 2) * (δ / 2) := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul, mul_comm]
      congr 1
      ring
    linarith
  have htail_bound : ∀ {a : ℝ} (ha : 1 ≤ a),
      ∫ r in Ioi rMin, |φ r - φ 1| * Real.exp (-a * (r - 1) ^ 2) ≤
        (η / 2) * (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) +
          Real.exp (-(a - 1) * δ ^ 2) *
            (∫ r : ℝ, (|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2)) := by
    intro a ha
    have hInt_pair := threeAtom_gaussian_Ioi_ratio_eq_one_sub hr0 ha φ hφ_meas hφ_bound
    have hInt_abs : IntegrableOn (fun r : ℝ ↦ |φ r - φ 1| * Real.exp (-a * (r - 1) ^ 2))
        (Ioi rMin) volume := by
      have hdiff : Integrable (fun r : ℝ ↦ ‖(φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)‖)
          (volume.restrict (Ioi rMin)) := by
        have hsub' := hInt_pair.1.sub (hInt_pair.2.const_mul (φ 1))
        refine hsub'.norm.congr (ae_of_all _ fun r ↦ ?_)
        dsimp only [Pi.sub_apply]
        rw [sub_mul]
      refine hdiff.congr (ae_of_all _ fun r ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hInt_maj : Integrable (fun r : ℝ ↦
        (|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2)) volume := by
      have h1 := (integrable_exp_neg_mul_sq zero_lt_one).const_mul (|φ 1| + rMin⁻¹ + 1)
      have h2 : Integrable (fun u : ℝ ↦ |u| * Real.exp (-1 * u ^ 2)) volume := by
        have hm : Measurable (fun u : ℝ ↦ |u| * Real.exp (-1 * u ^ 2)) :=
          measurable_id.norm.mul ((measurable_id.pow_const 2).const_mul (-1 : ℝ)).exp
        refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2 |>.mono
          hm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
        have hp1 : 0 ≤ |u| * Real.exp (-1 * u ^ 2) := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
        have hexp : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (u ^ 2 / 2)]
        have hsq : |u| ≤ 2 * (1 + u ^ 2 / 2) := by nlinarith [abs_nonneg u, sq_abs u]
        have hle : |u| * Real.exp (-1 * u ^ 2) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
          calc |u| * Real.exp (-1 * u ^ 2)
              ≤ (2 * Real.exp (u ^ 2 / 2)) * Real.exp (-1 * u ^ 2) :=
                mul_le_mul_of_nonneg_right (hsq.trans (mul_le_mul_of_nonneg_left hexp zero_le_two))
                  (Real.exp_pos _).le
            _ = 2 * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        have hp2 : 0 ≤ (2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by positivity
        rw [Real.norm_of_nonneg hp1, Real.norm_of_nonneg hp2]
        exact hle
      have h2' : Integrable (fun r : ℝ ↦ |r - 1| * Real.exp (-(r - 1) ^ 2)) volume := by
        simpa [sub_eq_add_neg] using h2.comp_sub_right 1
      have h1' := h1.comp_sub_right 1
      refine (h1'.add h2').congr (ae_of_all _ fun r ↦ ?_)
      dsimp only [Pi.add_apply]
      have hexp_eq1 : -1 * (r - 1) ^ 2 = -(r - 1) ^ 2 := by ring
      rw [hexp_eq1]
      ring
    have hrhs_Int : IntegrableOn (fun r : ℝ ↦
        (η / 2) * Real.exp (-a * (r - 1) ^ 2) +
          Real.exp (-(a - 1) * δ ^ 2) *
            ((|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2))) (Ioi rMin) volume :=
      (hInt_pair.2.const_mul (η / 2)).add (hInt_maj.integrableOn.const_mul _)
    have hpt : ∀ r ∈ Ioi rMin, |φ r - φ 1| * Real.exp (-a * (r - 1) ^ 2) ≤
        (η / 2) * Real.exp (-a * (r - 1) ^ 2) +
          Real.exp (-(a - 1) * δ ^ 2) *
            ((|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2)) := by
      intro r hr
      by_cases hclose : |r - 1| < δ
      · have hdist : dist r 1 < δ₀ := by simpa [Real.dist_eq] using hclose.trans_le hδ_le_δ₀
        have hφ_close : |φ r - φ 1| ≤ η / 2 := (Real.dist_eq _ _ ▸ hδ₀ hdist).le
        have h1 : |φ r - φ 1| * Real.exp (-a * (r - 1) ^ 2) ≤
            (η / 2) * Real.exp (-a * (r - 1) ^ 2) :=
          mul_le_mul_of_nonneg_right hφ_close (Real.exp_pos _).le
        have h2 : 0 ≤ Real.exp (-(a - 1) * δ ^ 2) *
            ((|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2)) := by positivity
        linarith
      · rw [not_lt] at hclose
        have hbd : |φ r - φ 1| ≤ |φ 1| + rMin⁻¹ + 1 + |r - 1| := by
          have h1 : |φ r - φ 1| ≤ |φ r| + |φ 1| := abs_sub _ _
          have h2 : |φ r| ≤ rMin⁻¹ + r := hφ_bound r hr
          have h3 : r ≤ 1 + |r - 1| := by linarith [le_abs_self (r - 1)]
          linarith
        have hexp : Real.exp (-a * (r - 1) ^ 2) ≤
            Real.exp (-(a - 1) * δ ^ 2) * Real.exp (-(r - 1) ^ 2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hsq : δ ^ 2 ≤ (r - 1) ^ 2 := by
            have h1 : |δ| ≤ |r - 1| := by rwa [abs_of_pos hδ_pos]
            exact sq_le_sq.mpr h1
          have hsum_ineq : (a - 1) * δ ^ 2 ≤ (a - 1) * (r - 1) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (sub_nonneg.mpr ha)
          have h_id1 : -a * (r - 1) ^ 2 = -((a - 1) * (r - 1) ^ 2 + (r - 1) ^ 2) := by ring
          have h_id2 : -(a - 1) * δ ^ 2 + -(r - 1) ^ 2 =
              -((a - 1) * δ ^ 2 + (r - 1) ^ 2) := by ring
          rw [h_id1, h_id2]
          linarith
        have hmul := mul_le_mul hbd hexp (Real.exp_pos _).le (by positivity)
        have hnonneg : 0 ≤ (η / 2) * Real.exp (-a * (r - 1) ^ 2) := by positivity
        linarith [show (|φ 1| + rMin⁻¹ + 1 + |r - 1|) *
              (Real.exp (-(a - 1) * δ ^ 2) * Real.exp (-(r - 1) ^ 2)) =
            Real.exp (-(a - 1) * δ ^ 2) *
              ((|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2)) by ring]
    have hmono := setIntegral_mono_on hInt_abs hrhs_Int measurableSet_Ioi hpt
    rw [integral_add (hInt_pair.2.const_mul (η / 2)) (hInt_maj.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have htail_le :
        ∫ r in Ioi rMin, (|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2) ≤
          ∫ r : ℝ, (|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2) :=
      setIntegral_le_integral hInt_maj (ae_of_all _ fun _ ↦ by positivity)
    linarith [mul_le_mul_of_nonneg_left htail_le (Real.exp_pos (-(a - 1) * δ ^ 2)).le]
  let Cmaj : ℝ := ∫ r : ℝ, (|φ 1| + rMin⁻¹ + 1 + |r - 1|) * Real.exp (-(r - 1) ^ 2)
  have hgap_pos : 0 < δ ^ 2 - (δ / 2) ^ 2 := by nlinarith [hδ_pos]
  have htend_tail : Tendsto (fun a : ℝ ↦
      Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) atTop atBot := by
      have hneg : Tendsto (fun a : ℝ ↦ -a) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id : Tendsto (fun a : ℝ ↦ a) atTop atTop)
      have hmul : Tendsto (fun a : ℝ ↦ -(a * (δ ^ 2 - (δ / 2) ^ 2))) atTop atBot := by
        simpa [neg_mul] using hneg.atBot_mul_const hgap_pos
      simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hmul
    simpa [zero_mul, zero_div] using
      ((Real.tendsto_exp_atBot.comp h1).mul_const Cmaj).div_const (δ / 2)
  rw [Metric.tendsto_atTop] at htend_tail
  obtain ⟨A₀, hA₀⟩ := htend_tail (η / 2) (half_pos hη)
  refine ⟨max A₀ 1, fun a ha ↦ ?_⟩
  have ha1 : 1 ≤ a := (le_max_right A₀ 1).trans ha
  have ha0 : A₀ ≤ a := (le_max_left A₀ 1).trans ha
  have hA₀_a : |Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2)| < η / 2 := by
    have hraw := hA₀ a ha0
    rwa [Real.dist_eq, sub_zero] at hraw
  have hden_pos : 0 < ∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2) :=
    lt_of_lt_of_le (by positivity) (hden_low ha1)
  have hnum_abs : |∫ r in Ioi rMin, (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)| ≤
      ∫ r in Ioi rMin, |φ r - φ 1| * Real.exp (-a * (r - 1) ^ 2) := by
    calc |∫ r in Ioi rMin, (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)|
        = ‖∫ r in Ioi rMin, (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ r in Ioi rMin, ‖(φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ r in Ioi rMin, |φ r - φ 1| * Real.exp (-a * (r - 1) ^ 2) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hdiv_le : |∫ r in Ioi rMin, (φ r - φ 1) * Real.exp (-a * (r - 1) ^ 2)| /
      (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) ≤
      η / 2 + Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2) := by
    rw [div_le_iff₀ hden_pos]
    have h1 := hnum_abs.trans (htail_bound ha1)
    have h2 : Real.exp (-(a - 1) * δ ^ 2) * Cmaj ≤
        Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2) *
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) := by
      have hden_a := hden_low ha1
      have hCmaj_nn : 0 ≤ Cmaj := integral_nonneg fun _ ↦ by positivity
      have hexp_split : Real.exp (-(a - 1) * δ ^ 2) =
          Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Real.exp (-a * (δ / 2) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(a - 1) * δ ^ 2) * Cmaj
          = (Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2)) *
              (Real.exp (-a * (δ / 2) ^ 2) * (δ / 2)) := by
            rw [hexp_split]; field_simp [(half_pos hδ_pos).ne']
        _ ≤ (Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2)) *
              (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left hden_a (by positivity)
    linarith [show (η / 2 + Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2)) *
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) =
        (η / 2) * (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) +
          Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2) *
            (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)) by ring]
  rw [Real.dist_eq, hsub ha1, abs_div, abs_of_pos hden_pos]
  have hlt_abs : Real.exp (δ ^ 2 - a * (δ ^ 2 - (δ / 2) ^ 2)) * Cmaj / (δ / 2) < η / 2 :=
    (le_abs_self _).trans_lt hA₀_a
  linarith

/-- Sharp stiff-limit theorem for the radially truncated diffusion coefficient: for any $\beta > 0$
and truncation radius $0 < r_{\min} < 1$, $\sigma_{\mathrm{trunc}}^2(\beta, \varepsilon, r_{\min})
\to 1$ as $\varepsilon \to 0^+$. -/
theorem tendsto_threeAtomTruncatedDiffusionSq_one {β rMin : ℝ} (hβ : 0 < β) (hr0 : 0 < rMin)
    (hr1 : rMin < 1) :
    Tendsto (fun ε : ℝ ↦ threeAtomTruncatedDiffusionSq β ε rMin) (𝓝[>] 0) (𝓝 1) := by
  let φInv : ℝ → ℝ := fun r ↦ if rMin < r then r⁻¹ else 0
  let φId : ℝ → ℝ := fun r ↦ r
  have hcont_inv : ContinuousAt φInv 1 := by
    have hev : φInv =ᶠ[𝓝 (1 : ℝ)] Inv.inv :=
      ((continuous_id.tendsto 1).eventually (lt_mem_nhds hr1)).mono fun r (hr : rMin < r) ↦ by
        simp [φInv, hr]
    exact (continuousAt_inv₀ one_ne_zero).congr hev.symm
  have hmeas_inv : Measurable φInv :=
    Measurable.ite measurableSet_Ioi measurable_id.inv measurable_const
  have hbd_inv : ∀ r ∈ Ioi rMin, |φInv r| ≤ rMin⁻¹ + r := fun r hr ↦ by
    have hr_pos : 0 < r := hr0.trans hr
    have hmr : rMin < r := hr
    have hinv_le : r⁻¹ ≤ rMin⁻¹ := (inv_le_inv₀ hr_pos hr0).mpr hmr.le
    have hval : |φInv r| = r⁻¹ := by
      have hite : φInv r = r⁻¹ := by simp [φInv, hmr]
      rw [hite, abs_of_pos (inv_pos.mpr hr_pos)]
    linarith
  have hlim_inv := gaussian_Ioi_ratio_tendsto_eval hr0 hr1 hcont_inv hmeas_inv hbd_inv
  have hlim_id := gaussian_Ioi_ratio_tendsto_eval hr0 hr1 continuous_id.continuousAt measurable_id
    fun r hr ↦ by
      have hr_pos : 0 < r := hr0.trans hr
      change |r| ≤ rMin⁻¹ + r
      rw [abs_of_pos hr_pos]
      linarith [inv_nonneg.mpr hr0.le]
  have hφ_eq1 : φInv 1 = 1 := by simp [φInv, hr1]
  rw [hφ_eq1] at hlim_inv
  have hdiv : Tendsto (fun a : ℝ ↦
      ((∫ r in Ioi rMin, φInv r * Real.exp (-a * (r - 1) ^ 2)) /
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2))) /
        ((∫ r in Ioi rMin, φId r * Real.exp (-a * (r - 1) ^ 2)) /
          (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)))) atTop (𝓝 1) := by
    have hd := hlim_inv.div hlim_id one_ne_zero
    have hfn : (fun a : ℝ ↦
        ((∫ r in Ioi rMin, φInv r * Real.exp (-a * (r - 1) ^ 2)) /
            (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2))) /
          ((∫ r in Ioi rMin, φId r * Real.exp (-a * (r - 1) ^ 2)) /
            (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2)))) =
        ((fun a : ℝ ↦
          (∫ r in Ioi rMin, φInv r * Real.exp (-a * (r - 1) ^ 2)) /
            (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2))) /
          fun a : ℝ ↦
            (∫ r in Ioi rMin, id r * Real.exp (-a * (r - 1) ^ 2)) /
              (∫ r in Ioi rMin, Real.exp (-a * (r - 1) ^ 2))) := rfl
    rw [hfn]
    simpa [div_one] using hd
  have ha_tend : Tendsto (fun ε : ℝ ↦ β / (2 * ε)) (𝓝[>] 0) atTop := by
    have hm : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun _ hε ↦
        mul_pos zero_lt_two hε⟩
      have hc : Continuous (fun ε : ℝ ↦ 2 * ε) := continuous_const.mul continuous_id
      have hcw : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝 (2 * 0)) :=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hcw
    have h2 : Tendsto (fun ε : ℝ ↦ (2 * ε)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hm
    simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hβ h2
  have hcomp := hdiv.comp ha_tend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have ha_pos : 0 < β / (2 * ε) := by positivity
  have hInt2 := integrableOn_Ioi_gaussian_sub_one (rMin := rMin) ha_pos
  have hden_pos : 0 < ∫ r in Ioi rMin, Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hInt2]
    have hsup : Function.support (fun r : ℝ ↦ Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2)) ∩
        Ioi rMin = Ioi rMin := by
      ext r; simp [(Real.exp_pos _).ne']
    rw [hsup, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hcongr_inv : ∫ r in Ioi rMin, φInv r * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) =
      ∫ r in Ioi rMin, r⁻¹ * Real.exp (-(β / (2 * ε)) * (r - 1) ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun r (hr : rMin < r) ↦ by
      have hite : φInv r = r⁻¹ := by simp [φInv, hr]
      rw [hite]
  dsimp only [Function.comp_def, threeAtomTruncatedDiffusionSq, φId]
  rw [hcongr_inv, div_div_div_cancel_right₀ hden_pos.ne']

/-- Sharp stiff-limit theorem for the radially truncated effective drift: as $\varepsilon \to 0^+$
for any $\beta > 0$ and $0 < r_{\min} < 1$,
$b_{\mathrm{trunc}}(\beta, \varepsilon, r_{\min}, k, \delta\theta, \theta) \to
-2k((\theta - \pi/2)^2 - \delta\theta^2)(\theta - \pi/2)$. -/
theorem tendsto_threeAtomTruncatedDrift {β rMin : ℝ} (hβ : 0 < β) (hr0 : 0 < rMin)
    (hr1 : rMin < 1) (k δθ θ : ℝ) :
    Tendsto (fun ε : ℝ ↦ threeAtomTruncatedDrift β ε rMin k δθ θ) (𝓝[>] 0)
      (𝓝 (-2 * k * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) * (θ - Real.pi / 2))) := by
  have h1 := (tendsto_threeAtomTruncatedDiffusionSq_one hβ hr0 hr1).neg.mul_const
    (2 * k * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) * (θ - Real.pi / 2))
  have hlim : -1 * (2 * k * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) * (θ - Real.pi / 2)) =
      -2 * k * ((θ - Real.pi / 2) ^ 2 - δθ ^ 2) * (θ - Real.pi / 2) := by ring
  rw [hlim] at h1
  simpa [threeAtomTruncatedDrift] using h1

end GradientHarmonicityAndStiffLimit

end Papers.arxiv_2003_11962
