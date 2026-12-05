module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scarabel, Odo Diekmann, Rossana
   Vermiglio, "Numerical bifurcation analysis of renewal equations via pseudospectral
   approximation", arXiv:2012.05364, https://arxiv.org/abs/2012.05364. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2012_05364.Defs
public import Papers.arxiv_2012_05364.Discretization
public import Papers.arxiv_2012_05364.InterpolationAndPerturbation
public import Papers.arxiv_2012_05364.Stieltjes
public import Papers.arxiv_2012_05364.Volterra

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
import PaperLib.NumericalAnalysis.Approximation.BarycentricLagrange
import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Resolvent Convergence (eq. (4.7), Lemma 3, Lemma 4, and Analyticity)

Formalizes Section 4.1 (lines 671–913) of `arXiv:2012.05364`:
1. The resolvent operator `resolventNBV` representing `(λ I - C₀)⁻¹` (eq. (4.7)), its
   differential-integral relation (eq. (4.10)) (`volterraNBV τ ℂ (λ • ψ - φ) = ψ`), and the
   special case `psiLambda` (eq. (4.15)) for `heavisideQ` together with `etaLambda`.
2. The collocation resolvent vector `collocResolventVec` and polynomial `collocResolventPoly`.
3. **Lemma 3**: uniform well-definedness of `p_M` and `NBV`
   error bound `‖ψ - p_M‖ ≤ c(B) ‖(I - \mathcal{L}_{M-1}) ψ'‖` on bounded subsets `B ⊂ ℂ`.
4. **Lemma 4**: factorial convergence bound
   `‖ψ_λ - p_{M,λ}‖ ≤ C₂(B) C₁(B)^M / M!` via Chebyshev-zero Cauchy remainder interpolation.
5. Analyticity and complex differentiability of `λ ↦ (λ I - D_M)⁻¹ v` and `p_{M,λ}` on the
   resolvent set `{λ | IsUnit (λ I - D_M)}`.

## Source correspondence

`arXiv:2012.05364`, Section 4.1, lines 671–913.

## Formalization notes

`etaLambda lam θ = lam * psiLambda τ lam θ - q θ` on `[-τ, 0)` since `q θ = -1` there.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Topology ENNReal NNReal

namespace Papers.arxiv_2012_05364

/-! ### Resolvent `(λ I - C₀)⁻¹`, `ψ_λ`, and `η_λ` -/

section Resolvent

private theorem intervalIntegrable_exp_mul_nbv {τ : ℝ} [Fact (0 < τ)] (lam : ℂ)
    (φ : NBVFun τ ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-lam * (s : ℂ)) * φ s) volume (-τ) 0 :=
  φ.intervalIntegrable.continuousOn_mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn

private def resolventKernelFun (τ : ℝ) (hτ : 0 < τ) (lam : ℂ) (φ : ℝ → ℂ) (θ : ℝ) : ℂ :=
  let u : ℝ := (Set.projIcc (-τ) 0 (by linarith) θ).1
  Complex.exp (lam * (u : ℂ)) * ∫ s in u..0, Complex.exp (-lam * (s : ℂ)) * φ s

private theorem resolventKernelFun_of_mem {τ : ℝ} (hτ : 0 < τ) (lam : ℂ) (φ : ℝ → ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    resolventKernelFun τ hτ lam φ θ =
      Complex.exp (lam * (θ : ℂ)) * ∫ s in θ..0, Complex.exp (-lam * (s : ℂ)) * φ s := by
  simp [resolventKernelFun, Set.projIcc_of_mem (by linarith : -τ ≤ 0) hθ]

private theorem resolventKernelFun_ac {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ) :
    AbsolutelyContinuousOnInterval (resolventKernelFun τ hτ.out lam φ) (-τ) 0 := by
  have hg := intervalIntegrable_exp_mul_nbv lam φ
  have hF : AbsolutelyContinuousOnInterval
      (fun θ ↦ ∫ s in θ..0, Complex.exp (-lam * (s : ℂ)) * φ s) (-τ) 0 :=
    ((hg.absolutelyContinuousOnInterval_intervalIntegral' (c := 0) Set.right_mem_uIcc).neg).congr
      fun θ _ ↦ by simp [intervalIntegral.integral_symm 0 θ]
  have hE : AbsolutelyContinuousOnInterval (fun θ : ℝ ↦ Complex.exp (lam * (θ : ℂ))) (-τ) 0 :=
    ((LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval).comp_of_contDiffAt
      fun _ _ ↦ (((contDiff_const (𝕜 := ℝ) (c := lam)).mul
        (Complex.ofRealCLM.contDiff (𝕜 := ℝ))).cexp : ContDiff ℝ 1 _).contDiffAt
  refine ((hE.prodMk hF).comp_of_contDiffAt (φ := fun p : ℂ × ℂ ↦ p.1 * p.2)
    fun _ _ ↦ (contDiff_mul (𝕜 := ℝ)).contDiffAt).congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by linarith [hτ.out])] at hθ
  exact (resolventKernelFun_of_mem hτ.out lam φ hθ).symm

/-- Explicit resolvent `(λ I - C₀)⁻¹ φ` mapped into `NBVFun τ ℂ`. -/
def resolventNBV (τ : ℝ) [hτ : Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ) : NBVFun τ ℂ where
  toFun := resolventKernelFun τ hτ.out lam φ
  bv_on' := by
    simpa [Set.uIcc_of_le (by linarith [hτ.out] : -τ ≤ 0)] using
      (resolventKernelFun_ac lam φ).boundedVariationOn
  rightCont' θ hθ := by
    have hcont := (resolventKernelFun_ac lam φ).continuousOn
    rw [Set.uIcc_of_le (by linarith [hτ.out])] at hcont
    exact (hcont.continuousAt (Icc_mem_nhds hθ.1 hθ.2)).continuousWithinAt
  map_zero' := by
    simp [resolventKernelFun_of_mem hτ.out lam φ (Set.right_mem_Icc.mpr (by linarith [hτ.out]))]
  eq_of_le_neg' θ hθ := by
    simp only [resolventKernelFun]
    rw [Set.projIcc_of_le_left (by linarith [hτ.out]) hθ,
      Set.projIcc_of_mem (by linarith [hτ.out]) (Set.left_mem_Icc.mpr (by linarith [hτ.out]))]
  eq_of_nonneg' θ hθ := by
    simp only [resolventKernelFun]
    rw [Set.projIcc_of_right_le (by linarith [hτ.out]) hθ]; simp

/-- Evaluation of `resolventNBV τ lam φ` at `θ ∈ Set.Icc (-τ) 0`. -/
@[simp]
theorem resolventNBV_apply_mem {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    resolventNBV τ lam φ θ =
      Complex.exp (lam * (θ : ℂ)) * ∫ s in θ..0, Complex.exp (-lam * (s : ℂ)) * φ s :=
  resolventKernelFun_of_mem hτ.out lam φ hθ

/-- Every `resolventNBV τ lam φ` belongs to `AC₀`. -/
theorem isAC0_resolventNBV (τ : ℝ) [Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ) :
    IsAC0 (resolventNBV τ lam φ) := (isAC0_iff _).mpr (resolventKernelFun_ac lam φ)

/-- Integral-equation characterization of `resolventNBV`: `V (λ ψ - φ) = ψ` in `NBVFun τ ℂ`. -/
theorem resolventNBV_eq_volterra_sub (τ : ℝ) [hτ : Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ) :
    volterraNBV τ ℂ (lam • resolventNBV τ lam φ - φ) = resolventNBV τ lam φ := by
  let ψ := resolventNBV τ lam φ
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * φ s
  let F : ℝ → ℂ := fun x ↦ ∫ s in x..0, g s
  let E : ℝ → ℂ := fun x ↦ Complex.exp (lam * (x : ℂ))
  have hE_der : ∀ x : ℝ, HasDerivAt E (lam * E x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul lam
    simpa [E, mul_comm] using h1.cexp
  have hae_F : ∀ᵐ x, x ∈ Set.uIcc (-τ) 0 → HasDerivAt F (-g x) x := by
    filter_upwards [(intervalIntegrable_exp_mul_nbv lam φ).ae_hasDerivAt_integral] with x hx hm
    exact (hx hm 0 Set.right_mem_uIcc).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ intervalIntegral.integral_symm 0 t)
  have hae_not : ∀ᵐ x : ℝ, x ∉ ({-τ, 0} : Set ℝ) := by
    rw [ae_iff, show {a : ℝ | ¬a ∉ ({-τ, 0} : Set ℝ)} = ({-τ, 0} : Set ℝ) from
      by ext a; simp only [Set.mem_ofPred_eq, not_not]]
    exact ((Set.finite_singleton 0).insert (-τ)).measure_zero volume
  have hae_ψ : ∀ᵐ x ∂volume.restrict (Set.Icc (-τ) 0), deriv ψ x = lam * ψ x - φ x := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_F, hae_not] with x hxF hxnot hxmem
    have hxmem_u : x ∈ Set.uIcc (-τ) 0 := by rwa [Set.uIcc_of_le (by linarith [hτ.out])]
    have hxIoo : x ∈ Set.Ioo (-τ) 0 := ⟨lt_of_le_of_ne hxmem.1 fun h ↦ hxnot (by simp [h]),
      lt_of_le_of_ne hxmem.2 fun h ↦ hxnot (by simp [h])⟩
    have hexp_mul : E x * Complex.exp (-lam * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add, show lam * (x : ℂ) + -lam * (x : ℂ) = 0 by ring, Complex.exp_zero]
    have hderiv_val : (lam * E x) * F x + E x * (-g x) = lam * ψ x - φ x := by
      rw [resolventNBV_apply_mem lam φ hxmem]; dsimp [E, F, g]
      linear_combination -(φ x) * hexp_mul
    exact ((((hE_der x).mul (hxF hxmem_u)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hxIoo.1 hxIoo.2] with t ht
      exact resolventNBV_apply_mem lam φ (Set.Ioo_subset_Icc_self ht))).congr_deriv
        hderiv_val).deriv
  apply NBVFun.ext_Icc hτ.out.le; intro θ hθ
  have hcongr : ∫ s in θ..0, (lam • ψ - φ) s = ∫ s in θ..0, deriv ψ s := by
    rw [intervalIntegral.integral_of_le hθ.2, intervalIntegral.integral_of_le hθ.2]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      ((Set.Ioc_subset_Ioc_left hθ.1).trans Set.Ioc_subset_Icc_self) hae_ψ] with s hs
    simpa [NBVFun.sub_apply, NBVFun.smul_apply] using hs.symm
  have hftc := ((isAC0_resolventNBV τ lam φ).absolutelyContinuousOnInterval.mono
    (by rw [Set.uIcc_of_le hθ.2, Set.uIcc_of_le (by linarith [hτ.out])]
        exact Set.Icc_subset_Icc_left hθ.1)).integral_deriv_eq_sub_of_finiteDimensional
  rw [volterraNBV_apply, volterraFun_of_mem hθ, hcongr, hftc, ψ.apply_zero, zero_sub, neg_neg]

/-- `λ • resolventNBV τ λ φ - φ ∈ C₀(resolventNBV τ λ φ)`. -/
theorem mem_C0Set_resolventNBV (τ : ℝ) [Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ) :
    lam • resolventNBV τ lam φ - φ ∈ C0Set (resolventNBV τ lam φ) :=
  (mem_C0Set_iff _ _).mpr (resolventNBV_eq_volterra_sub τ lam φ)

/-- Every `resolventNBV τ λ φ` belongs to `D(C₀)`. -/
theorem resolventNBV_mem_C0Domain (τ : ℝ) [Fact (0 < τ)] (lam : ℂ) (φ : NBVFun τ ℂ) :
    resolventNBV τ lam φ ∈ C0Domain τ ℂ :=
  (mem_C0Domain_iff _).mpr ⟨lam • resolventNBV τ lam φ - φ, resolventNBV_eq_volterra_sub τ lam φ⟩

/-- When `φ` is continuous on `[-τ, 0]`, `resolventNBV τ λ φ` has within-interval derivative
`λ ψ(θ) - φ(θ)` at every `θ ∈ [-τ, 0]`. -/
theorem hasDerivWithinAt_resolventNBV {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ)
    {φ : NBVFun τ ℂ} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ) 0) :
    HasDerivWithinAt (resolventNBV τ lam φ) (lam * resolventNBV τ lam φ θ - φ θ)
      (Set.Icc (-τ) 0) θ := by
  let φext : ℝ → ℂ := Set.IccExtend (by linarith [hτ.out] : -τ ≤ 0) (fun x ↦ φ x.1)
  let gext : ℝ → ℂ := fun s ↦ Complex.exp (-lam * (s : ℂ)) * φext s
  have hgext : Continuous gext :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((continuousOn_iff_continuous_domRestrict.mp hφ).comp continuous_projIcc)
  have hF_der : HasDerivAt (fun x : ℝ ↦ ∫ s in x..0, gext s) (-gext θ) θ :=
    ((intervalIntegral.integral_hasDerivAt_right (hgext.intervalIntegrable 0 θ)
      (hgext.stronglyMeasurableAtFilter _ _) hgext.continuousAt).neg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ intervalIntegral.integral_symm 0 t)
  have hE_der : HasDerivAt (fun x : ℝ ↦ Complex.exp (lam * (x : ℂ)))
      (lam * Complex.exp (lam * (θ : ℂ))) θ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul lam
    simpa [mul_comm] using h1.cexp
  have heq : Set.EqOn (fun x : ℝ ↦ Complex.exp (lam * (x : ℂ)) * ∫ s in x..0, gext s)
      (resolventNBV τ lam φ) (Set.Icc (-τ) 0) := fun x hx ↦ by
    rw [resolventNBV_apply_mem lam φ hx]
    refine congrArg (Complex.exp (lam * (x : ℂ)) * ·)
      (intervalIntegral.integral_congr fun s hs ↦ ?_)
    have hs_mem := Set.uIcc_subset_Icc hx (Set.right_mem_Icc.mpr (by linarith [hτ.out])) hs
    simp [gext, φext, Set.IccExtend_of_mem _ _ hs_mem]
  have hexp_mul : Complex.exp (lam * (θ : ℂ)) * Complex.exp (-lam * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show lam * (θ : ℂ) + -lam * (θ : ℂ) = 0 by ring, Complex.exp_zero]
  have hderiv_val : (lam * Complex.exp (lam * (θ : ℂ))) * (∫ s in θ..0, gext s) +
      Complex.exp (lam * (θ : ℂ)) * (-gext θ) = lam * resolventNBV τ lam φ θ - φ θ := by
    have heqθ := heq hθ; have hφθ : φext θ = φ θ := Set.IccExtend_of_mem _ _ hθ
    dsimp [gext] at *; rw [← heqθ, hφθ]; linear_combination -(φ θ) * hexp_mul
  exact ((hE_der.mul hF_der).congr_deriv hderiv_val).hasDerivWithinAt.congr
    heq.symm (heq hθ).symm

/-- Special resolvent element `ψ_λ := (λ I - C₀)⁻¹ q`. -/
def psiLambda (τ : ℝ) [Fact (0 < τ)] (lam : ℂ) : NBVFun τ ℂ :=
  resolventNBV τ lam (heavisideQ τ ℂ)

/-- Definitional formula for `psiLambda`. -/
theorem psiLambda_def (τ : ℝ) [hτ : Fact (0 < τ)] (lam : ℂ) :
    psiLambda τ lam = resolventNBV τ lam (heavisideQ τ ℂ) := by rfl

/-- `psiLambda τ λ` belongs to `AC₀`. -/
theorem isAC0_psiLambda (τ : ℝ) [Fact (0 < τ)] (lam : ℂ) : IsAC0 (psiLambda τ lam) :=
  isAC0_resolventNBV τ lam (heavisideQ τ ℂ)

/-- Integral-equation identity `V(λ ψ_λ - q) = ψ_λ`. -/
theorem psiLambda_eq_volterra_sub (τ : ℝ) [Fact (0 < τ)] (lam : ℂ) :
    volterraNBV τ ℂ (lam • psiLambda τ lam - heavisideQ τ ℂ) = psiLambda τ lam :=
  resolventNBV_eq_volterra_sub τ lam (heavisideQ τ ℂ)

/-- Explicit formula on `[-τ, 0]`:
`ψ_λ(θ) = (e^{λ θ} - 1) / λ` for `λ ≠ 0` and `ψ_0(θ) = θ`. -/
@[simp]
theorem psiLambda_apply_mem (τ : ℝ) [hτ : Fact (0 < τ)] (lam : ℂ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-τ) 0) :
    psiLambda τ lam θ = if lam = 0 then (θ : ℂ) else (Complex.exp (lam * (θ : ℂ)) - 1) / lam := by
  rw [psiLambda_def, resolventNBV_apply_mem lam (heavisideQ τ ℂ) hθ]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc θ 0 →
      Complex.exp (-lam * (s : ℂ)) * heavisideQ τ ℂ s = -Complex.exp (-lam * (s : ℂ)) := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by rw [ae_iff]; simp] with s hs0 hs
    rw [Set.uIoc_of_le hθ.2] at hs
    simp [heavisideQ_apply, lt_of_le_of_ne hs.2 hs0]
  rw [intervalIntegral.integral_congr_ae hae]
  split_ifs with hlam
  · subst hlam; simp
  · have hder : ∀ s ∈ Set.uIcc θ 0, HasDerivAt
        (fun t : ℝ ↦ Complex.exp (-lam * (t : ℂ)) / lam) (-Complex.exp (-lam * (s : ℂ))) s :=
      fun s _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -lam * (t : ℂ)) (-lam) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-lam)
        convert (h1.cexp.div_const lam) using 1; field_simp [hlam]
    have hint : IntervalIntegrable (fun s : ℝ ↦ -Complex.exp (-lam * (s : ℂ))) volume θ 0 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).neg.intervalIntegrable θ 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hexp_mul : Complex.exp (lam * (θ : ℂ)) * Complex.exp (-lam * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show lam * (θ : ℂ) + -lam * (θ : ℂ) = 0 by ring, Complex.exp_zero]
    field_simp [hlam]; rw [show -(lam * (θ : ℂ)) = -lam * (θ : ℂ) by ring]
    linear_combination -hexp_mul

/-- Smooth derivative extension `η_λ(θ) = exp (λ θ)` of `ψ_λ'` on `[-τ, 0]`. -/
def etaLambda (lam : ℂ) (θ : ℝ) : ℂ := Complex.exp (lam * (θ : ℂ))

/-- Definitional formula for `etaLambda`. -/
theorem etaLambda_def (lam : ℂ) (θ : ℝ) :
    etaLambda lam θ = Complex.exp (lam * (θ : ℂ)) := by rfl

/-- Pointwise evaluation of `etaLambda`. -/
@[simp]
theorem etaLambda_apply (lam : ℂ) (θ : ℝ) :
    etaLambda lam θ = Complex.exp (lam * (θ : ℂ)) := by rfl

/-- Identity `η_λ(θ) = λ ψ_λ(θ) + 1` for all `θ ∈ [-τ, 0]`. -/
theorem etaLambda_eq (τ : ℝ) [hτ : Fact (0 < τ)] (lam : ℂ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-τ) 0) :
    etaLambda lam θ = lam * psiLambda τ lam θ + 1 := by
  rw [etaLambda_apply, psiLambda_apply_mem τ lam hθ]
  split_ifs with hlam
  · subst hlam; simp
  · field_simp [hlam]; ring

/-- Identity `η_λ(θ) = λ ψ_λ(θ) - q(θ)` on `[-τ, 0)`. -/
theorem etaLambda_eq_of_mem_Ico (τ : ℝ) [hτ : Fact (0 < τ)] (lam : ℂ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-τ) 0) :
    etaLambda lam θ = lam * psiLambda τ lam θ - heavisideQ τ ℂ θ := by
  rw [etaLambda_eq τ lam (Set.Ico_subset_Icc_self hθ), heavisideQ_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h hθ.2).elim)]
  ring

end Resolvent

/-! ### Collocation Resolvent Vector/Polynomial and Unified Perturbation Estimate -/

section CollocResolvent

/-- Collocation resolvent vector `(λ I - D_M)⁻¹ v` via `Ring.inverse` in `(Fin M → ℂ) →L[ℂ]`. -/
def collocResolventVec {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) (lam : ℂ) (v : Fin M → ℂ) :
    Fin M → ℂ :=
  Ring.inverse (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) v

/-- Definitional formula for `collocResolventVec`. -/
theorem collocResolventVec_def {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) (lam : ℂ) (v : Fin M → ℂ) :
    collocResolventVec m lam v =
      Ring.inverse (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) v := by rfl

/-- Collocation resolvent polynomial `P_M (λ I - D_M)⁻¹ v` in `NBVFun τ ℂ`. -/
def collocResolventPoly {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) [Fact (0 < τ)] (lam : ℂ)
    (v : Fin M → ℂ) : NBVFun τ ℂ :=
  liftNBV m ℂ (collocResolventVec m lam v)

/-- Definitional formula for `collocResolventPoly`. -/
theorem collocResolventPoly_def {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) [Fact (0 < τ)] (lam : ℂ)
    (v : Fin M → ℂ) :
    collocResolventPoly m lam v = liftNBV m ℂ (collocResolventVec m lam v) := by rfl

/-- Every `collocResolventPoly m λ v` belongs to `AC₀`. -/
theorem isAC0_collocResolventPoly {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) [Fact (0 < τ)] (lam : ℂ)
    (v : Fin M → ℂ) : IsAC0 (collocResolventPoly m lam v) := isAC0_liftNBV m ℂ _

private theorem continuous_algebraMap_complex : Continuous (algebraMap ℝ ℂ) := by
  simpa only [RCLike.algebraMap_eq_ofReal] using RCLike.continuous_ofReal

private def polyDerivCont {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) (y : Fin M → ℂ) :
    C(Set.Icc (-τ) 0, ℂ) where
  toFun θ := ∑ j : Fin M, y j * algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval θ.1)
  continuous_toFun := by
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul (continuous_algebraMap_complex.comp
        ((augBasis m j.succ).derivative.continuous.comp continuous_subtype_val))

private theorem innerInterpOp_polyDerivCont {M : ℕ} {τ : ℝ} (m : CollocMesh M τ)
    (y : Fin M → ℂ) : innerInterpOp m ℂ (polyDerivCont m y) = polyDerivCont m y := by
  let bC : Fin M → C(Set.Icc (-τ) 0, ℂ) := fun j ↦
    ⟨fun θ ↦ algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval θ.1),
      continuous_algebraMap_complex.comp
        ((augBasis m j.succ).derivative.continuous.comp continuous_subtype_val)⟩
  rw [show polyDerivCont m y = ∑ j : Fin M, y j • bC j from
    ContinuousMap.ext fun θ ↦ by simp [polyDerivCont, bC, smul_eq_mul], map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]; congr 1
  exact innerInterpOp_of_degree_lt m ℂ ((Polynomial.natDegree_derivative_le
    (p := augBasis m j.succ)).trans_lt <| by
    rw [natDegree_augBasis]; exact Nat.sub_lt m.pos one_pos)

private theorem volterraCont_polyDerivCont {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (y : Fin M → ℂ) (θ : Set.Icc (-τ) 0) :
    volterraCont τ ℂ (polyDerivCont m y) θ = liftNBV m ℂ y θ.1 := by
  rw [volterraCont_apply, volterraContOp_apply_mem _ θ.2, liftNBV_apply_mem m ℂ y θ.2,
    intervalIntegral.integral_congr (g := fun s : ℝ ↦ ∑ j : Fin M,
      y j * algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval s)) fun s hs ↦ by
      have hs_mem := Set.uIcc_subset_Icc θ.2 (Set.right_mem_Icc.mpr (by linarith [hτ.out])) hs
      simp [polyDerivCont, Set.projIcc_of_mem (by linarith [hτ.out]) hs_mem]]
  rw [intervalIntegral.integral_finsetSum]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ algebraMap ℝ ℂ ((augBasis m j.succ).eval t))
      (f' := fun s : ℝ ↦ algebraMap ℝ ℂ ((augBasis m j.succ).derivative.eval s))
      (fun s _ ↦ by simpa [Algebra.algebraMap_eq_smul_one] using
        ((augBasis m j.succ).hasDerivAt s).smul_const (1 : ℂ))
      ((continuous_algebraMap_complex.comp
        (augBasis m j.succ).derivative.continuous).intervalIntegrable θ.1 0),
      eval_augBasis_succ_zero, map_zero, zero_sub, mul_neg, neg_neg]
  · exact fun j _ ↦ (continuous_const.mul (continuous_algebraMap_complex.comp
      (augBasis m j.succ).derivative.continuous)).intervalIntegrable θ.1 0

private theorem norm_nbv_sub_collocResolventPoly_le {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) {v : Fin M → ℂ} {ψ : NBVFun τ ℂ}
    {ψ'C φC : C(Set.Icc (-τ) 0, ℂ)}
    (hVψ' : ∀ θ : Set.Icc (-τ) 0, volterraCont τ ℂ ψ'C θ = ψ θ.1)
    (hψ'_eq : ∀ θ : Set.Icc (-τ) 0, ψ'C θ = lam * ψ θ.1 - φC θ)
    (hv : ∀ k : Fin M, v k = φC ⟨m.nodes k, m.nodes_mem_Icc k⟩)
    (hunit : IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ))
    (e : C(Set.Icc (-τ) 0, ℂ) ≃L[ℂ] C(Set.Icc (-τ) 0, ℂ))
    (he : (e : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) = perturbationOp m lam)
    (he_bd : ‖(e.symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ))‖ ≤
      2 * (1 + ‖lam‖ * expInt τ lam.re)) :
    ‖ψ - collocResolventPoly m lam v‖ ≤
      2 * τ * (1 + ‖lam‖ * expInt τ lam.re) * ‖(1 - innerInterpOp m ℂ) ψ'C‖ := by
  let y : Fin M → ℂ := collocResolventVec m lam v
  let A : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ) := lam • 1 - diffOp m ℂ
  have hAy : A y = v := by
    change (A * Ring.inverse A) v = v; rw [Ring.mul_inverse_cancel A hunit, one_apply_eq_self]
  have hdiff_y : ∀ k : Fin M, diffOp m ℂ y k = lam * y k - v k := fun k ↦ by
    have hk := congrFun hAy k
    simp only [A, sub_apply, smul_apply, one_apply_eq_self, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hk
    linear_combination -hk
  let p'C := polyDerivCont m y
  have hp'_nodes : ∀ k : Fin M, p'C ⟨m.nodes k, m.nodes_mem_Icc k⟩ =
      (lam • volterraCont τ ℂ p'C - φC) ⟨m.nodes k, m.nodes_mem_Icc k⟩ := fun k ↦ by
    have hp1 : p'C ⟨m.nodes k, m.nodes_mem_Icc k⟩ = diffOp m ℂ y k := by
      dsimp [p'C, polyDerivCont]; simp [diffOp_apply, diffMatrix_apply, mul_comm]
    rw [hp1, hdiff_y k, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
      volterraCont_polyDerivCont, liftNBV_apply_node, hv k]
  have hp'_eq : p'C = lam • innerInterpOp m ℂ (volterraCont τ ℂ p'C) - innerInterpOp m ℂ φC := by
    have hp'_id : innerInterpOp m ℂ p'C = p'C := innerInterpOp_polyDerivCont m y
    conv_lhs => rw [← hp'_id, innerInterpOp_congr_nodes m ℂ hp'_nodes]
    rw [map_sub, map_smul]
  have hψ'_interp : innerInterpOp m ℂ ψ'C =
      lam • innerInterpOp m ℂ (volterraCont τ ℂ ψ'C) - innerInterpOp m ℂ φC := by
    have heq : ψ'C = lam • volterraCont τ ℂ ψ'C - φC := by ext θ; simp [hψ'_eq θ, hVψ' θ]
    conv_lhs => rw [heq]; rw [map_sub, map_smul]
  let z : C(Set.Icc (-τ) 0, ℂ) := ψ'C - p'C
  have hpert : perturbationOp m lam z = (1 - innerInterpOp m ℂ) ψ'C := by
    rw [perturbationOp_apply, sub_apply, one_apply_eq_self]
    dsimp [z]; rw [map_sub (volterraCont τ ℂ), map_sub (innerInterpOp m ℂ), smul_sub]
    have hp'_diff : p'C - lam • innerInterpOp m ℂ (volterraCont τ ℂ p'C) =
        -innerInterpOp m ℂ φC :=
      (congrArg (· - lam • innerInterpOp m ℂ (volterraCont τ ℂ p'C)) hp'_eq).trans (by abel)
    rw [show ψ'C - p'C - (lam • innerInterpOp m ℂ (volterraCont τ ℂ ψ'C) -
        lam • innerInterpOp m ℂ (volterraCont τ ℂ p'C)) =
      ψ'C - (lam • innerInterpOp m ℂ (volterraCont τ ℂ ψ'C) +
        (p'C - lam • innerInterpOp m ℂ (volterraCont τ ℂ p'C))) by abel,
      hp'_diff, ← sub_eq_add_neg, ← hψ'_interp]
  have hz_eq : z = e.symm ((1 - innerInterpOp m ℂ) ψ'C) := by
    apply e.injective
    have hez : e z = perturbationOp m lam z :=
      congrArg (fun T : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ) ↦ T z) he
    rw [hez, hpert, e.apply_symm_apply]
  have hz_norm : ‖z‖ ≤ 2 * (1 + ‖lam‖ * expInt τ lam.re) * ‖(1 - innerInterpOp m ℂ) ψ'C‖ :=
    hz_eq ▸ (((e.symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right he_bd (norm_nonneg _)))
  have hvol : ψ - collocResolventPoly m lam v = volterraContOp τ ℂ z := by
    apply NBVFun.ext_Icc hτ.out.le; intro θ hθ
    rw [NBVFun.sub_apply, collocResolventPoly_def, ← volterraCont_polyDerivCont m y ⟨θ, hθ⟩,
      ← hVψ' ⟨θ, hθ⟩, ← ContinuousMap.sub_apply, ← map_sub (volterraCont τ ℂ), volterraCont_apply]
  calc
    ‖ψ - collocResolventPoly m lam v‖ = ‖volterraContOp τ ℂ z‖ := by rw [hvol]
    _ ≤ τ * ‖z‖ := (volterraContOp τ ℂ).le_opNorm z |>.trans
        (mul_le_mul_of_nonneg_right norm_volterraContOp_le (norm_nonneg z))
    _ ≤ τ * (2 * (1 + ‖lam‖ * expInt τ lam.re) * ‖(1 - innerInterpOp m ℂ) ψ'C‖) :=
        mul_le_mul_of_nonneg_left hz_norm hτ.out.le
    _ = 2 * τ * (1 + ‖lam‖ * expInt τ lam.re) * ‖(1 - innerInterpOp m ℂ) ψ'C‖ := by ring

end CollocResolvent

/-! ### Lemma 3 (`\label{l:res,pMcoll,psi-p}`) -/

section Lemma3

/-- Continuous derivative function `θ ↦ λ ψ(θ) - φ(θ)` on `[-τ, 0]` for `φ ∈ NBV ∩ C`. -/
def resolventDerivCont {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ) {φ : NBVFun τ ℂ}
    (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) : C(Set.Icc (-τ) 0, ℂ) where
  toFun θ := lam * resolventNBV τ lam φ θ.1 - φ θ.1
  continuous_toFun :=
    (continuous_const.mul (((isAC0_resolventNBV τ lam φ).continuous hτ.out.le).comp
      continuous_subtype_val)).sub (continuousOn_iff_continuous_domRestrict.mp hφ)

@[simp]
theorem resolventDerivCont_apply {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ) {φ : NBVFun τ ℂ}
    (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) (θ : Set.Icc (-τ) 0) :
    resolventDerivCont lam hφ θ = lam * resolventNBV τ lam φ θ.1 - φ θ.1 := by rfl

private theorem volterraCont_resolventDerivCont {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ)
    {φ : NBVFun τ ℂ} (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) (θ : Set.Icc (-τ) 0) :
    volterraCont τ ℂ (resolventDerivCont lam hφ) θ = resolventNBV τ lam φ θ.1 := by
  rw [volterraCont_apply, volterraContOp_apply_mem _ θ.2, ← resolventNBV_eq_volterra_sub τ lam φ,
    volterraNBV_apply, volterraFun_of_mem θ.2]
  refine congrArg (-·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  have hs_mem := Set.uIcc_subset_Icc θ.2 (Set.right_mem_Icc.mpr (by linarith [hτ.out])) hs
  simp [Set.projIcc_of_mem (by linarith [hτ.out]) hs_mem]

/-- Single-`λ` resolvent error bound: whenever `perturbationOp m λ` is invertible with inverse
norm at most `2 * (1 + ‖λ‖ * expInt τ (Re λ))`, `λ I - D_M` is invertible and `p_M` satisfies
the uniform error bound against `(1 - innerInterpOp m ℂ) ψ'`. -/
theorem resolvent_error_le_of_perturbationInvertible {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) {φ : NBVFun τ ℂ} (hφ : ContinuousOn φ (Set.Icc (-τ) 0))
    (e : C(Set.Icc (-τ) 0, ℂ) ≃L[ℂ] C(Set.Icc (-τ) 0, ℂ))
    (he : (e : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ)) = perturbationOp m lam)
    (he_bd : ‖(e.symm : C(Set.Icc (-τ) 0, ℂ) →L[ℂ] C(Set.Icc (-τ) 0, ℂ))‖ ≤
      2 * (1 + ‖lam‖ * expInt τ lam.re)) :
    IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) ∧
      ‖resolventNBV τ lam φ - collocResolventPoly m lam (restrictNodes m ℂ φ)‖ ≤
        2 * τ * (1 + ‖lam‖ * expInt τ lam.re) *
          ‖(1 - innerInterpOp m ℂ) (resolventDerivCont lam hφ)‖ := by
  have hunit := collocMatrixInvertible_of_perturbationInvertible m lam
    (he ▸ ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective)
  let φC : C(Set.Icc (-τ) 0, ℂ) := ⟨fun θ ↦ φ θ.1, continuousOn_iff_continuous_domRestrict.mp hφ⟩
  refine ⟨hunit, norm_nbv_sub_collocResolventPoly_le m lam (φC := φC)
    (volterraCont_resolventDerivCont lam hφ) (fun _ ↦ rfl)
    (fun k ↦ by rw [restrictNodes_apply]; rfl) hunit e he he_bd⟩

/-- Uniform resolvent error bound for `φ ∈ NBV ∩ C` on bounded subsets `B ⊂ ℂ`: under
`HasSublinearLebesgue seq`, for all sufficiently large `M` and `λ ∈ B`, `λ ∉ σ(D_M)` and
`‖(λ I - C₀)⁻¹ φ - P_M (λ I - D_M)⁻¹ R_M φ‖ ≤ c(B) ‖(I - \mathcal{L}_{M-1}) ψ'‖`. -/
theorem lemma3_resolvent_bound {τ : ℝ} [hτ : Fact (0 < τ)] {φ : NBVFun τ ℂ}
    (hφ : ContinuousOn φ (Set.Icc (-τ) 0)) {seq : ∀ M, 0 < M → CollocMesh M τ}
    (hseq : HasSublinearLebesgue seq) {B : Set ℂ} (hB : Bornology.IsBounded B) :
    let cB : ℝ := 2 * τ * sSup ((fun w : ℂ ↦ 1 + ‖w‖ * expInt τ w.re) '' closure B)
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M → ∀ lam ∈ B,
      lam ∉ spectrum ℂ (diffOp (seq M hM) ℂ) ∧
      IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp (seq M hM) ℂ) ∧
      ‖resolventNBV τ lam φ -
          collocResolventPoly (seq M hM) lam (restrictNodes (seq M hM) ℂ φ)‖ ≤
        cB * ‖(1 - innerInterpOp (seq M hM) ℂ) (resolventDerivCont lam hφ)‖ := by
  intro cB
  obtain ⟨M₀, hM₀⟩ := exists_uniform_perturbation_bound hseq hB
  have hbdd : BddAbove ((fun w : ℂ ↦ 1 + ‖w‖ * expInt τ w.re) '' closure B) :=
    (hB.isCompact_closure.image (continuous_const.add (continuous_norm.mul
      ((continuous_expInt τ).comp Complex.continuous_re)))).bddAbove
  refine ⟨max M₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    fun M hM hMM₀ lam hlam ↦ ?_⟩
  obtain ⟨e, he, he_bd⟩ := hM₀ M hM ((le_max_left M₀ 1).trans hMM₀) lam hlam
  have hpert_unit : IsUnit (perturbationOp (seq M hM) lam) :=
    he ▸ ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective
  obtain ⟨hunit, hle⟩ :=
    resolvent_error_le_of_perturbationInvertible (seq M hM) lam hφ e he he_bd
  refine ⟨notMem_spectrum_diffOp_of_perturbationInvertible (seq M hM) lam hpert_unit, hunit,
    hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_csSup hbdd ⟨lam, subset_closure hlam, rfl⟩) (mul_nonneg zero_le_two hτ.out.le))
      (norm_nonneg _))⟩

end Lemma3

/-! ### Lemma 4 (`\label{l:res_1,error_m_q}`) via Chebyshev-Zero Interpolation -/

section Lemma4

/-- Smooth function `η_λ(θ) = exp (λ θ)` viewed as a continuous map on `[-τ, 0]`. -/
def etaC (τ : ℝ) (lam : ℂ) : C(Set.Icc (-τ) 0, ℂ) where
  toFun θ := etaLambda lam θ.1
  continuous_toFun := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))

@[simp]
theorem etaC_apply (τ : ℝ) (lam : ℂ) (θ : Set.Icc (-τ) 0) :
    etaC τ lam θ = etaLambda lam θ.1 := by rfl

private theorem volterraCont_etaC {τ : ℝ} [hτ : Fact (0 < τ)] (lam : ℂ) (θ : Set.Icc (-τ) 0) :
    volterraCont τ ℂ (etaC τ lam) θ = psiLambda τ lam θ.1 := by
  rw [volterraCont_apply, volterraContOp_apply_mem _ θ.2, ← psiLambda_eq_volterra_sub τ lam,
    volterraNBV_apply, volterraFun_of_mem θ.2]
  refine congrArg (-·) (intervalIntegral.integral_congr_ae ?_)
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by rw [ae_iff]; simp] with s hs0 hs
  rw [Set.uIoc_of_le θ.2.2] at hs
  have hs_Icc : s ∈ Set.Icc (-τ) 0 := ⟨θ.2.1.trans hs.1.le, hs.2⟩
  rw [etaC_apply, Set.projIcc_of_mem (by linarith [hτ.out]) hs_Icc,
    etaLambda_eq_of_mem_Ico τ lam ⟨hs_Icc.1, lt_of_le_of_ne hs.2 hs0⟩]
  simp [NBVFun.sub_apply, NBVFun.smul_apply]

private theorem iteratedDeriv_etaLambda (lam : ℂ) :
    ∀ (k : ℕ) (s : ℝ), iteratedDeriv k (etaLambda lam) s = lam ^ k * Complex.exp (lam * (s : ℂ))
  | 0, s => by simp [etaLambda]
  | k + 1, s => by
    rw [iteratedDeriv_succ, show iteratedDeriv k (etaLambda lam) = fun t : ℝ ↦
      lam ^ k * Complex.exp (lam * (t : ℂ)) from funext (iteratedDeriv_etaLambda lam k)]
    have hd : HasDerivAt (fun t : ℝ ↦ lam ^ k * Complex.exp (lam * (t : ℂ)))
        (lam ^ (k + 1) * Complex.exp (lam * (s : ℂ))) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam
      convert h1.cexp.const_mul (lam ^ k) using 1; ring
    exact hd.deriv

private theorem nodalPoly_chebyshevZeroNode (n : ℕ) :
    Lagrange.nodalPoly Finset.univ (Polynomial.Chebyshev.chebyshevZeroNode n) =
      Polynomial.Chebyshev.monicChebyshevT ℝ (n + 1) := by
  have hdl : (Lagrange.nodalPoly Finset.univ
      (Polynomial.Chebyshev.chebyshevZeroNode n)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree (Lagrange.monic_nodalPoly Finset.univ _).ne_zero,
      Lagrange.natDegree_nodalPoly, Finset.card_univ, Fintype.card_fin]
  have hdr : (Polynomial.Chebyshev.monicChebyshevT ℝ (n + 1)).degree =
      ((n + 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree
        (Polynomial.Chebyshev.monic_monicChebyshevT ℝ (n + 1)).ne_zero,
      Polynomial.Chebyshev.natDegree_monicChebyshevT]
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (Polynomial.Chebyshev.injective_chebyshevZeroNode n).injOn
    (by rw [hdl, Finset.card_univ, Fintype.card_fin]) (hdl.trans hdr.symm)
    ((Lagrange.monic_nodalPoly Finset.univ _).leadingCoeff.trans
      (Polynomial.Chebyshev.monic_monicChebyshevT ℝ (n + 1)).leadingCoeff.symm) fun j _ ↦ ?_
  rw [Lagrange.eval_nodalPoly, Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _),
    Polynomial.Chebyshev.monicChebyshevT_def, Polynomial.eval_mul, Polynomial.eval_C,
    show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring,
    Polynomial.Chebyshev.eval_T_chebyshevZeroNode, mul_zero]

private theorem norm_sub_innerInterpOp_etaC_le {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)]
    (m : CollocMesh M τ) (lam : ℂ) :
    ‖(1 - innerInterpOp m ℂ) (etaC τ lam)‖ ≤
      4 * (1 + innerLebesgueConst m) * (τ / 4) ^ M * ‖lam‖ ^ M *
        max (Real.exp (-τ * lam.re)) 1 / (M.factorial : ℝ) := by
  let n : ℕ := M - 1
  have hn1 : n + 1 = M := Nat.sub_add_cancel m.pos
  have hneg_lt : -τ < 0 := neg_lt_zero.mpr hτ.out
  let ξ : Fin (n + 1) → ℝ := Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 n
  have hξ_inj : Function.Injective ξ :=
    Polynomial.Chebyshev.injective_affineChebyshevZeroNode hneg_lt n
  have hξ_mem : ∀ j, ξ j ∈ Set.Icc (-τ) 0 :=
    Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc hneg_lt.le n
  have hcd : ContDiff ℝ (n + 1) (etaLambda lam) :=
    ((contDiff_const (𝕜 := ℝ) (c := lam)).mul (Complex.ofRealCLM.contDiff (𝕜 := ℝ))).cexp
  let B_d : ℝ := ‖lam‖ ^ M * max (Real.exp (-τ * lam.re)) 1
  have hB_d_nn : 0 ≤ B_d := mul_nonneg (pow_nonneg (norm_nonneg _) M)
    (le_max_of_le_right zero_le_one)
  have hB_d : ∀ s ∈ Set.Icc (-τ) 0,
      ‖iteratedDerivWithin (n + 1) (etaLambda lam) (Set.Icc (-τ) 0) s‖ ≤ B_d := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hneg_lt) hcd.contDiffAt hs,
      iteratedDeriv_etaLambda lam (n + 1) s, hn1, norm_mul, norm_pow, Complex.norm_exp,
      show (lam * (s : ℂ)).re = lam.re * s by simp [Complex.mul_re]]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) M)
    rcases le_total lam.re 0 with hre | hre
    · exact (Real.exp_le_exp.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
  let pRecon : ℝ → ℂ := Lagrange.nodalReconstruct ξ (fun j ↦ etaLambda lam (ξ j))
  have hrecon_le : ∀ θ ∈ Set.Icc (-τ) 0,
      ‖etaLambda lam θ - pRecon θ‖ ≤ 2 * (τ / 4) ^ M * B_d / (M.factorial : ℝ) := fun θ hθ ↦ by
    have hnr := Lagrange.norm_sub_nodalReconstruct_le hneg_lt hξ_inj hξ_mem hcd.contDiffOn hB_d hθ
    let x : ℝ := (2 * θ + τ) / τ
    have hτ_pos := hτ.out
    have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
      dsimp [x]; rw [Set.mem_Icc, le_div_iff₀ hτ_pos, div_le_iff₀ hτ_pos]
      constructor <;> linarith [hθ.1, hθ.2]
    have hdiff_eq : ∀ j : Fin (n + 1),
        θ - ξ j = (τ / 2) * (x - Polynomial.Chebyshev.chebyshevZeroNode n j) := fun j ↦ by
      rw [show ξ j = Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 n j from rfl,
        Polynomial.Chebyshev.affineChebyshevZeroNode_def]
      dsimp [x]; field_simp [hτ_pos.ne']; ring
    have hprod_eq : ∏ j : Fin (n + 1), |θ - ξ j| =
        (τ / 2) ^ M * |(Polynomial.Chebyshev.monicChebyshevT ℝ M).eval x| := by
      simp_rw [hdiff_eq, abs_mul, abs_of_pos (half_pos hτ_pos), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn1, ← Finset.abs_prod]
      congr 2; rw [← Lagrange.eval_nodalPoly, nodalPoly_chebyshevZeroNode n, hn1]
    have hprod_le : ∏ j : Fin (n + 1), |θ - ξ j| ≤ 2 * (τ / 4) ^ M := by
      rw [hprod_eq]
      refine (mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_monicChebyshevT_le M hx)
        (pow_nonneg (half_pos hτ_pos).le M)).trans_eq ?_
      have h2pow : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
        conv_lhs => rw [← hn1, pow_succ']; simp [n]
      rw [div_pow, div_pow, show (4 : ℝ) ^ M = (2 : ℝ) ^ M * (2 : ℝ) ^ M by
        rw [← mul_pow]; norm_num, h2pow]; field_simp
    refine hnr.trans ?_
    rw [show (n + 1).factorial = M.factorial from congrArg Nat.factorial hn1,
      div_mul_eq_mul_div, mul_comm B_d _]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod_le hB_d_nn) (Nat.cast_nonneg _)
  have hpart : ∀ (part : ℂ →L[ℝ] ℝ), (∀ z : ℂ, |part z| ≤ ‖z‖) →
      let fC : C(Set.Icc (-τ) 0, ℝ) :=
        ⟨fun θ ↦ part (etaC τ lam θ), part.continuous.comp (etaC τ lam).continuous⟩
      ‖fC - innerInterpOp m ℝ fC‖ ≤
        (1 + innerLebesgueConst m) * (2 * (τ / 4) ^ M * B_d / (M.factorial : ℝ)) := by
    intro part hpart_bd fC
    let pP : ℝ[X] := ∑ j : Fin (n + 1),
      Polynomial.C (part (etaLambda lam (ξ j))) * Lagrange.basis Finset.univ ξ j
    have hp_deg : pP ∈ Polynomial.degreeLE ℝ (n : WithBot ℕ) := by
      rw [Polynomial.mem_degreeLE]
      refine (Polynomial.degree_sum_le _ _).trans ((Finset.sup_le_iff).mpr fun j _ ↦ ?_)
      have hbj : (Lagrange.basis Finset.univ ξ j).natDegree = n := by
        rw [Lagrange.natDegree_basis hξ_inj.injOn (Finset.mem_univ j), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]
      exact Polynomial.degree_le_natDegree.trans
        (WithBot.coe_le_coe.mpr ((Polynomial.natDegree_C_mul_le _ _).trans hbj.le))
    have hp_eval : ∀ θ : ℝ, pP.eval θ = part (pRecon θ) := fun θ ↦ by
      simp only [pP, pRecon, Lagrange.nodalReconstruct_apply, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, map_sum, map_smul, smul_eq_mul, mul_comm]
    have hq : ‖fC - innerInterpOp m ℝ fC‖ ≤
        (1 + innerLebesgueConst m) * Polynomial.bestUniformError (-τ) 0 n fC := by
      rw [innerInterpOp_eq_nodalProjector, innerLebesgueConst_def]
      simpa [n] using Lagrange.norm_sub_nodalProjector_le (fun _ ↦ m.nodes_mem_Icc _)
        (fun _ _ hij ↦ Fin.ext (by simpa using congrArg Fin.val (m.injective hij))) fC
    have hbest : Polynomial.bestUniformError (-τ) 0 n fC ≤
        2 * (τ / 4) ^ M * B_d / (M.factorial : ℝ) := by
      refine (Polynomial.bestUniformError_le_of_mem_degreeLE fC hp_deg).trans
        ((ContinuousMap.norm_le _ (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
          (pow_nonneg (div_nonneg hτ.out.le (by norm_num)) M)) hB_d_nn)
          (Nat.cast_nonneg _))).mpr fun θ ↦ ?_)
      change |part (etaLambda lam θ.1) - pP.eval θ.1| ≤ _
      rw [hp_eval θ.1, ← map_sub]; exact (hpart_bd _).trans (hrecon_le θ.1 θ.2)
    exact hq.trans (mul_le_mul_of_nonneg_left hbest (by linarith [innerLebesgueConst_nonneg m]))
  let etaRe : C(Set.Icc (-τ) 0, ℝ) :=
    ⟨fun θ ↦ Complex.reCLM (etaC τ lam θ), Complex.reCLM.continuous.comp (etaC τ lam).continuous⟩
  let etaIm : C(Set.Icc (-τ) 0, ℝ) :=
    ⟨fun θ ↦ Complex.imCLM (etaC τ lam θ), Complex.imCLM.continuous.comp (etaC τ lam).continuous⟩
  have herr_re := hpart Complex.reCLM Complex.abs_re_le_norm
  have herr_im := hpart Complex.imCLM Complex.abs_im_le_norm
  have hsplit : ∀ θ : Set.Icc (-τ) 0, ((1 - innerInterpOp m ℂ) (etaC τ lam)) θ =
      ((etaRe - innerInterpOp m ℝ etaRe) θ : ℂ) +
        ((etaIm - innerInterpOp m ℝ etaIm) θ : ℂ) * Complex.I := fun θ ↦ by
    change etaC τ lam θ - innerInterpOp m ℂ (etaC τ lam) θ = _
    have hL : innerInterpOp m ℂ (etaC τ lam) θ =
        (innerInterpOp m ℝ etaRe θ : ℂ) + (innerInterpOp m ℝ etaIm θ : ℂ) * Complex.I := by
      simp only [innerInterpOp_apply, Algebra.algebraMap_self, RingHom.id_apply, etaRe, etaIm,
        ContinuousMap.coe_mk, Complex.reCLM_apply, Complex.imCLM_apply]
      have hterm (j : Fin M) : etaC τ lam ⟨m.nodes j, m.nodes_mem_Icc j⟩ *
            algebraMap ℝ ℂ ((innerBasis m j).eval θ.1) =
          algebraMap ℝ ℂ ((etaC τ lam ⟨m.nodes j, m.nodes_mem_Icc j⟩).re *
            (innerBasis m j).eval θ.1) + algebraMap ℝ ℂ ((etaC τ lam
            ⟨m.nodes j, m.nodes_mem_Icc j⟩).im * (innerBasis m j).eval θ.1) * Complex.I := by
        conv_lhs => rw [← Complex.re_add_im (etaC τ lam ⟨m.nodes j, m.nodes_mem_Icc j⟩)]
        simp only [Complex.coe_algebraMap, Complex.ofReal_mul]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, Complex.coe_algebraMap]
    rw [hL, show etaC τ lam θ = (etaRe θ : ℂ) + (etaIm θ : ℂ) * Complex.I from
      (Complex.re_add_im (etaC τ lam θ)).symm]
    simp only [ContinuousMap.sub_apply]; push_cast; ring
  have hR_nn : 0 ≤ 4 * (1 + innerLebesgueConst m) * (τ / 4) ^ M * ‖lam‖ ^ M *
      max (Real.exp (-τ * lam.re)) 1 / (M.factorial : ℝ) := by
    have := innerLebesgueConst_nonneg m; have := hτ.out.le; positivity
  refine (ContinuousMap.norm_le _ hR_nn).mpr fun θ ↦ ?_
  rw [hsplit θ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real]
  have h1 := (ContinuousMap.norm_coe_le_norm (etaRe - innerInterpOp m ℝ etaRe) θ).trans herr_re
  have h2 := (ContinuousMap.norm_coe_le_norm (etaIm - innerInterpOp m ℝ etaIm) θ).trans herr_im
  exact (add_le_add h1 h2).trans_eq (by dsimp [B_d]; ring)

private theorem one_add_le_two_pow : ∀ M : ℕ, (1 : ℝ) + (M : ℝ) ≤ (2 : ℝ) ^ M
  | 0 => by norm_num
  | k + 1 => by
    rw [Nat.cast_succ, pow_succ']
    linarith [one_add_le_two_pow k, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]

private theorem eventually_four_tau_le_four_pow {τ : ℝ} (hτ : 0 < τ)
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq) :
    ∃ M₁ : ℕ, ∀ (M : ℕ) (hM : 0 < M), M₁ ≤ M →
      4 * τ * (1 + innerLebesgueConst (seq M hM)) ≤ (4 : ℝ) ^ M := by
  obtain ⟨Ma, hMa⟩ := (Metric.tendsto_atTop.mp ((hasSublinearLebesgue_iff seq).mp hseq)) 1 one_pos
  have hpow : Tendsto (fun M : ℕ ↦ (4 * τ) * (1 / 2 : ℝ) ^ M) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 4 * τ)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨Mb, hMb⟩ := (Metric.tendsto_atTop.mp hpow) 1 one_pos
  refine ⟨max Ma Mb, fun M hM hMM ↦ ?_⟩
  have hle_M : innerLebesgueConst (seq M hM) ≤ (M : ℝ) := by
    have hm := hMa M ((le_max_left Ma Mb).trans hMM)
    simp only [hM, ↓reduceDIte, Real.dist_eq, sub_zero] at hm
    exact (div_le_one (by exact_mod_cast hM)).mp ((le_abs_self _).trans hm.le)
  have hhalf : (4 * τ) * (1 / 2 : ℝ) ^ M ≤ 1 := by
    have hm := hMb M ((le_max_right Ma Mb).trans hMM)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm; exact hm.le
  have h2pow : 4 * τ * (2 : ℝ) ^ M ≤ (4 : ℝ) ^ M := by
    have h4le : 4 * τ ≤ (2 : ℝ) ^ M := by
      have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ M)
      rwa [mul_assoc, one_div, inv_pow, inv_mul_cancel₀ (by positivity), mul_one, one_mul] at hmul
    rw [show (4 : ℝ) ^ M = (2 : ℝ) ^ M * (2 : ℝ) ^ M by rw [← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_right h4le (by positivity)
  calc
    4 * τ * (1 + innerLebesgueConst (seq M hM)) ≤ 4 * τ * (1 + (M : ℝ)) := by gcongr
    _ ≤ 4 * τ * (2 : ℝ) ^ M := by gcongr; exact one_add_le_two_pow M
    _ ≤ (4 : ℝ) ^ M := h2pow

/-- Factorial resolvent convergence bound for `ψ_λ = (λ I - C₀)⁻¹ q`: on any bounded subset
`B ⊂ ℂ`, under `HasSublinearLebesgue seq`, for all sufficiently large `M` and `λ ∈ B`,
`λ ∉ σ(D_M)` and `‖ψ_λ - P_M (λ I - D_M)⁻¹ (-1)‖ ≤ C₂(B) * C₁(B)^M / M!`. -/
theorem lemma4_psiLambda_bound {τ : ℝ} [hτ : Fact (0 < τ)]
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {B : Set ℂ} (hB : Bornology.IsBounded B) :
    let C₁ : ℝ := τ * sSup ((fun w : ℂ ↦ ‖w‖) '' closure B)
    let C₂ : ℝ := 2 * sSup ((fun w : ℂ ↦
      (1 + ‖w‖ * expInt τ w.re) * max (Real.exp (-τ * w.re)) 1) '' closure B)
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M → ∀ lam ∈ B,
      lam ∉ spectrum ℂ (diffOp (seq M hM) ℂ) ∧
      IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp (seq M hM) ℂ) ∧
      ‖psiLambda τ lam - collocResolventPoly (seq M hM) lam (fun _ ↦ -1)‖ ≤
        C₂ * (C₁ ^ M) / (M.factorial : ℝ) := by
  intro C₁ C₂
  obtain ⟨M₀, hM₀⟩ := exists_uniform_perturbation_bound hseq hB
  obtain ⟨M₁, hM₁⟩ := eventually_four_tau_le_four_pow hτ.out hseq
  have hcont₂ : Continuous (fun w : ℂ ↦
      (1 + ‖w‖ * expInt τ w.re) * max (Real.exp (-τ * w.re)) 1) :=
    (continuous_const.add (continuous_norm.mul
      ((continuous_expInt τ).comp Complex.continuous_re))).mul
      ((Real.continuous_exp.comp
        (continuous_const.mul Complex.continuous_re)).max continuous_const)
  have hbdd₁ := (hB.isCompact_closure.image continuous_norm).bddAbove
  have hbdd₂ := (hB.isCompact_closure.image hcont₂).bddAbove
  refine ⟨max (max M₀ M₁) 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
    fun M hM hMM lam hlam ↦ ?_⟩
  obtain ⟨e, he, he_bd⟩ :=
    hM₀ M hM ((le_max_left M₀ M₁).trans ((le_max_left _ 1).trans hMM)) lam hlam
  have hpert_unit : IsUnit (perturbationOp (seq M hM) lam) :=
    he ▸ ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective
  have hunit := collocMatrixInvertible_of_perturbationInvertible (seq M hM) lam hpert_unit
  let φC : C(Set.Icc (-τ) 0, ℂ) := ⟨fun _ ↦ (-1 : ℂ), continuous_const⟩
  have hpsi_bd : ‖psiLambda τ lam - collocResolventPoly (seq M hM) lam (fun _ ↦ -1)‖ ≤
      2 * τ * (1 + ‖lam‖ * expInt τ lam.re) * ‖(1 - innerInterpOp (seq M hM) ℂ) (etaC τ lam)‖ :=
    norm_nbv_sub_collocResolventPoly_le (seq M hM) lam (φC := φC) (volterraCont_etaC lam)
      (fun θ ↦ by rw [etaC_apply, etaLambda_eq τ lam θ.2]; simp [φC])
      (fun _ ↦ rfl) hunit e he he_bd
  have hleb := hM₁ M hM ((le_max_right M₀ M₁).trans ((le_max_left _ 1).trans hMM))
  have hpow_le : (4 * τ * (1 + innerLebesgueConst (seq M hM))) * (τ / 4) ^ M ≤ τ ^ M :=
    (mul_le_mul_of_nonneg_right hleb (pow_nonneg (div_nonneg hτ.out.le (by norm_num)) M)).trans_eq
      (by rw [← mul_pow]; field_simp)
  have hfact_nn : (0 : ℝ) ≤ (M.factorial : ℝ) := Nat.cast_nonneg M.factorial
  have hfac1_nn : 0 ≤ 1 + ‖lam‖ * expInt τ lam.re :=
    add_nonneg zero_le_one (mul_nonneg (norm_nonneg lam) (expInt_nonneg hτ.out.le lam.re))
  have hfac2_nn : 0 ≤ 2 * ((1 + ‖lam‖ * expInt τ lam.re) * max (Real.exp (-τ * lam.re)) 1) :=
    mul_nonneg zero_le_two (mul_nonneg hfac1_nn (le_max_of_le_right zero_le_one))
  have hbd_lam : ‖psiLambda τ lam - collocResolventPoly (seq M hM) lam (fun _ ↦ -1)‖ ≤
      2 * ((1 + ‖lam‖ * expInt τ lam.re) * max (Real.exp (-τ * lam.re)) 1) *
        ((τ * ‖lam‖) ^ M) / (M.factorial : ℝ) := by
    calc
      ‖psiLambda τ lam - collocResolventPoly (seq M hM) lam (fun _ ↦ -1)‖
        ≤ 2 * τ * (1 + ‖lam‖ * expInt τ lam.re) *
            (4 * (1 + innerLebesgueConst (seq M hM)) * (τ / 4) ^ M * ‖lam‖ ^ M *
              max (Real.exp (-τ * lam.re)) 1 / (M.factorial : ℝ)) :=
          hpsi_bd.trans (mul_le_mul_of_nonneg_left (norm_sub_innerInterpOp_etaC_le (seq M hM) lam)
            (mul_nonneg (mul_nonneg zero_le_two hτ.out.le) hfac1_nn))
      _ = 2 * ((1 + ‖lam‖ * expInt τ lam.re) * max (Real.exp (-τ * lam.re)) 1) *
            ((4 * τ * (1 + innerLebesgueConst (seq M hM))) * (τ / 4) ^ M) * ‖lam‖ ^ M /
              (M.factorial : ℝ) := by ring
      _ ≤ 2 * ((1 + ‖lam‖ * expInt τ lam.re) * max (Real.exp (-τ * lam.re)) 1) *
            τ ^ M * ‖lam‖ ^ M / (M.factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le hfac2_nn)
            (pow_nonneg (norm_nonneg lam) M)) hfact_nn
      _ = 2 * ((1 + ‖lam‖ * expInt τ lam.re) * max (Real.exp (-τ * lam.re)) 1) *
            ((τ * ‖lam‖) ^ M) / (M.factorial : ℝ) := by rw [mul_pow]; ring
  have h1_sup : τ * ‖lam‖ ≤ C₁ :=
    mul_le_mul_of_nonneg_left (le_csSup hbdd₁ ⟨lam, subset_closure hlam, rfl⟩) hτ.out.le
  have h2_sup : 2 * ((1 + ‖lam‖ * expInt τ lam.re) * max (Real.exp (-τ * lam.re)) 1) ≤ C₂ :=
    mul_le_mul_of_nonneg_left (le_csSup hbdd₂ ⟨lam, subset_closure hlam, rfl⟩) zero_le_two
  refine ⟨notMem_spectrum_diffOp_of_perturbationInvertible (seq M hM) lam hpert_unit, hunit,
    hbd_lam.trans (div_le_div_of_nonneg_right (mul_le_mul h2_sup
      (pow_le_pow_left₀ (mul_nonneg hτ.out.le (norm_nonneg lam)) h1_sup M)
      (pow_nonneg (mul_nonneg hτ.out.le (norm_nonneg lam)) M)
      (hfac2_nn.trans h2_sup)) hfact_nn)⟩

end Lemma4

/-! ### Analyticity and Differentiability of `(λ I - D_M)⁻¹` -/

section Analyticity

/-- The resolvent set `{λ | IsUnit (λ I - D_M)}` is open in `ℂ`. -/
theorem isOpen_resolventSet_diffOp {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) :
    IsOpen {lam : ℂ | IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ)} :=
  Units.isOpen.preimage (by fun_prop)

/-- `λ ↦ collocResolventVec m λ v` is complex-analytic at every `λ₀` in the resolvent set. -/
theorem analyticAt_collocResolventVec {M : ℕ} {τ : ℝ} (m : CollocMesh M τ)
    {lam₀ : ℂ} (hlam : IsUnit (lam₀ • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ))
    (v : Fin M → ℂ) : AnalyticAt ℂ (fun lam ↦ collocResolventVec m lam v) lam₀ := by
  let F : ℂ → ((Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) :=
    fun lam ↦ lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ
  exact AnalyticAt.comp (f := fun lam ↦ Ring.inverse (F lam))
    ((ContinuousLinearMap.apply ℂ (Fin M → ℂ) v).analyticAt _)
    ((analyticOnNhd_inverse (𝕜 := ℂ) (F lam₀) hlam).comp
      ((analyticAt_id.smul analyticAt_const).sub analyticAt_const))

/-- `λ ↦ collocResolventVec m λ v` is complex-differentiable on the resolvent set. -/
theorem differentiableAt_collocResolventVec {M : ℕ} {τ : ℝ} (m : CollocMesh M τ)
    {lam₀ : ℂ} (hlam : IsUnit (lam₀ • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ))
    (v : Fin M → ℂ) : DifferentiableAt ℂ (fun lam ↦ collocResolventVec m lam v) lam₀ :=
  (analyticAt_collocResolventVec m hlam v).differentiableAt

/-- `λ ↦ collocResolventVec m λ v` is analytic on the resolvent set `{λ | IsUnit (λ I - D_M)}`. -/
theorem analyticOnNhd_collocResolventVec {M : ℕ} {τ : ℝ} (m : CollocMesh M τ) (v : Fin M → ℂ) :
    AnalyticOnNhd ℂ (fun lam ↦ collocResolventVec m lam v)
      {lam : ℂ | IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ)} :=
  fun _ hlam ↦ analyticAt_collocResolventVec m hlam v

/-- `λ ↦ collocResolventPoly m λ v` is complex-analytic at every `λ₀` in the resolvent set. -/
theorem analyticAt_collocResolventPoly {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    {lam₀ : ℂ} (hlam : IsUnit (lam₀ • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ))
    (v : Fin M → ℂ) : AnalyticAt ℂ (fun lam ↦ collocResolventPoly m lam v) lam₀ :=
  AnalyticAt.comp (f := fun lam ↦ collocResolventVec m lam v)
    ((liftNBV m ℂ).analyticAt _) (analyticAt_collocResolventVec m hlam v)

/-- `λ ↦ collocResolventPoly m λ v` is complex-differentiable on the resolvent set. -/
theorem differentiableAt_collocResolventPoly {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    {lam₀ : ℂ} (hlam : IsUnit (lam₀ • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ))
    (v : Fin M → ℂ) : DifferentiableAt ℂ (fun lam ↦ collocResolventPoly m lam v) lam₀ :=
  (analyticAt_collocResolventPoly m hlam v).differentiableAt

/-- `λ ↦ collocResolventPoly m λ v` is analytic on `{λ | IsUnit (λ I - D_M)}`. -/
theorem analyticOnNhd_collocResolventPoly {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    (v : Fin M → ℂ) : AnalyticOnNhd ℂ (fun lam ↦ collocResolventPoly m lam v)
      {lam : ℂ | IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ)} :=
  fun _ hlam ↦ analyticAt_collocResolventPoly m hlam v

end Analyticity

end Papers.arxiv_2012_05364
