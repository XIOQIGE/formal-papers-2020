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

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_05364.Defs
public import Papers.arxiv_2012_05364.Discretization
public import Papers.arxiv_2012_05364.InterpolationAndPerturbation
public import Papers.arxiv_2012_05364.ResolventConvergence
public import Papers.arxiv_2012_05364.Stieltjes
public import Papers.arxiv_2012_05364.Volterra

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Papers.arxiv_2012_05364.ChebyshevAppendix
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Characteristic Roots and Pseudospectral Convergence (Section 4 & 4.2)

Formalizes Section 4 (lines 610–637) and Section 4.2 (lines 924–1085) of `arXiv:2012.05364`:
1. The discrete characteristic vector `charVec` (`K_M`, eq. (4.2)), the continuous
   characteristic function `charFn` (`χ`, eq. (4.4)), and the discrete characteristic function
   `discrCharFn` (`χ_M`, eq. (4.18)), together with their `nbvPairing` representations.
2. **Lemma 5 (eq. (4.18))**: characterization of exponential solutions `e^{λ t} y` of the
   discretized linear ODE via `discrCharFn m k λ = 0`.
3. **Theorem 6**: uniform factorial-rate convergence `χ_M → χ` on bounded
   subsets `B ⊂ ℂ` under `HasSublinearLebesgue`.
4. Entire analyticity and asymptotic non-vanishing (`χ(r) → 1` as `r → +∞`) of `charFn`, and
   analyticity of `discrCharFn` on the resolvent set `{λ | IsUnit (λ I - D_M)}`.
5. **Theorem 7**: convergence of characteristic roots with exact
   multiplicity and quantitative error bound via Rouché's theorem and the maximum modulus
   principle, plus the converse limit (`χ_M(λ_M) = 0`, `λ_M → λ` implies `χ(λ) = 0`).
6. Repaired Cauchy interpolation remainder bound for `η_λ = ψ_λ'` (eq. (4.25),
   `norm_sub_innerInterpOp_etaC_chebMesh_le`) and genuine-carrier counterexample
   (`erratum_bound_modulus_innerInterpOp`).

## Source correspondence

`arXiv:2012.05364`, Section 4 (lines 610–637) and Section 4.2 (lines 924–1085).

## Formalization notes

In eq. (4.25) (line 1082), Cauchy's remainder theorem for degree-`M - 1`
interpolation of `ψ_λ'` involves `‖(ψ_λ')^(M)‖_∞ ≤ |λ|^M max(e^{-τ Re λ}, 1)` rather than
`‖ψ_λ^(M)‖_∞` and `|λ|^(M - 1)` (witnessed by `erratum_bound_modulus_innerInterpOp` and
repaired by `norm_sub_innerInterpOp_etaC_chebMesh_le`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Polynomial Topology ENNReal NNReal

namespace Papers.arxiv_2012_05364

/-! ### Characteristic Vector `K_M` and Characteristic Functions `χ`, `χ_M` -/

section CharDefs

/-- Discrete characteristic row vector `K_M`:
`(K_M)_j = ⟨k, P_M e_j⟩ = ∫_{-τ}^0 k(-a) ℓ_{j+1}'(a) da`. -/
def charVec {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ) {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → 𝕜) (j : Fin M) : 𝕜 :=
  nbvPairing τ k (liftNBV m 𝕜 (Pi.single j 1))

/-- Definitional formula for `charVec`. -/
theorem charVec_def {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ) {𝕜 : Type*} [RCLike 𝕜]
    (k : ℝ → 𝕜) (j : Fin M) :
    charVec m k j = nbvPairing τ k (liftNBV m 𝕜 (Pi.single j 1)) := by rfl

/-- Integral representation `(K_M)_j = ∫_{-τ}^0 k(-a) ℓ_{j+1}'(a) da`. -/
theorem charVec_eq_integral {M : ℕ} {τ : ℝ} [hτ : Fact (0 < τ)] (m : CollocMesh M τ)
    {𝕜 : Type*} [RCLike 𝕜] (k : ℝ → 𝕜) (j : Fin M) :
    charVec m k j =
      ∫ a in (-τ)..0, k (-a) * algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval a) := by
  rw [charVec_def, nbvPairing_eq_integral_deriv k (isAC0_liftNBV m 𝕜 (Pi.single j 1)),
    intervalIntegral.integral_of_le (by linarith [hτ.out]),
    intervalIntegral.integral_of_le (by linarith [hτ.out])]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp)] with a ha_mem ha_ne
  have ha_Ioo : a ∈ Set.Ioo (-τ) 0 := ⟨ha_mem.1, lt_of_le_of_ne ha_mem.2 ha_ne⟩
  have hpoly : (fun θ : ℝ ↦ algebraMap ℝ 𝕜 ((augBasis m j.succ).eval θ)) =ᶠ[𝓝 a]
      (liftNBV m 𝕜 (Pi.single j (1 : 𝕜)) : ℝ → 𝕜) := by
    filter_upwards [Ioo_mem_nhds ha_Ioo.1 ha_Ioo.2] with θ hθ
    rw [liftNBV_apply_mem m 𝕜 (Pi.single j (1 : 𝕜)) (Set.Ioo_subset_Icc_self hθ)]
    simp [Pi.single_apply]
  have hd : HasDerivAt (fun θ : ℝ ↦ algebraMap ℝ 𝕜 ((augBasis m j.succ).eval θ))
      (algebraMap ℝ 𝕜 ((augBasis m j.succ).derivative.eval a)) a := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      ((augBasis m j.succ).hasDerivAt a).smul_const (1 : 𝕜)
  rw [(hd.congr_of_eventuallyEq hpoly.symm).deriv]

private theorem nbvPairing_sum_right {τ : ℝ} [Fact (0 < τ)] {𝕜 : Type*} [RCLike 𝕜]
    {k : ℝ → 𝕜} (hk_meas : StronglyMeasurable k) {C : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C) {ι : Type*} (s : Finset ι)
    (f : ι → NBVFun τ 𝕜) :
    nbvPairing τ k (∑ i ∈ s, f i) = ∑ i ∈ s, nbvPairing τ k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa [zero_smul] using nbvPairing_smul_right k (0 : 𝕜) (0 : NBVFun τ 𝕜)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, nbvPairing_add_right hk_meas hk_bound, ih]

/-- Pairing of `k` against `liftNBV m 𝕜 y` equals `∑ j, y j * charVec m k j`. -/
theorem sum_mul_charVec_eq_nbvPairing {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    {𝕜 : Type*} [RCLike 𝕜] {k : ℝ → 𝕜} (hk_meas : StronglyMeasurable k) {C : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C) (y : Fin M → 𝕜) :
    ∑ j : Fin M, y j * charVec m k j = nbvPairing τ k (liftNBV m 𝕜 y) := by
  have hy : y = ∑ j : Fin M, y j • Pi.single j (1 : 𝕜) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy, map_sum]
  simp_rw [map_smul, nbvPairing_sum_right hk_meas hk_bound, nbvPairing_smul_right, charVec_def]

/-- Continuous characteristic function `χ(λ) = 1 - ∫_0^τ k(a) e^{-λ a} da`. -/
def charFn (τ : ℝ) (k : ℝ → ℂ) (lam : ℂ) : ℂ :=
  1 - ∫ a in (0 : ℝ)..τ, k a * Complex.exp (-lam * (a : ℂ))

/-- Definitional formula for `charFn`. -/
theorem charFn_def (τ : ℝ) (k : ℝ → ℂ) (lam : ℂ) :
    charFn τ k lam = 1 - ∫ a in (0 : ℝ)..τ, k a * Complex.exp (-lam * (a : ℂ)) := by rfl

/-- Pointwise evaluation of `charFn`. -/
@[simp]
theorem charFn_apply (τ : ℝ) (k : ℝ → ℂ) (lam : ℂ) :
    charFn τ k lam = 1 - ∫ a in (0 : ℝ)..τ, k a * Complex.exp (-lam * (a : ℂ)) := by rfl

/-- NBV pairing identity `χ(λ) = 1 - ⟨k, ψ_λ⟩`. -/
theorem charFn_eq_one_sub_nbvPairing {τ : ℝ} [hτ : Fact (0 < τ)] (k : ℝ → ℂ) (lam : ℂ) :
    charFn τ k lam = 1 - nbvPairing τ k (psiLambda τ lam) := by
  rw [charFn_def, nbvPairing_eq_integral_deriv k (isAC0_psiLambda τ lam)]
  congr 1
  have hcongr : ∫ a in (-τ)..0, k (-a) * deriv (psiLambda τ lam) a =
      ∫ a in (-τ)..0, k (-a) * Complex.exp (lam * (a : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by linarith [hτ.out]),
      intervalIntegral.integral_of_le (by linarith [hτ.out])]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp)] with a ha_mem ha_ne
    have ha_Ioo : a ∈ Set.Ioo (-τ) 0 := ⟨ha_mem.1, lt_of_le_of_ne ha_mem.2 ha_ne⟩
    have hev : (fun θ : ℝ ↦ if lam = 0 then (θ : ℂ) else
        (Complex.exp (lam * (θ : ℂ)) - 1) / lam) =ᶠ[𝓝 a] (psiLambda τ lam : ℝ → ℂ) := by
      filter_upwards [Ioo_mem_nhds ha_Ioo.1 ha_Ioo.2] with θ hθ
      exact (psiLambda_apply_mem τ lam (Set.Ioo_subset_Icc_self hθ)).symm
    have hd : HasDerivAt (fun θ : ℝ ↦ if lam = 0 then (θ : ℂ) else
        (Complex.exp (lam * (θ : ℂ)) - 1) / lam) (Complex.exp (lam * (a : ℂ))) a := by
      split_ifs with hlam
      · subst hlam
        simpa [Complex.real_smul] using (hasDerivAt_id a).smul_const (1 : ℂ)
      · have h1 : HasDerivAt (fun θ : ℝ ↦ lam * (θ : ℂ)) lam a := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := a)).const_mul lam
        convert ((h1.cexp.sub_const 1).div_const lam) using 1
        field_simp [hlam]
    rw [(hd.congr_of_eventuallyEq hev.symm).deriv]
  rw [hcongr]
  have hneg := intervalIntegral.integral_comp_neg (a := -τ) (b := 0)
    (fun a : ℝ ↦ k a * Complex.exp (-lam * (a : ℂ)))
  simp only [neg_neg, neg_zero] at hneg
  rw [← hneg]
  refine intervalIntegral.integral_congr fun a _ ↦ ?_
  congr 2; simp only [Complex.ofReal_neg]; ring

/-- Discrete characteristic function `χ_M(λ) = 1 - K_M (λ I - D_M)⁻¹ (-1)`. -/
def discrCharFn {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ) (k : ℝ → ℂ)
    (lam : ℂ) : ℂ :=
  1 - ∑ j : Fin M, charVec m k j * collocResolventVec m lam (fun _ ↦ -1) j

/-- Definitional formula for `discrCharFn`. -/
theorem discrCharFn_def {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ) (k : ℝ → ℂ)
    (lam : ℂ) :
    discrCharFn m k lam =
      1 - ∑ j : Fin M, charVec m k j * collocResolventVec m lam (fun _ ↦ -1) j := by rfl

/-- Pointwise evaluation of `discrCharFn`. -/
@[simp]
theorem discrCharFn_apply {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ) (k : ℝ → ℂ)
    (lam : ℂ) :
    discrCharFn m k lam =
      1 - ∑ j : Fin M, charVec m k j * collocResolventVec m lam (fun _ ↦ -1) j := by rfl

/-- NBV pairing identity `χ_M(λ) = 1 - ⟨k, P_M (λ I - D_M)⁻¹ (-1)⟩`. -/
theorem discrCharFn_eq_one_sub_nbvPairing {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    {k : ℝ → ℂ} (hk_meas : StronglyMeasurable k) {C : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C) (lam : ℂ) :
    discrCharFn m k lam = 1 - nbvPairing τ k (collocResolventPoly m lam (fun _ ↦ -1)) := by
  rw [discrCharFn_def, collocResolventPoly_def,
    ← sum_mul_charVec_eq_nbvPairing m hk_meas hk_bound]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end CharDefs

/-! ### Lemma 5 (`\label{discr_CE}`) and Theorem 6 (`\label{th:conv_CE}`) -/

section Lemma5AndTheorem6

private theorem hasDerivAt_exp_smul {M : ℕ} (lam : ℂ) (y : Fin M → ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) • y)
      ((lam * Complex.exp (lam * (t : ℂ))) • y) t := by
  rw [hasDerivAt_pi]
  intro i
  have h1 : HasDerivAt (fun s : ℝ ↦ lam * (s : ℂ)) lam t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul lam
  convert (h1.cexp.mul_const (y i)) using 1
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- For `λ ∉ σ(D_M)`, the discretized linear ODE `x'(t) = D_M x(t) - (K_M x(t)) 1` admits a
nontrivial exponential solution `x(t) = e^{λ t} y` if and only if `χ_M(λ) = 0`. -/
theorem lemma5_discr_charEq {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    (k : ℝ → ℂ) {lam : ℂ} (hlam : lam ∉ spectrum ℂ (diffOp m ℂ)) :
    (∃ y : Fin M → ℂ, y ≠ 0 ∧
      (let x : ℝ → Fin M → ℂ := fun t ↦ Complex.exp (lam * (t : ℂ)) • y
      ∀ t : ℝ, HasDerivAt x
        (diffOp m ℂ (x t) - (∑ j : Fin M, charVec m k j * x t j) • (fun _ ↦ 1)) t)) ↔
      discrCharFn m k lam = 0 := by
  have hunit : IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ) := by
    simpa [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] using hlam
  let A : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ) := lam • 1 - diffOp m ℂ
  let invA : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ) := Ring.inverse A
  constructor
  · rintro ⟨y, hy_ne, hx⟩
    have heq := (hasDerivAt_exp_smul lam y 0).unique (hx 0)
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, one_smul] at heq
    let c : ℂ := ∑ j : Fin M, charVec m k j * y j
    have hAy : A y = c • (fun _ : Fin M ↦ (-1 : ℂ)) := by
      ext i
      have hi := congrFun heq i
      simp only [A, c, sub_apply, smul_apply, one_apply_eq_self, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, mul_one] at hi ⊢
      linear_combination hi
    have hc_ne : c ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hAy
      have hinv : (invA * A) y = invA 0 := congrArg invA hAy
      rw [Ring.inverse_mul_cancel A hunit, map_zero, one_apply_eq_self] at hinv
      exact hy_ne hinv
    have hy_eq : y = c • collocResolventVec m lam (fun _ ↦ -1) := by
      have hinv : (invA * A) y = invA (c • (fun _ : Fin M ↦ (-1 : ℂ))) := congrArg invA hAy
      rw [Ring.inverse_mul_cancel A hunit, one_apply_eq_self, map_smul] at hinv
      rwa [collocResolventVec_def]
    have hc_eq :
        c = c * ∑ j : Fin M, charVec m k j * collocResolventVec m lam (fun _ ↦ -1) j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hy_eq, Pi.smul_apply, smul_eq_mul]; ring
    rw [discrCharFn_def, sub_eq_zero]
    exact mul_left_cancel₀ hc_ne ((mul_one c).trans hc_eq)
  · intro hchi
    rw [discrCharFn_def, sub_eq_zero] at hchi
    let y : Fin M → ℂ := collocResolventVec m lam (fun _ ↦ -1)
    have hy_ne : y ≠ 0 := fun hy0 ↦ one_ne_zero (by rw [hchi]; simp [y, hy0])
    refine ⟨y, hy_ne, fun t ↦ ?_⟩
    have hAy : A y = fun _ ↦ -1 := by
      have hmul : (A * invA) (fun _ ↦ -1) = fun _ ↦ -1 := by
        rw [Ring.mul_inverse_cancel A hunit, one_apply_eq_self]
      simpa [y, collocResolventVec_def, invA] using hmul
    have hdy : diffOp m ℂ y - (fun _ : Fin M ↦ (1 : ℂ)) = lam • y := by
      ext i; have hi := congrFun hAy i
      simp only [A, sub_apply, smul_apply, one_apply_eq_self, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      linear_combination -hi
    have hsum_t : ∑ j : Fin M, charVec m k j * (Complex.exp (lam * (t : ℂ)) • y) j =
        Complex.exp (lam * (t : ℂ)) := by
      calc ∑ j : Fin M, charVec m k j * (Complex.exp (lam * (t : ℂ)) • y) j
          = Complex.exp (lam * (t : ℂ)) * ∑ j : Fin M, charVec m k j * y j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
        _ = Complex.exp (lam * (t : ℂ)) := by rw [← hchi, mul_one]
    have hgoal_eq : diffOp m ℂ (Complex.exp (lam * (t : ℂ)) • y) -
        (∑ j : Fin M, charVec m k j * (Complex.exp (lam * (t : ℂ)) • y) j) • (fun _ ↦ 1) =
        (lam * Complex.exp (lam * (t : ℂ))) • y := by
      rw [hsum_t, map_smul, ← smul_sub, hdy, smul_comm, smul_smul]
    rw [hgoal_eq]
    exact hasDerivAt_exp_smul lam y t

/-- Under `HasSublinearLebesgue`, on any bounded subset `B ⊂ ℂ`, `discrCharFn` is defined (i.e.
`λ ∉ σ(D_M)`) and converges uniformly to `charFn` at the factorial rate
`C₂(B) * (C₁(B) ^ M / M!) * C_k`. -/
theorem thm6_charFn_uniform_convergence {τ : ℝ} [hτ : Fact (0 < τ)] {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k)
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {B : Set ℂ} (hB : Bornology.IsBounded B) :
    let C₁ : ℝ := τ * sSup ((fun w : ℂ ↦ ‖w‖) '' closure B)
    let C₂ : ℝ := 2 * sSup ((fun w : ℂ ↦
      (1 + ‖w‖ * expInt τ w.re) * max (Real.exp (-τ * w.re)) 1) '' closure B)
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M → ∀ lam ∈ B,
      lam ∉ spectrum ℂ (diffOp (seq M hM) ℂ) ∧
      IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp (seq M hM) ℂ) ∧
      ‖charFn τ k lam - discrCharFn (seq M hM) k lam‖ ≤
        C₂ * (C₁ ^ M / (M.factorial : ℝ)) * C_k := by
  intro C₁ C₂
  obtain ⟨M₀, hM₀_pos, hlem4⟩ := lemma4_psiLambda_bound hseq hB
  have hCk_nn : 0 ≤ C_k := (norm_nonneg (k 0)).trans (hk_bound 0 ⟨le_rfl, hτ.out.le⟩)
  refine ⟨M₀, hM₀_pos, fun M hM hMM₀ lam hlam ↦ ?_⟩
  obtain ⟨hspec, hunit, hbd⟩ := hlem4 M hM hMM₀ lam hlam
  refine ⟨hspec, hunit, ?_⟩
  rw [charFn_eq_one_sub_nbvPairing k lam,
    discrCharFn_eq_one_sub_nbvPairing (seq M hM) hk_meas hk_bound lam,
    sub_sub_sub_cancel_left, norm_sub_rev, ← nbvPairing_sub_right hk_meas hk_bound]
  exact (norm_nbvPairing_le hk_bound _).trans
    ((mul_le_mul_of_nonneg_left hbd hCk_nn).trans_eq (by ring))

end Lemma5AndTheorem6

/-! ### Analyticity and Non-Vanishing of `χ` and `χ_M` -/

section AnalyticityAndNonvanishing

/-- `charFn τ k` is complex-differentiable on `ℂ`. -/
theorem differentiable_charFn {τ : ℝ} (hτ : 0 ≤ τ) {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k) :
    Differentiable ℂ (charFn τ k) := by
  intro lam₀
  have hCk_nn : 0 ≤ C_k := (norm_nonneg (k 0)).trans (hk_bound 0 ⟨le_rfl, hτ⟩)
  let F : ℂ → ℝ → ℂ := fun lam a ↦ k a * Complex.exp (-lam * (a : ℂ))
  let F' : ℂ → ℝ → ℂ := fun lam a ↦ -(a : ℂ) * k a * Complex.exp (-lam * (a : ℂ))
  let Bnd : ℝ := τ * C_k * Real.exp ((‖lam₀‖ + 1) * τ)
  have hexp_meas (lam : ℂ) :
      StronglyMeasurable (fun a : ℝ ↦ Complex.exp (-lam * (a : ℂ))) :=
    (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).stronglyMeasurable
  have hF_meas (lam : ℂ) : AEStronglyMeasurable (F lam) (volume.restrict (Set.uIoc 0 τ)) :=
    (hk_meas.mul (hexp_meas lam)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' lam₀) (volume.restrict (Set.uIoc 0 τ)) :=
    ((Complex.continuous_ofReal.neg.stronglyMeasurable.mul hk_meas).mul
      (hexp_meas lam₀)).aestronglyMeasurable
  have hre_le (lam : ℂ) {a : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ) :
      (-lam * (a : ℂ)).re ≤ ‖lam‖ * τ :=
    calc (-lam * (a : ℂ)).re = -lam.re * a := by simp
      _ ≤ |lam.re| * a := mul_le_mul_of_nonneg_right (neg_le_abs _) ha0
      _ ≤ ‖lam‖ * τ := mul_le_mul (Complex.abs_re_le_norm lam) haτ ha0 (norm_nonneg lam)
  have hF_int : IntervalIntegrable (F lam₀) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 τ)) := ⟨by simp [Real.volume_Ioc]⟩
    refine MeasureTheory.Integrable.of_bound (by simpa [Set.uIoc_of_le hτ] using hF_meas lam₀)
      (C_k * Real.exp (‖lam₀‖ * τ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha_Icc := Set.Ioc_subset_Icc_self ha
    simpa [F, Complex.norm_exp] using mul_le_mul (hk_bound a ha_Icc)
      (Real.exp_le_exp.mpr (hre_le lam₀ ha_Icc.1 ha_Icc.2)) (Real.exp_pos _).le hCk_nn
  have h_bound : ∀ᵐ a ∂volume, a ∈ Set.uIoc 0 τ → ∀ lam ∈ Metric.ball lam₀ 1,
      ‖F' lam a‖ ≤ Bnd := Filter.Eventually.of_forall fun a ha lam hlam ↦ by
    have ha_Icc : a ∈ Set.Icc 0 τ := Set.Ioc_subset_Icc_self (Set.uIoc_of_le hτ ▸ ha)
    have hlam_bd : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
      have hd : ‖lam - lam₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hlam
      linarith [norm_sub_norm_le lam lam₀]
    have hre : (-lam * (a : ℂ)).re ≤ (‖lam₀‖ + 1) * τ :=
      (hre_le lam ha_Icc.1 ha_Icc.2).trans (mul_le_mul_of_nonneg_right hlam_bd hτ)
    calc ‖F' lam a‖ = a * ‖k a‖ * Real.exp (-lam * (a : ℂ)).re := by
          simp [F', Complex.norm_exp, abs_of_nonneg ha_Icc.1]
      _ ≤ Bnd := mul_le_mul (mul_le_mul ha_Icc.2 (hk_bound a ha_Icc) (norm_nonneg _) hτ)
            (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (mul_nonneg hτ hCk_nn)
  have h_diff : ∀ᵐ a ∂volume, a ∈ Set.uIoc 0 τ → ∀ lam ∈ Metric.ball lam₀ 1,
      HasDerivAt (fun x ↦ F x a) (F' lam a) lam :=
    Filter.Eventually.of_forall fun a _ lam _ ↦ by
      have h1 : HasDerivAt (fun x : ℂ ↦ -x * (a : ℂ)) (-(a : ℂ)) lam := by
        simpa using ((hasDerivAt_id lam).neg).mul_const (a : ℂ)
      convert (h1.cexp.const_mul (k a)) using 1; simp [F']; ring
  have hint_der := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam₀ one_pos) (Filter.Eventually.of_forall hF_meas)
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  exact ((hasDerivAt_const lam₀ (1 : ℂ)).sub hint_der).differentiableAt

/-- `charFn τ k` is entire (analytic on `Set.univ`). -/
theorem analyticOnNhd_charFn {τ : ℝ} (hτ : 0 ≤ τ) {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k) :
    AnalyticOnNhd ℂ (charFn τ k) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_charFn hτ hk_meas hk_bound)

/-- Asymptotic limit `χ(r) → 1` as `r : ℝ → +∞`. -/
theorem tendsto_charFn_re_atTop {τ : ℝ} (hτ : 0 ≤ τ) {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k) :
    Tendsto (fun r : ℝ ↦ charFn τ k (r : ℂ)) atTop (𝓝 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 τ)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hmeas : ∀ᶠ r : ℝ in atTop,
      AEStronglyMeasurable (fun a ↦ k a * Complex.exp (-(r : ℂ) * (a : ℂ))) μ :=
    Filter.Eventually.of_forall fun r ↦
      (hk_meas.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).stronglyMeasurable).aestronglyMeasurable
  have hbound : ∀ᶠ r : ℝ in atTop, ∀ᵐ a ∂μ,
      ‖k a * Complex.exp (-(r : ℂ) * (a : ℂ))‖ ≤ C_k := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have ha_Icc := Set.Ioc_subset_Icc_self ha
    have hexp_le : ‖Complex.exp (-(r : ℂ) * (a : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]; simp; nlinarith [hr, ha_Icc.1]
    calc ‖k a * Complex.exp (-(r : ℂ) * (a : ℂ))‖
        = ‖k a‖ * ‖Complex.exp (-(r : ℂ) * (a : ℂ))‖ := norm_mul _ _
      _ ≤ C_k * 1 := mul_le_mul (hk_bound a ha_Icc) hexp_le (norm_nonneg _)
          ((norm_nonneg (k 0)).trans (hk_bound 0 ⟨le_rfl, hτ⟩))
      _ = C_k := mul_one _
  have hlim : ∀ᵐ a ∂μ,
      Tendsto (fun r : ℝ ↦ k a * Complex.exp (-(r : ℂ) * (a : ℂ))) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_eq : (fun r : ℝ ↦ ‖k a * Complex.exp (-(r : ℂ) * (a : ℂ))‖) =
        fun r : ℝ ↦ ‖k a‖ * Real.exp (-r * a) := by ext r; simp [Complex.norm_exp]
    rw [hnorm_eq]
    have hlin : Tendsto (fun r : ℝ ↦ -r * a) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const ha.1)).congr fun r ↦
        (neg_mul r a).symm
    simpa only [Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := ‖k a‖)).mul (Real.tendsto_exp_atBot.comp hlin)
  have hint_lim := tendsto_integral_filter_of_dominated_convergence
    (fun _ : ℝ ↦ C_k) hmeas hbound (integrable_const C_k) hlim
  simp only [integral_zero] at hint_lim
  have hint_eq : (fun r : ℝ ↦ charFn τ k (r : ℂ)) =
      fun r : ℝ ↦ 1 - ∫ a in Set.Ioc 0 τ, k a * Complex.exp (-(r : ℂ) * (a : ℂ)) := by
    ext r; rw [charFn_apply, intervalIntegral.integral_of_le hτ]
  rw [hint_eq]
  simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hint_lim

/-- `charFn τ k` does not vanish identically on `ℂ`. -/
theorem exists_charFn_ne_zero {τ : ℝ} (hτ : 0 ≤ τ) {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k) :
    ∃ w : ℂ, charFn τ k w ≠ 0 :=
  let ⟨r, hr⟩ := ((tendsto_charFn_re_atTop hτ hk_meas hk_bound).eventually_ne one_ne_zero).exists
  ⟨(r : ℂ), hr⟩

/-- `charFn τ k` has finite analytic vanishing order at every point of `ℂ`. -/
theorem charFn_analyticOrderAt_ne_top {τ : ℝ} (hτ : 0 ≤ τ) {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k) (lam : ℂ) :
    analyticOrderAt (charFn τ k) lam ≠ ⊤ := by
  obtain ⟨w, hw⟩ := exists_charFn_ne_zero hτ hk_meas hk_bound
  have han := analyticOnNhd_charFn hτ hk_meas hk_bound
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ w)
    (mem_univ lam) (by simp [(han w (mem_univ w)).analyticOrderAt_eq_zero.mpr hw])

/-- `discrCharFn m k` is analytic on the open resolvent set `{λ | IsUnit (λ I - D_M)}`. -/
theorem analyticOnNhd_discrCharFn {M : ℕ} {τ : ℝ} [Fact (0 < τ)] (m : CollocMesh M τ)
    (k : ℝ → ℂ) :
    AnalyticOnNhd ℂ (discrCharFn m k)
      {lam : ℂ | IsUnit (lam • (1 : (Fin M → ℂ) →L[ℂ] (Fin M → ℂ)) - diffOp m ℂ)} := by
  intro lam hlam
  have hvec := analyticAt_collocResolventVec m hlam (fun _ ↦ -1)
  refine analyticAt_const.sub (Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_)
  exact analyticAt_const.mul
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin M ↦ ℂ) j).analyticAt _).comp hvec)

end AnalyticityAndNonvanishing

/-! ### Theorem 7 (`\label{th:conv_lambda}`) and Converse Root Limit -/

section Theorem7

private theorem list_count_flatMap_replicate {α : Type*} [DecidableEq α] (ord : α → ℕ)
    {l : List α} (hl : l.Nodup) (z : α) :
    (l.flatMap (fun w ↦ List.replicate (ord w) w)).count z = if z ∈ l then ord z else 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
    by_cases hza : z = a
    · subst hza; simp [hl.1]
    · have haz : a ≠ z := Ne.symm hza; simp [hza, haz]

private theorem list_count_eq_sum_fin {α : Type*} [DecidableEq α] (L : List α) (z : α) :
    L.count z = ∑ j : Fin L.length, if L[j.1] = z then 1 else 0 := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.count_cons]; simp only [List.length_cons]; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih,
      beq_iff_eq]
    rw [add_comm]; congr 1

private theorem exists_fin_roots_of_finset_sum {S : Finset ℂ} {ord : ℂ → ℕ} {ν : ℕ}
    (hsum : ∑ z ∈ S, ord z = ν) (hpos : ∀ z ∈ S, 0 < ord z) :
    ∃ roots : Fin ν → ℂ, (∀ j : Fin ν, roots j ∈ S) ∧
      (∀ z, (Finset.univ.filter fun j ↦ roots j = z).card = if z ∈ S then ord z else 0) ∧
      (∀ z, z ∈ S ↔ z ∈ Set.range roots) := by
  classical
  let L : List ℂ := S.toList.flatMap (fun z ↦ List.replicate (ord z) z)
  have hlen : L.length = ν := by
    dsimp [L]; rw [List.length_flatMap]
    have hmap : (S.toList.map (fun z ↦ (List.replicate (ord z) z).length)).sum =
        (S.toList.map ord).sum := by
      congr 1; exact List.map_congr_left fun z _ ↦ List.length_replicate
    rw [hmap, ← hsum]; simp
  let roots : Fin ν → ℂ := fun j ↦ L[j.1]'(by rw [hlen]; exact j.2)
  have hcard :
      ∀ z, (Finset.univ.filter fun j ↦ roots j = z).card = if z ∈ S then ord z else 0 := by
    intro z; rw [Finset.card_filter]
    have heq : (∑ j : Fin ν, if roots j = z then 1 else 0) =
        ∑ j : Fin L.length, if L[j.1] = z then 1 else 0 :=
      Fintype.sum_equiv (finCongr hlen.symm)
        (fun j ↦ if roots j = z then 1 else 0) (fun j ↦ if L[j.1] = z then 1 else 0)
        fun _ ↦ rfl
    rw [heq, ← list_count_eq_sum_fin L z]
    simpa [Finset.mem_toList] using list_count_flatMap_replicate ord S.nodup_toList z
  have hmem : ∀ j : Fin ν, roots j ∈ S := fun j ↦ by
    have hjL := List.getElem_mem (by rw [hlen]; exact j.2 : j.1 < L.length)
    dsimp [L] at hjL; rw [List.mem_flatMap] at hjL
    obtain ⟨w, hwS, hw_rep⟩ := hjL
    dsimp [roots, L]; rw [(List.mem_replicate.mp hw_rep).2]
    exact Finset.mem_toList.mp hwS
  have hrange : ∀ z, z ∈ S ↔ z ∈ Set.range roots := fun z ↦
    ⟨fun hz ↦ by
      have hpos_c : 0 < (Finset.univ.filter fun j ↦ roots j = z).card := by
        rw [hcard z, ite_eq_left_iff.mpr fun h ↦ (h hz).elim]; exact hpos z hz
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_c
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩, fun ⟨j, hj⟩ ↦ hj ▸ hmem j⟩
  exact ⟨roots, hmem, hcard, hrange⟩

private theorem charFn_lower_bound_near {τ : ℝ} (hτ : 0 ≤ τ) {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k)
    {lam₀ : ℂ} (hzero : charFn τ k lam₀ = 0) {r : ℝ} (hr : 0 < r) :
    let ν := analyticOrderNatAt (charFn τ k) lam₀
    0 < ν ∧ iteratedDeriv ν (charFn τ k) lam₀ ≠ 0 ∧
      ∃ r₁ ∈ Set.Ioo 0 r, ∀ z ∈ Metric.closedBall lam₀ r₁ \ {lam₀},
        (1 / 2) * (‖iteratedDeriv ν (charFn τ k) lam₀‖ / (ν.factorial : ℝ)) *
          ‖z - lam₀‖ ^ ν < ‖charFn τ k z‖ := by
  intro ν
  have han_at : AnalyticAt ℂ (charFn τ k) lam₀ :=
    analyticOnNhd_charFn hτ hk_meas hk_bound lam₀ (mem_univ lam₀)
  have hne_top : analyticOrderAt (charFn τ k) lam₀ ≠ ⊤ :=
    charFn_analyticOrderAt_ne_top hτ hk_meas hk_bound lam₀
  have hord_eq : analyticOrderAt (charFn τ k) lam₀ = (ν : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hne_top).symm
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero fun h0 ↦
    han_at.analyticOrderAt_ne_zero.mpr hzero (by rw [hord_eq, h0, Nat.cast_zero])
  obtain ⟨hvanish, hderiv_ne⟩ :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han_at).mp hord_eq
  have han_shift : AnalyticAt ℂ (fun w : ℂ ↦ charFn τ k (lam₀ + w)) 0 :=
    han_at.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero lam₀)
  obtain ⟨F, hF_an, hF_ev⟩ := han_shift.exists_eventuallyEq_sum_add_pow_mul (ν + 1)
  have hF_fac : ∀ᶠ w in 𝓝 (0 : ℂ), charFn τ k (lam₀ + w) =
      w ^ ν * (iteratedDeriv ν (charFn τ k) lam₀ / (ν.factorial : ℂ) + w * F w) := by
    filter_upwards [hF_ev] with w hw
    have hshift (i : ℕ) : iteratedDeriv i (fun u ↦ charFn τ k (lam₀ + u)) 0 =
        iteratedDeriv i (charFn τ k) lam₀ := by
      simpa using congrFun (iteratedDeriv_comp_const_add i (charFn τ k) lam₀) 0
    have hsum : ∑ i ∈ Finset.range (ν + 1),
        (w ^ i / (i.factorial : ℂ)) • iteratedDeriv i (fun u ↦ charFn τ k (lam₀ + u)) 0 =
        (w ^ ν / (ν.factorial : ℂ)) * iteratedDeriv ν (charFn τ k) lam₀ := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ ?_), zero_add]
      · rw [hshift ν, smul_eq_mul]
      · rw [hshift i, hvanish i (Finset.mem_range.mp hi), smul_zero]
    rw [hw, hsum, smul_eq_mul]; ring
  let g : ℂ → ℂ := fun z ↦
    iteratedDeriv ν (charFn τ k) lam₀ / (ν.factorial : ℂ) + (z - lam₀) * F (z - lam₀)
  have hg_cont : ContinuousAt g lam₀ := continuousAt_const.add
    ((continuousAt_id.sub continuousAt_const).mul
      (hF_an.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self lam₀)))
  let c₀ : ℝ := (1 / 2) * (‖iteratedDeriv ν (charFn τ k) lam₀‖ / (ν.factorial : ℝ))
  have hc₀_pos : 0 < c₀ := by
    have : 0 < ‖iteratedDeriv ν (charFn τ k) lam₀‖ := norm_pos_iff.mpr hderiv_ne; positivity
  have hg_lam₀ : ‖g lam₀‖ = 2 * c₀ := by
    rw [show g lam₀ = iteratedDeriv ν (charFn τ k) lam₀ / (ν.factorial : ℂ) by simp [g],
      norm_div, Complex.norm_natCast]
    dsimp [c₀]; ring
  have hgt_ev : ∀ᶠ z in 𝓝 lam₀, c₀ < ‖g z‖ :=
    hg_cont.norm.eventually (lt_mem_nhds (by change c₀ < ‖g lam₀‖; rw [hg_lam₀]; linarith))
  have hfac_ev : ∀ᶠ z in 𝓝 lam₀, charFn τ k z = (z - lam₀) ^ ν * g z := by
    have htend : Tendsto (fun z : ℂ ↦ z - lam₀) (𝓝 lam₀) (𝓝 0) :=
      (continuousAt_id.sub continuousAt_const).tendsto.trans_eq (by simp)
    filter_upwards [htend.eventually hF_fac] with z hz; simpa [g, add_sub_cancel] using hz
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (hfac_ev.and hgt_ev)
  let r₁ : ℝ := min (r / 2) (δ / 2)
  refine ⟨hν_pos, hderiv_ne, r₁, ⟨lt_min (half_pos hr) (half_pos hδ_pos),
    (min_le_left _ _).trans_lt (half_lt_self hr)⟩, fun z ⟨hz_cb, hz_ne⟩ ↦ ?_⟩
  obtain ⟨hz_fac, hz_gt⟩ := hδ z
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ_pos)) hz_cb)
  have hpow_pos : 0 < ‖z - lam₀‖ ^ ν := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne)) ν
  rw [hz_fac, norm_mul, norm_pow]
  calc c₀ * ‖z - lam₀‖ ^ ν = ‖z - lam₀‖ ^ ν * c₀ := mul_comm _ _
    _ < ‖z - lam₀‖ ^ ν * ‖g z‖ := mul_lt_mul_of_pos_left hz_gt hpow_pos

private theorem tendsto_factorial_err (C₂ C₁ C_k : ℝ) :
    Tendsto (fun M : ℕ ↦ C₂ * (C₁ ^ M / (M.factorial : ℝ)) * C_k) atTop (𝓝 0) := by
  simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := C₂)).mul
    (Real.summable_pow_div_factorial C₁).tendsto_atTop_zero).mul (tendsto_const_nhds (x := C_k))

/-- For any root `λ₀` of `charFn τ k` of multiplicity `ν = analyticOrderNatAt (charFn τ k) λ₀`
isolated in `Metric.ball λ₀ r` (`r > 0`), under `HasSublinearLebesgue`, there exist `0 < r₁ < r`,
`M₀ > 0`, and `ν` roots `roots M hM : Fin ν → ℂ` of `discrCharFn (seq M hM) k` in
`Metric.ball λ₀ r₁` (counting multiplicity exactly) satisfying the quantitative convergence bound
and converging to `λ₀` as `M → ∞`. -/
theorem thm7_charRoots_convergence {τ : ℝ} [hτ : Fact (0 < τ)] {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k)
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {lam₀ : ℂ} (hzero : charFn τ k lam₀ = 0) {r : ℝ} (hr : 0 < r)
    (hiso : ∀ z ∈ Metric.ball lam₀ r, charFn τ k z = 0 → z = lam₀) :
    let ν := analyticOrderNatAt (charFn τ k) lam₀
    0 < ν ∧ iteratedDeriv ν (charFn τ k) lam₀ ≠ 0 ∧
      ∃ r₁ ∈ Set.Ioo 0 r, ∃ M₀ : ℕ, 0 < M₀ ∧
        ∃ roots : ∀ M, 0 < M → Fin ν → ℂ,
          (∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M →
            (∀ j : Fin ν, roots M hM j ∈ Metric.ball lam₀ r₁ ∧
              discrCharFn (seq M hM) k (roots M hM j) = 0 ∧
              ‖lam₀ - roots M hM j‖ ≤
                ((2 * (ν.factorial : ℝ) / ‖iteratedDeriv ν (charFn τ k) lam₀‖) *
                  sSup ((fun w ↦ ‖charFn τ k w - discrCharFn (seq M hM) k w‖) ''
                    (Metric.ball lam₀ r \ {lam₀}))) ^ ((1 : ℝ) / (ν : ℝ))) ∧
            (∀ z ∈ Metric.ball lam₀ r₁,
              (Finset.univ.filter fun j ↦ roots M hM j = z).card =
                analyticOrderNatAt (discrCharFn (seq M hM) k) z) ∧
            (∀ z ∈ Metric.ball lam₀ r₁,
              discrCharFn (seq M hM) k z = 0 ↔ z ∈ Set.range (roots M hM))) ∧
          Tendsto (fun M ↦ if hM : 0 < M then ⨆ j : Fin ν, ‖lam₀ - roots M hM j‖ else 0)
            atTop (𝓝 0) := by
  intro ν
  obtain ⟨hν_pos, hderiv_ne, r₁, ⟨hr₁_pos, hr₁_lt⟩, hlower⟩ :=
    charFn_lower_bound_near hτ.out.le hk_meas hk_bound hzero hr
  let fac : ℝ := 2 * (ν.factorial : ℝ) / ‖iteratedDeriv ν (charFn τ k) lam₀‖
  let c₀ : ℝ := (1 / 2) * (‖iteratedDeriv ν (charFn τ k) lam₀‖ / (ν.factorial : ℝ))
  have hc₀_pos : 0 < c₀ := by
    have : 0 < ‖iteratedDeriv ν (charFn τ k) lam₀‖ := norm_pos_iff.mpr hderiv_ne; positivity
  have hc₀_inv : 1 / c₀ = fac := by dsimp [c₀, fac]; field_simp
  let B : Set ℂ := Metric.ball lam₀ r
  let C₁ : ℝ := τ * sSup ((fun w : ℂ ↦ ‖w‖) '' closure B)
  let C₂ : ℝ := 2 * sSup ((fun w : ℂ ↦
    (1 + ‖w‖ * expInt τ w.re) * max (Real.exp (-τ * w.re)) 1) '' closure B)
  obtain ⟨M₆, hM₆_pos, hthm6⟩ := thm6_charFn_uniform_convergence hk_meas hk_bound hseq
    (Metric.isBounded_ball : Bornology.IsBounded B)
  have htend_err := tendsto_factorial_err C₂ C₁ C_k
  obtain ⟨M₇, hM₇⟩ := (Metric.tendsto_atTop.mp htend_err) (c₀ * r₁ ^ ν) (by positivity)
  let M₀ : ℕ := max M₆ M₇
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le hM₆_pos (le_max_left _ _)
  have han_chi : AnalyticOnNhd ℂ (charFn τ k) Set.univ :=
    analyticOnNhd_charFn hτ.out.le hk_meas hk_bound
  have hdiff_chi : DiffContOnCl ℂ (charFn τ k) (Metric.ball lam₀ r₁) :=
    (differentiable_charFn hτ.out.le hk_meas hk_bound).diffContOnCl
  have hB_ne : (B \ {lam₀}).Nonempty := ⟨lam₀ + ((r / 2 : ℝ) : ℂ), by
    simp only [B, Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]; exact half_lt_self hr, by simp [hr.ne']⟩
  let P (M : ℕ) (hM : 0 < M) (rts : Fin ν → ℂ) : Prop :=
    (∀ j : Fin ν, rts j ∈ Metric.ball lam₀ r₁ ∧ discrCharFn (seq M hM) k (rts j) = 0 ∧
      ‖lam₀ - rts j‖ ≤ (fac * sSup ((fun w ↦ ‖charFn τ k w - discrCharFn (seq M hM) k w‖) ''
        (Metric.ball lam₀ r \ {lam₀}))) ^ ((1 : ℝ) / (ν : ℝ))) ∧
    (∀ z ∈ Metric.ball lam₀ r₁, (Finset.univ.filter fun j ↦ rts j = z).card =
      analyticOrderNatAt (discrCharFn (seq M hM) k) z) ∧
    (∀ z ∈ Metric.ball lam₀ r₁, discrCharFn (seq M hM) k z = 0 ↔ z ∈ Set.range rts)
  have hex_M : ∀ M (hM : 0 < M), M₀ ≤ M → ∃ rts : Fin ν → ℂ, P M hM rts := by
    intro M hM hMM₀
    have hMM₆ : M₆ ≤ M := (le_max_left _ _).trans hMM₀
    have hMM₇ : M₇ ≤ M := (le_max_right _ _).trans hMM₀
    let errM : ℝ := C₂ * (C₁ ^ M / (M.factorial : ℝ)) * C_k
    have herrM_bd : ∀ w ∈ B, ‖charFn τ k w - discrCharFn (seq M hM) k w‖ ≤ errM :=
      fun w hw ↦ (hthm6 M hM hMM₆ w hw).2.2
    have herrM_lt : errM < c₀ * r₁ ^ ν :=
      (le_abs_self errM).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hM₇ M hMM₇)
    have han_chiM_B : AnalyticOnNhd ℂ (discrCharFn (seq M hM) k) B :=
      (analyticOnNhd_discrCharFn (seq M hM) k).mono fun w hw ↦ (hthm6 M hM hMM₆ w hw).2.1
    have hcb_sub_B : Metric.closedBall lam₀ r₁ ⊆ B := Metric.closedBall_subset_ball hr₁_lt
    have hdiff_chiM : DiffContOnCl ℂ (discrCharFn (seq M hM) k) (Metric.ball lam₀ r₁) :=
      let han_cb := han_chiM_B.mono hcb_sub_B
      ⟨han_cb.differentiableOn.mono Metric.ball_subset_closedBall,
        han_cb.continuousOn.mono (by rw [closure_ball lam₀ hr₁_pos.ne'])⟩
    let diffNorm (w : ℂ) : ℝ := ‖charFn τ k w - discrCharFn (seq M hM) k w‖
    let S_sph : Set ℝ := diffNorm '' Metric.sphere lam₀ r₁
    have hsph_sub_B : Metric.sphere lam₀ r₁ ⊆ B \ {lam₀} := fun w hw ↦
      ⟨hcb_sub_B (Metric.sphere_subset_closedBall hw), fun heq ↦ hr₁_pos.ne'
        (by rw [Metric.mem_sphere, heq, dist_self] at hw; exact hw.symm)⟩
    have hS_sph_ne : S_sph.Nonempty := ⟨_, ⟨lam₀ + (r₁ : ℂ), by
      rw [Metric.mem_sphere, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr₁_pos], rfl⟩⟩
    have hS_B_bdd : BddAbove (diffNorm '' (B \ {lam₀})) :=
      ⟨errM, by rintro _ ⟨w, hw, rfl⟩; exact herrM_bd w hw.1⟩
    have hS_sph_bdd : BddAbove S_sph :=
      ⟨errM, by rintro _ ⟨w, hw, rfl⟩; exact herrM_bd w (hsph_sub_B hw).1⟩
    let epsMax : ℝ := sSup S_sph
    let epsB : ℝ := sSup (diffNorm '' (B \ {lam₀}))
    have hepsMax_nn : 0 ≤ epsMax :=
      let ⟨_, ⟨w, hw, rfl⟩⟩ := hS_sph_ne
      (norm_nonneg _).trans (le_csSup hS_sph_bdd ⟨w, hw, rfl⟩)
    have hepsMax_le_epsB : epsMax ≤ epsB :=
      csSup_le_csSup hS_B_bdd hS_sph_ne (Set.image_mono hsph_sub_B)
    have hepsB_nn : 0 ≤ epsB := hepsMax_nn.trans hepsMax_le_epsB
    have hepsMax_lt : epsMax < c₀ * r₁ ^ ν := (csSup_le hS_sph_ne (by
      rintro _ ⟨w, hw, rfl⟩; exact herrM_bd w (hsph_sub_B hw).1)).trans_lt herrM_lt
    have hmax_mod : ∀ z ∈ Metric.closedBall lam₀ r₁,
        ‖charFn τ k z - discrCharFn (seq M hM) k z‖ ≤ epsMax := fun z hz ↦
      Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        (hdiff_chi.sub hdiff_chiM) (fun w hw ↦ by
          rw [frontier_ball lam₀ hr₁_pos.ne'] at hw; exact le_csSup hS_sph_bdd ⟨w, hw, rfl⟩)
        (by rwa [closure_ball lam₀ hr₁_pos.ne'])
    by_cases heps0 : epsMax = 0
    · have heq_cb :
          Set.EqOn (charFn τ k) (discrCharFn (seq M hM) k) (Metric.closedBall lam₀ r₁) :=
        fun z hz ↦ sub_eq_zero.mp (norm_le_zero_iff.mp ((hmax_mod z hz).trans_eq heps0))
      have hev_ball : ∀ z ∈ Metric.ball lam₀ r₁,
          charFn τ k =ᶠ[𝓝 z] discrCharFn (seq M hM) k := fun z hz ↦
        eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hz)
          fun w hw ↦ heq_cb (Metric.ball_subset_closedBall hw)
      refine ⟨fun _ ↦ lam₀, fun j ↦ ⟨Metric.mem_ball_self hr₁_pos, ?_, ?_⟩, fun z hz ↦ ?_,
          fun z hz ↦ ?_⟩
      · rw [← heq_cb (Metric.mem_closedBall_self hr₁_pos.le)]; exact hzero
      · rw [sub_self, norm_zero]
        exact Real.rpow_nonneg (mul_nonneg (by positivity) hepsB_nn) _
      · rw [← TauCeti.analyticOrderNatAt_congr (hev_ball z hz)]
        by_cases hz0 : z = lam₀
        · subst hz0; simp [ν]
        · have hnz := fun hc ↦ hz0 (hiso z (Metric.ball_subset_ball hr₁_lt.le hz) hc)
          have hord0 : analyticOrderNatAt (charFn τ k) z = 0 := by
            simp [analyticOrderNatAt, (han_chi z (mem_univ z)).analyticOrderAt_eq_zero.mpr hnz]
          rw [hord0]
          exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun _ _ ↦ Ne.symm hz0)
      · rw [← heq_cb (Metric.ball_subset_closedBall hz)]
        exact ⟨fun hc ↦ ⟨⟨0, hν_pos⟩, (hiso z (Metric.ball_subset_ball hr₁_lt.le hz) hc).symm⟩,
          fun ⟨_, h⟩ ↦ h ▸ hzero⟩
    · have heps_pos : 0 < epsMax := lt_of_le_of_ne hepsMax_nn (Ne.symm heps0)
      let rStar : ℝ := (epsMax / c₀) ^ ((1 : ℝ) / (ν : ℝ))
      have hrStar_pos : 0 < rStar := Real.rpow_pos_of_pos (div_pos heps_pos hc₀_pos) _
      have hrStar_pow : rStar ^ ν = epsMax / c₀ := by
        dsimp [rStar]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos heps_pos hc₀_pos).le,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hν_pos.ne'), Real.rpow_one]
      have hrStar_lt_r₁ : rStar < r₁ := lt_of_pow_lt_pow_left₀ ν hr₁_pos.le
        (by rw [hrStar_pow, div_lt_iff₀ hc₀_pos, mul_comm]; exact hepsMax_lt)
      have hcb_star_sub_r₁ : Metric.closedBall lam₀ rStar ⊆ Metric.closedBall lam₀ r₁ :=
        Metric.closedBall_subset_closedBall hrStar_lt_r₁.le
      have hrouche_sph : ∀ z ∈ Metric.sphere lam₀ rStar,
          ‖charFn τ k z - discrCharFn (seq M hM) k z‖ < ‖charFn τ k z‖ := fun z hz ↦ by
        have hz_dist : ‖z - lam₀‖ = rStar := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
        have hz_ne : z ≠ lam₀ := fun heq ↦ hrStar_pos.ne'
          (by rw [heq, sub_self, norm_zero] at hz_dist; exact hz_dist.symm)
        have hz_cb₁ := hcb_star_sub_r₁ (Metric.sphere_subset_closedBall hz)
        calc ‖charFn τ k z - discrCharFn (seq M hM) k z‖ ≤ epsMax := hmax_mod z hz_cb₁
          _ = c₀ * rStar ^ ν := by rw [hrStar_pow, mul_div_cancel₀ _ hc₀_pos.ne']
          _ = c₀ * ‖z - lam₀‖ ^ ν := by rw [hz_dist]
          _ < ‖charFn τ k z‖ := hlower z ⟨hz_cb₁, hz_ne⟩
      have hhan_chi_cb := han_chi.mono (Set.subset_univ (Metric.closedBall lam₀ rStar))
      have hhan_chiM_cb := han_chiM_B.mono (hcb_star_sub_r₁.trans hcb_sub_B)
      have hcount_eq := TauCeti.rouche hhan_chi_cb hhan_chiM_cb hrouche_sph
      have hpt_sph : lam₀ + (rStar : ℂ) ∈ Metric.sphere lam₀ rStar := by
        rw [Metric.mem_sphere, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hrStar_pos]
      have hpt_mem := Metric.sphere_subset_closedBall hpt_sph
      have hpt_chi_ne : charFn τ k (lam₀ + (rStar : ℂ)) ≠ 0 := fun hc ↦ hrStar_pos.ne'
        (Complex.ofReal_eq_zero.mp (add_eq_left.mp
          (hiso _ (hcb_sub_B (hcb_star_sub_r₁ hpt_mem)) hc)))
      have hpt_chiM_ne : discrCharFn (seq M hM) k (lam₀ + (rStar : ℂ)) ≠ 0 := fun hc ↦ by
        have hr := hrouche_sph _ hpt_sph; rw [hc, sub_zero] at hr; exact lt_irrefl _ hr
      obtain ⟨S₀, hS₀_mem, hS₀_sum⟩ :=
        hhan_chi_cb.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hpt_mem hpt_chi_ne
      have hS₀_eq : S₀ = {lam₀} := by
        ext z; rw [hS₀_mem, Finset.mem_singleton]
        exact ⟨fun ⟨hzb, hc⟩ ↦
            hiso z (Metric.ball_subset_ball (hrStar_lt_r₁.trans hr₁_lt).le hzb) hc,
          fun h ↦ by subst h; exact ⟨Metric.mem_ball_self hrStar_pos, hzero⟩⟩
      obtain ⟨S, hS_mem, hS_sum⟩ :=
        hhan_chiM_cb.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum hpt_mem hpt_chiM_ne
      have hS_tot : ∑ z ∈ S, analyticOrderNatAt (discrCharFn (seq M hM) k) z = ν := by
        rw [← hS_sum, ← hcount_eq, hS₀_sum, hS₀_eq, Finset.sum_singleton]
      have hS_pos : ∀ z ∈ S, 0 < analyticOrderNatAt (discrCharFn (seq M hM) k) z := fun z hz ↦ by
        obtain ⟨hzb, hc⟩ := (hS_mem z).mp hz
        have hne_top := hhan_chiM_cb.analyticOrderAt_ne_top_of_isPreconnected
          (convex_closedBall lam₀ rStar).isPreconnected hpt_mem
          (Metric.ball_subset_closedBall hzb)
          (by simp [(hhan_chiM_cb _ hpt_mem).analyticOrderAt_eq_zero.mpr hpt_chiM_ne])
        have hne_zero :=
          (hhan_chiM_cb z (Metric.ball_subset_closedBall hzb)).analyticOrderAt_ne_zero.mpr hc
        exact Nat.pos_of_ne_zero fun h0 ↦ hne_zero
          (by rw [← Nat.cast_analyticOrderNatAt hne_top, h0, Nat.cast_zero])
      have hzero_ball₁ : ∀ z ∈ Metric.ball lam₀ r₁,
          discrCharFn (seq M hM) k z = 0 → z ∈ Metric.ball lam₀ rStar := fun z hz₁ hc ↦ by
        by_cases hzl : z = lam₀
        · subst hzl; exact Metric.mem_ball_self hrStar_pos
        · have hz_cb₁ := Metric.ball_subset_closedBall hz₁
          have hlt_pow : c₀ * ‖z - lam₀‖ ^ ν < c₀ * rStar ^ ν :=
            calc c₀ * ‖z - lam₀‖ ^ ν < ‖charFn τ k z‖ := hlower z ⟨hz_cb₁, hzl⟩
              _ = ‖charFn τ k z - discrCharFn (seq M hM) k z‖ := by rw [hc, sub_zero]
              _ ≤ epsMax := hmax_mod z hz_cb₁
              _ = c₀ * rStar ^ ν := by rw [hrStar_pow, mul_div_cancel₀ _ hc₀_pos.ne']
          simpa [Metric.mem_ball, dist_eq_norm] using
            lt_of_pow_lt_pow_left₀ ν hrStar_pos.le (lt_of_mul_lt_mul_left hlt_pow hc₀_pos.le)
      have hS_ball₁ : ∀ z, z ∈ S ↔ z ∈ Metric.ball lam₀ r₁ ∧ discrCharFn (seq M hM) k z = 0 :=
        fun z ↦ (hS_mem z).trans (by
          constructor <;> rintro ⟨h1, h2⟩
          · exact ⟨Metric.ball_subset_ball hrStar_lt_r₁.le h1, h2⟩
          · exact ⟨hzero_ball₁ z h1 h2, h2⟩)
      obtain ⟨rts, hrts_mem, hrts_card, hrts_range⟩ :=
        exists_fin_roots_of_finset_sum hS_tot hS_pos
      refine ⟨rts, fun j ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · obtain ⟨hz_ball, hc⟩ := (hS_ball₁ (rts j)).mp (hrts_mem j)
        obtain ⟨hz_star, _⟩ := (hS_mem (rts j)).mp (hrts_mem j)
        have hdist_le : ‖lam₀ - rts j‖ ≤ rStar := by
          rw [norm_sub_rev, ← dist_eq_norm]; exact (Metric.mem_ball.mp hz_star).le
        have hrStar_le : rStar ≤ (fac * epsB) ^ ((1 : ℝ) / (ν : ℝ)) := by
          dsimp [rStar]; rw [← hc₀_inv, one_div_mul_eq_div]
          exact Real.rpow_le_rpow (div_nonneg hepsMax_nn hc₀_pos.le)
            (div_le_div_of_nonneg_right hepsMax_le_epsB hc₀_pos.le) (by positivity)
        exact ⟨hz_ball, hc, hdist_le.trans hrStar_le⟩
      · rw [hrts_card z]
        split_ifs with hzS
        · rfl
        · have hc : discrCharFn (seq M hM) k z ≠ 0 :=
            fun h0 ↦ hzS ((hS_ball₁ z).mpr ⟨hz, h0⟩)
          have hnz := (han_chiM_B z
            (hcb_sub_B (Metric.ball_subset_closedBall hz))).analyticOrderAt_eq_zero.mpr hc
          simp [analyticOrderNatAt, hnz]
      · rw [← hrts_range z, hS_ball₁ z]; exact ⟨fun hc ↦ ⟨hz, hc⟩, And.right⟩
  let roots : ∀ M, 0 < M → Fin ν → ℂ :=
    fun M hM ↦ if h : M₀ ≤ M then (hex_M M hM h).choose else fun _ ↦ lam₀
  have hroots : ∀ (M : ℕ) (hM : 0 < M), M₀ ≤ M → P M hM (roots M hM) :=
    fun M hM h ↦ by simp only [roots, h, ↓reduceDIte]; exact (hex_M M hM h).choose_spec
  refine ⟨hν_pos, hderiv_ne, r₁, ⟨hr₁_pos, hr₁_lt⟩, M₀, hM₀_pos, roots, hroots, ?_⟩
  have hfac_nn : 0 ≤ fac := by positivity
  have hsup_tend : Tendsto (fun M : ℕ ↦
      (fac * (C₂ * (C₁ ^ M / (M.factorial : ℝ)) * C_k)) ^ ((1 : ℝ) / (ν : ℝ)))
      atTop (𝓝 0) := by
    have hcont :=
      (Real.continuousAt_rpow_const 0 ((1 : ℝ) / (ν : ℝ)) (.inr (by positivity))).tendsto
    have hcomp := hcont.comp (by
      simpa only [mul_zero] using (tendsto_const_nhds (x := fac)).mul htend_err)
    rw [Real.zero_rpow (by positivity)] at hcomp
    exact hcomp
  have : Nonempty (Fin ν) := ⟨⟨0, hν_pos⟩⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsup_tend ?_ ?_
  · filter_upwards with M
    split_ifs with hM
    · exact (norm_nonneg _).trans (le_ciSup
        (f := fun j : Fin ν ↦ ‖lam₀ - roots M hM j‖) (Finite.bddAbove_range _) ⟨0, hν_pos⟩)
    · exact le_rfl
  · filter_upwards [eventually_ge_atTop M₀] with M hM
    have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos hM
    have hM₆ : M₆ ≤ M := (le_max_left M₆ M₇).trans hM
    simp only [hM_pos, ↓reduceDIte]
    let S_M : Set ℝ :=
      (fun w ↦ ‖charFn τ k w - discrCharFn (seq M hM_pos) k w‖) '' (B \ {lam₀})
    have hS_M_bd : ∀ y ∈ S_M, y ≤ C₂ * (C₁ ^ M / (M.factorial : ℝ)) * C_k := by
      rintro _ ⟨w, hw, rfl⟩; exact (hthm6 M hM_pos hM₆ w hw.1).2.2
    have hS_M_ne : S_M.Nonempty := let ⟨w, hw⟩ := hB_ne; ⟨_, ⟨w, hw, rfl⟩⟩
    have hS_M_nn : 0 ≤ sSup S_M :=
      let ⟨w, hw⟩ := hB_ne; (norm_nonneg _).trans (le_csSup ⟨_, hS_M_bd⟩ ⟨w, hw, rfl⟩)
    refine ciSup_le fun j ↦ ((hroots M hM_pos hM).1 j).2.2.trans ?_
    exact Real.rpow_le_rpow (mul_nonneg hfac_nn hS_M_nn)
      (mul_le_mul_of_nonneg_left (csSup_le hS_M_ne hS_M_bd) hfac_nn) (by positivity)

/-- Converse root limit: if `λ_M → λ` and `χ_M(λ_M) = 0` for all sufficiently large `M`, then
`χ(λ) = 0`. -/
theorem charFn_eq_zero_of_tendsto_discrCharFn_root {τ : ℝ} [hτ : Fact (0 < τ)] {k : ℝ → ℂ}
    (hk_meas : StronglyMeasurable k) {C_k : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C_k)
    {seq : ∀ M, 0 < M → CollocMesh M τ} (hseq : HasSublinearLebesgue seq)
    {lamSeq : ℕ → ℂ} {lam : ℂ} (htend : Tendsto lamSeq atTop (𝓝 lam))
    {M₁ : ℕ} (hroots : ∀ (M : ℕ) (hM : 0 < M), M₁ ≤ M →
      discrCharFn (seq M hM) k (lamSeq M) = 0) :
    charFn τ k lam = 0 := by
  let B : Set ℂ := Metric.ball lam 1
  let C₁ : ℝ := τ * sSup ((fun w : ℂ ↦ ‖w‖) '' closure B)
  let C₂ : ℝ := 2 * sSup ((fun w : ℂ ↦
    (1 + ‖w‖ * expInt τ w.re) * max (Real.exp (-τ * w.re)) 1) '' closure B)
  obtain ⟨M₀, hM₀_pos, hthm6⟩ := thm6_charFn_uniform_convergence hk_meas hk_bound hseq
    (Metric.isBounded_ball : Bornology.IsBounded B)
  have hnorm_tend : Tendsto (fun M : ℕ ↦ ‖charFn τ k (lamSeq M)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_factorial_err C₂ C₁ C_k) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max M₀ M₁), htend (Metric.ball_mem_nhds lam one_pos)]
      with M hMM hball
    have hM_pos : 0 < M := lt_of_lt_of_le hM₀_pos ((le_max_left _ _).trans hMM)
    have hbd := (hthm6 M hM_pos ((le_max_left _ _).trans hMM) (lamSeq M) hball).2.2
    rwa [hroots M hM_pos ((le_max_right _ _).trans hMM), sub_zero] at hbd
  have hchi_cont : Continuous (charFn τ k) :=
    (differentiable_charFn hτ.out.le hk_meas hk_bound).continuous
  exact tendsto_nhds_unique (hchi_cont.continuousAt.tendsto.comp htend)
    (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend)

private theorem chebMesh_nodes_eq_affine {M : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ)
    (j : Fin M) :
    (chebMesh M hM τ hτ).nodes j =
      Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 (M - 1)
        (j.cast (Nat.sub_add_cancel hM).symm) := by
  rw [chebMesh_apply, Polynomial.Chebyshev.affineChebyshevZeroNode_def,
    Polynomial.Chebyshev.chebyshevZeroNode_def]
  have hM_eq : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
  change _ = _
  rw [show ((j.cast (Nat.sub_add_cancel hM).symm : Fin ((M - 1) + 1)) : ℕ) = j.1 from rfl, hM_eq]
  ring

/-- Repaired Cauchy interpolation remainder bound for `η_λ(θ) = ψ_λ'(θ) = exp (λ θ)` at the
Chebyshev zero mesh `chebMesh`: the error depends on `‖(ψ_λ')^(M)‖_∞ ≤ ‖λ‖^M max(e^{-τ Re λ}, 1)`
rather than `‖ψ_λ^(M)‖_∞ ≤ ‖λ‖^(M-1) max(e^{-τ Re λ}, 1)`. -/
theorem norm_sub_innerInterpOp_etaC_chebMesh_le {M : ℕ} (hM : 0 < M) {τ : ℝ} (hτ : 0 < τ)
    (lam : ℂ) :
    ‖(1 - innerInterpOp (chebMesh M hM τ hτ) ℂ) (etaC τ lam)‖ ≤
      2 * (τ / 4) ^ M * ‖lam‖ ^ M * max (Real.exp (-τ * lam.re)) 1 / (M.factorial : ℝ) := by
  let m := chebMesh M hM τ hτ
  let n : ℕ := M - 1
  have hn1 : n + 1 = M := Nat.sub_add_cancel hM
  have hneg_lt : -τ < 0 := neg_lt_zero.mpr hτ
  let ξ : Fin (n + 1) → ℝ := Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 n
  have hξ_inj : Function.Injective ξ :=
    Polynomial.Chebyshev.injective_affineChebyshevZeroNode hneg_lt n
  have hξ_mem : ∀ j, ξ j ∈ Set.Icc (-τ) 0 :=
    Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc hneg_lt.le n
  have hξ_eq : ∀ i : Fin (n + 1), m.nodes (i.cast hn1) = ξ i := fun i ↦ by
    dsimp [m, ξ]; rw [chebMesh_nodes_eq_affine hM hτ]; rfl
  have heta_fun : etaLambda lam = fun s : ℝ ↦ Complex.exp (lam * (s : ℂ)) :=
    funext (etaLambda_apply lam)
  have hiter : ∀ (k : ℕ) (s : ℝ), iteratedDeriv k (etaLambda lam) s =
      lam ^ k * Complex.exp (lam * (s : ℂ)) := by
    intro k; induction k with
    | zero => intro s; simp [etaLambda_apply]
    | succ k ih =>
      intro s; rw [iteratedDeriv_succ, show iteratedDeriv k (etaLambda lam) = _ from funext ih]
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam
      exact (by convert h1.cexp.const_mul (lam ^ k) using 1; ring :
        HasDerivAt _ (lam ^ (k + 1) * Complex.exp (lam * (s : ℂ))) s).deriv
  have hcd : ContDiff ℝ (n + 1) (etaLambda lam) := by
    rw [heta_fun]
    exact ((contDiff_const (𝕜 := ℝ) (c := lam)).mul (Complex.ofRealCLM.contDiff (𝕜 := ℝ))).cexp
  let B_d : ℝ := ‖lam‖ ^ M * max (Real.exp (-τ * lam.re)) 1
  have hB_d_nn : 0 ≤ B_d := mul_nonneg (pow_nonneg (norm_nonneg _) M)
    (le_max_of_le_right zero_le_one)
  have hB_d : ∀ s ∈ Set.Icc (-τ) 0,
      ‖iteratedDerivWithin (n + 1) (etaLambda lam) (Set.Icc (-τ) 0) s‖ ≤ B_d := fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hneg_lt) hcd.contDiffAt hs,
      hiter (n + 1) s, hn1, norm_mul, norm_pow, Complex.norm_exp,
      show (lam * (s : ℂ)).re = lam.re * s by simp [Complex.mul_re]]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) M)
    rcases le_total lam.re 0 with hre | hre
    · exact (Real.exp_le_exp.mpr (by nlinarith [hs.1])).trans (le_max_left _ _)
    · exact (Real.exp_le_one_iff.mpr (by nlinarith [hs.2])).trans (le_max_right _ _)
  have hrecon_eq : ∀ θ : Set.Icc (-τ) 0, innerInterpOp m ℂ (etaC τ lam) θ =
      Lagrange.nodalReconstruct ξ (fun j ↦ etaLambda lam (ξ j)) θ.1 := fun θ ↦ by
    rw [innerInterpOp_apply, Lagrange.nodalReconstruct_apply]
    refine (Fintype.sum_equiv (finCongr hn1) _ _ fun k ↦ ?_).symm
    have hbas : Lagrange.basis Finset.univ ξ k = innerBasis m (k.cast hn1) := by
      rw [innerBasis_def, Lagrange.basis, Lagrange.basis]
      exact Finset.prod_bij (fun i _ ↦ i.cast hn1)
        (fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hi).1
          (Fin.ext (by simpa using congrArg Fin.val h)), Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun b hb ↦ ⟨b.cast hn1.symm, Finset.mem_erase.mpr ⟨fun h ↦
          (Finset.mem_erase.mp hb).1 (Fin.ext (by simpa using congrArg Fin.val h)),
          Finset.mem_univ _⟩, rfl⟩)
        (fun i _ ↦ by dsimp [Lagrange.basisDivisor]; rw [hξ_eq i, hξ_eq k])
    rw [hbas, Complex.real_smul, Complex.coe_algebraMap, etaC_apply]
    dsimp only
    rw [show (finCongr hn1) k = k.cast hn1 from rfl, hξ_eq k]; ring
  have hR_nn : 0 ≤ 2 * (τ / 4) ^ M * ‖lam‖ ^ M * max (Real.exp (-τ * lam.re)) 1 /
      (M.factorial : ℝ) := by positivity
  refine (ContinuousMap.norm_le _ hR_nn).mpr fun θ ↦ ?_
  rw [sub_apply, one_apply_eq_self, ContinuousMap.sub_apply, etaC_apply, hrecon_eq θ]
  have hnr := Lagrange.norm_sub_nodalReconstruct_le hneg_lt hξ_inj hξ_mem hcd.contDiffOn hB_d θ.2
  let x : ℝ := (2 * θ.1 + τ) / τ
  have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp [x]; rw [Set.mem_Icc, le_div_iff₀ hτ, div_le_iff₀ hτ]
    constructor <;> linarith [θ.2.1, θ.2.2]
  have hdiff_eq : ∀ j : Fin (n + 1),
      θ.1 - ξ j = (τ / 2) * (x - Polynomial.Chebyshev.chebyshevZeroNode n j) := fun j ↦ by
    rw [show ξ j = Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 n j from rfl,
      Polynomial.Chebyshev.affineChebyshevZeroNode_def]
    dsimp [x]; field_simp [hτ.ne']; ring
  have hprod_eq : ∏ j : Fin (n + 1), |θ.1 - ξ j| =
      (τ / 2) ^ M * |(Polynomial.Chebyshev.monicChebyshevT ℝ M).eval x| := by
    simp_rw [hdiff_eq, abs_mul, abs_of_pos (half_pos hτ), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, hn1, ← Finset.abs_prod]
    congr 2; rw [← Lagrange.eval_nodalPoly, nodalPoly_chebyshevZeroNode n, hn1]
  have hprod_le : ∏ j : Fin (n + 1), |θ.1 - ξ j| ≤ 2 * (τ / 4) ^ M := by
    rw [hprod_eq]
    refine (mul_le_mul_of_nonneg_left (Polynomial.Chebyshev.abs_eval_monicChebyshevT_le M hx)
      (pow_nonneg (half_pos hτ).le M)).trans_eq ?_
    have h2pow : (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ (M - 1) := by
      conv_lhs => rw [← hn1, pow_succ']; simp [n]
    rw [div_pow, div_pow, show (4 : ℝ) ^ M = (2 : ℝ) ^ M * (2 : ℝ) ^ M by
      rw [← mul_pow]; norm_num, h2pow]; field_simp
  refine hnr.trans ?_
  rw [show (n + 1).factorial = M.factorial from congrArg Nat.factorial hn1,
    div_mul_eq_mul_div, mul_comm B_d _]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le hB_d_nn)
    (Nat.cast_nonneg _)).trans_eq (by dsimp [B_d]; ring)

/-- Counterexample witnessing that for `M = 2`, `τ = 1 / 1000`, `λ = 10`, and the Chebyshev zero
mesh `chebMesh 2`, `η_λ = ψ_λ'` on `(-τ, 0)` violates the `|λ|^(M - 1)` bound. -/
theorem erratum_bound_modulus_innerInterpOp :
    let τ : ℝ := 1 / 1000
    let lam : ℂ := 10
    have hτ : 0 < τ := by norm_num
    let _ : Fact (0 < τ) := ⟨hτ⟩
    let m := chebMesh 2 (by norm_num) τ hτ
    (∀ s (hs : s ∈ Set.Ioo (-τ) 0),
      deriv (psiLambda τ lam) s = etaC τ lam ⟨s, Set.Ioo_subset_Icc_self hs⟩) ∧
      τ ^ 2 * ‖lam‖ ^ (2 - 1) * max (Real.exp (-τ * lam.re)) 1 / (Nat.factorial 2 : ℝ) <
        ‖(1 - innerInterpOp m ℂ) (etaC τ lam)‖ := by
  intro τ lam hτ _ m
  have hderiv : ∀ s (hs : s ∈ Set.Ioo (-τ) 0),
      deriv (psiLambda τ lam) s = etaC τ lam ⟨s, Set.Ioo_subset_Icc_self hs⟩ := fun s hs ↦ by
    have hev : (fun t : ℝ ↦ (Complex.exp (lam * (t : ℂ)) - 1) / lam) =ᶠ[𝓝 s]
        (psiLambda τ lam : ℝ → ℂ) := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      simpa [show lam ≠ 0 by norm_num] using
        (psiLambda_apply_mem τ lam (Set.Ioo_subset_Icc_self ht)).symm
    have hd : HasDerivAt (fun t : ℝ ↦ (Complex.exp (lam * (t : ℂ)) - 1) / lam)
        (Complex.exp (lam * (s : ℂ))) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ lam * (t : ℂ)) lam s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul lam
      convert ((h1.cexp.sub_const 1).div_const lam) using 1; field_simp [show lam ≠ 0 by norm_num]
    rw [etaC_apply, etaLambda_apply]
    exact (hd.congr_of_eventuallyEq hev.symm).deriv
  have hθ_mem : -τ / 2 ∈ Set.Icc (-τ) 0 := ⟨by dsimp [τ]; norm_num, by dsimp [τ]; norm_num⟩
  have hclm := erratum_bound_modulus_claimed_bounds
  have hce := erratum_bound_modulus_counterexample
  have hnodes : ∀ j : Fin 2, m.nodes j =
      Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 1 j := fun j ↦ by
    dsimp [m]; rw [chebMesh_nodes_eq_affine (by norm_num) hτ j]; rfl
  have hrecon_eq : innerInterpOp m ℂ (etaC τ lam) ⟨-τ / 2, hθ_mem⟩ =
      Lagrange.nodalReconstruct (Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 1)
        (fun j ↦ Complex.exp (lam * ((Polynomial.Chebyshev.affineChebyshevZeroNode
          (-τ) 0 1 j : ℝ) : ℂ))) (-τ / 2) := by
    rw [innerInterpOp_apply, Lagrange.nodalReconstruct_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbas : Lagrange.basis Finset.univ
        (Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 1) j = innerBasis m j := by
      rw [innerBasis_def, show m.nodes = Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 1
        from funext hnodes]
    rw [hbas, Complex.real_smul, Complex.coe_algebraMap, etaC_apply, etaLambda_apply]
    dsimp only; rw [hnodes j]; ring
  refine ⟨hderiv, ?_⟩
  rw [hclm.2.2]
  refine hce.trans_le ?_
  calc ‖Complex.exp (lam * ((-τ / 2 : ℝ) : ℂ)) - Lagrange.nodalReconstruct
        (Polynomial.Chebyshev.affineChebyshevZeroNode (-τ) 0 1)
          (fun j ↦ Complex.exp (lam * ((Polynomial.Chebyshev.affineChebyshevZeroNode
            (-τ) 0 1 j : ℝ) : ℂ))) (-τ / 2)‖
      = ‖((1 - innerInterpOp m ℂ) (etaC τ lam)) ⟨-τ / 2, hθ_mem⟩‖ := by
        rw [← hrecon_eq, sub_apply, one_apply_eq_self, ContinuousMap.sub_apply, etaC_apply,
          etaLambda_apply]
    _ ≤ ‖(1 - innerInterpOp m ℂ) (etaC τ lam)‖ := ContinuousMap.norm_coe_le_norm _ _

end Theorem7

end Papers.arxiv_2012_05364
