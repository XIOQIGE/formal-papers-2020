module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir A. Sharafutdinov, "Killing tensor
   fields of third rank on a two-dimensional Riemannian torus", arXiv:2011.09603v1,
   https://arxiv.org/abs/2011.09603. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09603.LatticeFourier

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Quadratic Fourier Killing System and Nonlocal Wirtinger Equations

Quadratic Fourier Killing system, zero-mean inverse Laplacian `Δ⁻¹`, equivalence with the nonlocal
pseudodifferential Wirtinger Killing equation at `C²` regularity (`arXiv:2011.09603v1`),
one-dimensional periodic solutions, normalized integer-basis reduction, constant-shift invariance
(Proposition 1.3), and three-line spectral constraints (Proposition 1.4) on two-dimensional tori
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2011_09603.fourierKillingKernel`, `Papers.arxiv_2011_09603.invLaplacian`,
  `Papers.arxiv_2011_09603.SatisfiesFourierKillingSystem`,
  `Papers.arxiv_2011_09603.SatisfiesPseudodiffKillingEq`.
* `Papers.arxiv_2011_09603.satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem`,
  `Papers.arxiv_2011_09603.exists_killing_params_of_isOneDimensionalPeriodic`.
* `Papers.arxiv_2011_09603.exists_normalized_basis_dualLattice2Pi`,
  `Papers.arxiv_2011_09603.psi1Kernel`, `Papers.arxiv_2011_09603.psi2Kernel`,
  `Papers.arxiv_2011_09603.psiKernel`,
  `Papers.arxiv_2011_09603.SatisfiesIntFourierKillingSystem`,
  `Papers.arxiv_2011_09603.satisfiesFourierKillingSystem_iff_int`.
* `Papers.arxiv_2011_09603.SatisfiesThirdOrderWirtingerEq`,
  `Papers.arxiv_2011_09603.satisfiesThirdOrderWirtingerEq_iff_cubic_spectrum`,
  `Papers.arxiv_2011_09603.proposition_1_1`, `Papers.arxiv_2011_09603.proposition_1_1_fourier`,
  `Papers.arxiv_2011_09603.proposition_1_2`.

## Source correspondence

* Eqs. (1.6)–(1.12): `SatisfiesFourierKillingSystem`, `invLaplacian`,
  `SatisfiesPseudodiffKillingEq`,
  `satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem`,
  `exists_killing_params_of_isOneDimensionalPeriodic`, `SatisfiesThirdOrderWirtingerEq`.
* Eqs. (2.6)–(2.10): `exists_normalized_basis_dualLattice2Pi`,
  `SatisfiesIntFourierKillingSystem`, `satisfiesFourierKillingSystem_iff_int`.
* Proposition 1.3: `proposition_1_1`, `proposition_1_1_fourier`.
* Proposition 1.4, Eq. (3.1): `proposition_1_2`,
  `satisfiesThirdOrderWirtingerEq_iff_cubic_spectrum`.
-/

public section

open Complex Filter Function Module Set Submodule Topology
open scoped ContDiff ComplexConjugate Pointwise Real RealInnerProductSpace

namespace Papers.arxiv_2011_09603

/-! ### Quadratic Fourier Killing system, inverse Laplacian, and nonlocal Wirtinger equation -/

/-- Rational Fourier convolution kernel for third-rank Killing tensor fields on a 2-torus. -/
noncomputable def fourierKillingKernel (c₁ c₂ : ℝ) (n k : ℂ) : ℝ :=
  (c₁ * (-n.re * k.re ^ 2 + 2 * n.im * k.re * k.im + n.re * k.im ^ 2) +
    c₂ * (-n.im * k.re ^ 2 - 2 * n.re * k.re * k.im + n.im * k.im ^ 2)) /
    (k.re ^ 2 + k.im ^ 2)

/-- Unfolding lemma for `fourierKillingKernel`. -/
theorem fourierKillingKernel_def (c₁ c₂ : ℝ) (n k : ℂ) :
    fourierKillingKernel c₁ c₂ n k =
      (c₁ * (-n.re * k.re ^ 2 + 2 * n.im * k.re * k.im + n.re * k.im ^ 2) +
        c₂ * (-n.im * k.re ^ 2 - 2 * n.re * k.re * k.im + n.im * k.im ^ 2)) /
        (k.re ^ 2 + k.im ^ 2) := by rfl

/-- The quadratic lattice Fourier Killing system with real parameters `(a₁, a₂, c₁, c₂)`. -/
def SatisfiesFourierKillingSystem (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (a₁ a₂ c₁ c₂ : ℝ) (lam : ℂ → ℝ) : Prop :=
  ∀ n : dualLattice2Pi Γ,
    HasSum (fun k : {k : dualLattice2Pi Γ // k ≠ 0} ↦
        (fourierKillingKernel c₁ c₂ n.1 k.1.1 : ℂ) *
          fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) k.1.1 *
          fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) (n.1 - k.1.1))
      (((a₁ * n.1.re + a₂ * n.1.im : ℝ) : ℂ) *
        fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) n.1)

/-- Unfolding lemma for `SatisfiesFourierKillingSystem`. -/
theorem satisfiesFourierKillingSystem_def (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (a₁ a₂ c₁ c₂ : ℝ) (lam : ℂ → ℝ) :
    SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam =
      ∀ n : dualLattice2Pi Γ,
        HasSum (fun k : {k : dualLattice2Pi Γ // k ≠ 0} ↦
            (fourierKillingKernel c₁ c₂ n.1 k.1.1 : ℂ) *
              fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) k.1.1 *
              fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) (n.1 - k.1.1))
          (((a₁ * n.1.re + a₂ * n.1.im : ℝ) : ℂ) *
            fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ)) n.1) := by rfl

/-- Zero-mean inverse Laplacian `Δ⁻¹` on `Γ`-periodic functions. -/
noncomputable def invLaplacian (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : {k : dualLattice2Pi Γ // k ≠ 0},
    (-(‖(k.1 : ℂ)‖ ^ 2)⁻¹ : ℂ) * fourierCoeffLattice Γ f k.1 *
      Complex.exp (Complex.I * (⟪(k.1 : ℂ), z⟫ : ℂ))

/-- Unfolding lemma for `invLaplacian`. -/
theorem invLaplacian_def (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (f : ℂ → ℂ) (z : ℂ) :
    invLaplacian Γ f z =
      ∑' k : {k : dualLattice2Pi Γ // k ≠ 0},
        (-(‖(k.1 : ℂ)‖ ^ 2)⁻¹ : ℂ) * fourierCoeffLattice Γ f k.1 *
          Complex.exp (Complex.I * (⟪(k.1 : ℂ), z⟫ : ℂ)) := by rfl

/-- The nonlocal pseudodifferential Wirtinger Killing equation with complex parameters `a, c`. -/
def SatisfiesPseudodiffKillingEq (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (a c : ℂ) (lam : ℂ → ℝ) : Prop :=
  ∀ z : ℂ,
    wzDeriv (fun w ↦ (lam w : ℂ) *
        (c * invLaplacian Γ (wzDeriv (wzDeriv (fun u ↦ (lam u : ℂ)))) w + a)) z +
      wzBarDeriv (fun w ↦ (lam w : ℂ) *
        (conj c * invLaplacian Γ (wzBarDeriv (wzBarDeriv (fun u ↦ (lam u : ℂ)))) w + conj a)) z = 0

/-- Unfolding lemma for `SatisfiesPseudodiffKillingEq`. -/
theorem satisfiesPseudodiffKillingEq_def (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (a c : ℂ) (lam : ℂ → ℝ) :
    SatisfiesPseudodiffKillingEq Γ a c lam =
      ∀ z : ℂ,
        wzDeriv (fun w ↦ (lam w : ℂ) *
            (c * invLaplacian Γ (wzDeriv (wzDeriv (fun u ↦ (lam u : ℂ)))) w + a)) z +
          wzBarDeriv (fun w ↦ (lam w : ℂ) *
            (conj c * invLaplacian Γ (wzBarDeriv (wzBarDeriv (fun u ↦ (lam u : ℂ)))) w +
              conj a)) z = 0 := by rfl

private noncomputable def invLaplacianCoeff (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (g : ℂ → ℂ) (k : dualLattice2Pi Γ) : ℂ :=
  @ite _ (k = 0) (Classical.propDecidable _) 0
    ((-(‖(k : ℂ)‖ ^ 2)⁻¹ : ℂ) * fourierCoeffLattice Γ g k)

private theorem hasSum_congr_fun_sum {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f g : α → β} {a b : β} (hf : HasSum f a) (hfg : ∀ x, f x = g x) (hab : a = b) :
    HasSum g b := hab ▸ hf.congr_fun fun x ↦ (hfg x).symm

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

private theorem invLaplacian_eq_latticeFourierSeries (g : ℂ → ℂ) :
    invLaplacian Γ g = latticeFourierSeries Γ (invLaplacianCoeff Γ g) := by
  classical
  ext z; rw [invLaplacian_def, latticeFourierSeries_def]; symm
  refine (tsum_subtype_eq_of_support_subset (s := {k : dualLattice2Pi Γ | k ≠ 0}) ?_).symm.trans ?_
  · intro k hk; by_contra hk0; simp only [Set.mem_ofPred_eq, not_not] at hk0
    exact hk (by simp [invLaplacianCoeff, hk0])
  · congr 1 with k; simp [invLaplacianCoeff, Set.mem_ofPred_eq.mp k.2, latticeChar_def]

private theorem summable_fourierCoeffLattice_of_contDiff_two {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : IsLatticePeriodic Γ f) :
    Summable (fun k : dualLattice2Pi Γ ↦ ‖fourierCoeffLattice Γ f k‖) := by
  have hwz : Continuous (wzDeriv (wzDeriv f)) :=
    (contDiff_wzDeriv (contDiff_wzDeriv hf (m := 1) (by norm_num))
      (m := 0) (by norm_num)).continuous
  have hs2 : Summable fun k : dualLattice2Pi Γ ↦
      (‖(k : ℂ)‖ ^ 2 * ‖fourierCoeffLattice Γ f k‖) ^ 2 :=
    ((summable_norm_fourierCoeffLattice_sq hwz hfp.wzDeriv.wzDeriv).mul_left 16).congr fun k ↦ by
      rw [fourierCoeffLattice_wzDeriv_two hf hfp k.2]
      simp only [norm_mul, norm_neg, one_div, norm_inv, Complex.norm_ofNat, norm_pow,
        RCLike.norm_conj]
      ring
  have hp2 := ZLattice.summable_norm_pow_inv (dualLattice2Pi Γ) 4
    (by rw [finrank_int_lattice_eq_two]; norm_num)
  refine Summable.of_norm_bounded_eventually ((hp2.add hs2).div_const 2) ?_
  filter_upwards [(Set.finite_singleton (0 : dualLattice2Pi Γ)).compl_mem_cofinite] with k hk
  have hk0 : ‖(k : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (ZeroMemClass.coe_eq_zero.not.mpr hk)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  set a : ℝ := ‖k‖⁻¹ ^ 2
  set b : ℝ := ‖(k : ℂ)‖ ^ 2 * ‖fourierCoeffLattice Γ f k‖
  have hab : ‖fourierCoeffLattice Γ f k‖ = a * b := by
    change _ = ‖(k : ℂ)‖⁻¹ ^ 2 * _
    field_simp [pow_ne_zero 2 hk0]
    dsimp only [b]; ring
  have ha2 : a ^ 2 = ‖k‖⁻¹ ^ 4 := by dsimp only [a]; ring
  nlinarith [sq_nonneg (a - b)]

private theorem fourierCoeffLattice_conj (u : ℂ → ℂ) (k : ℂ) :
    fourierCoeffLattice Γ (fun z ↦ conj (u z)) k = conj (fourierCoeffLattice Γ u (-k)) := by
  classical
  by_cases hk : k ∈ dualLattice2Pi Γ
  · simp only [fourierCoeffLattice_def, hk, Submodule.neg_mem _ hk, ↓reduceIte, neg_neg]
    rw [show (fun z ↦ latticeChar (-k) z * conj (u z)) =
        fun z ↦ conj (latticeChar k z * u z) by
      ext z; rw [map_mul, ← latticeChar_neg_left],
      integral_conj, map_mul, map_inv₀, conj_ofReal]
  · simp [fourierCoeffLattice_of_notMem Γ _ hk,
      fourierCoeffLattice_of_notMem Γ _ fun h ↦ hk (neg_neg k ▸ Submodule.neg_mem _ h)]

private theorem fourierCoeffLattice_re_apply {u : ℂ → ℂ} (hu : Continuous u) (k : ℂ) :
    fourierCoeffLattice Γ (fun z ↦ ((u z).re : ℂ)) k =
      (2 : ℂ)⁻¹ * (fourierCoeffLattice Γ u k + conj (fourierCoeffLattice Γ u (-k))) := by
  let uc : ℂ → ℂ := fun z ↦ conj (u z)
  have huc : Continuous uc := continuous_conj.comp hu
  have heq : (fun z ↦ ((u z).re : ℂ)) = (2 : ℂ)⁻¹ • (u + uc) := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, uc]
    apply Complex.ext <;> simp; ring
  rw [heq, fourierCoeffLattice_smul, fourierCoeffLattice_add hu huc, fourierCoeffLattice_conj]

private theorem fourierCoeffLattice_im_apply {u : ℂ → ℂ} (hu : Continuous u) (k : ℂ) :
    fourierCoeffLattice Γ (fun z ↦ ((u z).im : ℂ)) k =
      (2 * Complex.I)⁻¹ * (fourierCoeffLattice Γ u k - conj (fourierCoeffLattice Γ u (-k))) := by
  let uc : ℂ → ℂ := fun z ↦ conj (u z)
  have huc : Continuous uc := continuous_conj.comp hu
  have heq : (fun z ↦ ((u z).im : ℂ)) = (2 * Complex.I)⁻¹ • (u - uc) := by
    ext z; simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, uc]
    apply Complex.ext <;> simp [div_eq_mul_inv]; ring
  rw [heq, fourierCoeffLattice_smul, fourierCoeffLattice_sub hu huc, fourierCoeffLattice_conj]

section EllipticReg
open MeasureTheory Metric InnerProductSpace Laplacian TopologicalSpace TauCeti
open scoped Convolution Distributions

private theorem laplacian_ofReal_eq_laplacian2D {v : ℂ → ℝ} (hv : ContDiff ℝ 2 v) (z : ℂ) :
    ((Δ v z : ℝ) : ℂ) = laplacian2D (fun w ↦ (v w : ℂ)) z := by
  have hv1 : Differentiable ℝ (fun w ↦ _root_.fderiv ℝ v w) :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hvx (u : ℂ) : Differentiable ℝ (fun w ↦ _root_.fderiv ℝ v w u) :=
    hv1.clm_apply (differentiable_const u)
  have hfd_ofReal {g : ℂ → ℝ} (hg : Differentiable ℝ g) (w u : ℂ) :
      _root_.fderiv ℝ (fun y ↦ (g y : ℂ)) w u = ((_root_.fderiv ℝ g w u : ℝ) : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp w (hg w).hasFDerivAt).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) h
  have hwzb : wzBarDeriv (fun w ↦ (v w : ℂ)) = fun w ↦ (2 : ℂ)⁻¹ *
      (((_root_.fderiv ℝ v w 1 : ℝ) : ℂ) +
        Complex.I * ((_root_.fderiv ℝ v w Complex.I : ℝ) : ℂ)) := by
    ext w
    rw [wzBarDeriv_apply, hfd_ofReal (hv.differentiable (by norm_num)) w 1,
      hfd_ofReal (hv.differentiable (by norm_num)) w Complex.I]
  have hwzb_deriv (u : ℂ) :
      _root_.fderiv ℝ (wzBarDeriv (fun w ↦ (v w : ℂ))) z u =
        (2 : ℂ)⁻¹ * (((_root_.fderiv ℝ (fun w ↦ _root_.fderiv ℝ v w 1) z u : ℝ) : ℂ) +
          Complex.I * ((_root_.fderiv ℝ (fun w ↦ _root_.fderiv ℝ v w Complex.I) z u : ℝ) : ℂ)) := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z (hvx 1 z).hasFDerivAt
    have hI := (Complex.ofRealCLM.hasFDerivAt.comp z (hvx Complex.I z).hasFDerivAt).const_mul
      Complex.I
    have htot := ((h1.fun_add hI).const_mul (2 : ℂ)⁻¹).fderiv
    have hfun : (fun x ↦ (2 : ℂ)⁻¹ * ((Complex.ofRealCLM ∘ fun w ↦ _root_.fderiv ℝ v w 1) x +
        Complex.I * (Complex.ofRealCLM ∘ fun w ↦ _root_.fderiv ℝ v w Complex.I) x)) =
        wzBarDeriv (fun w ↦ (v w : ℂ)) := by
      rw [hwzb]; ext w; simp
    rw [hfun] at htot
    have hu := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L u) htot
    simp only [FunLike.coe_smul, add_apply, Pi.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hu
    rw [hu]
  have hclm (x y : ℂ) :
      _root_.fderiv ℝ (fun w ↦ _root_.fderiv ℝ v w x) z y =
        _root_.fderiv ℝ (_root_.fderiv ℝ v) z y x := by
    have h := (ContinuousLinearMap.apply ℝ ℝ x).hasFDerivAt.comp z (hv1 z).hasFDerivAt
    simpa [Function.comp_def] using congrArg (fun L : ℂ →L[ℝ] ℝ ↦ L y) h.fderiv
  have hsymm :
      _root_.fderiv ℝ (fun w ↦ _root_.fderiv ℝ v w 1) z Complex.I =
        _root_.fderiv ℝ (fun w ↦ _root_.fderiv ℝ v w Complex.I) z 1 := by
    rw [hclm, hclm]
    exact hv.contDiffAt.isSymmSndFDerivAt (by norm_num) Complex.I 1
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I (hv1 z),
    laplacian2D_def, wzDeriv_apply, hwzb_deriv 1, hwzb_deriv Complex.I, hsymm]
  apply Complex.ext <;> simp [div_eq_mul_inv]; ring

omit [DiscreteTopology Γ] [IsZLattice ℝ Γ] in
private theorem isLatticePeriodic_convolution_real {ρ f : ℂ → ℝ} (hfp : IsLatticePeriodic Γ f) :
    IsLatticePeriodic Γ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
  isLatticePeriodic_iff.mpr fun γ hγ z ↦ by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    congr 1 with t
    rw [show z + γ - t = (z - t) + γ by ring, isLatticePeriodic_iff.mp hfp γ hγ (z - t)]

private theorem fourierCoeffLattice_convolution_real {ρ f : ℂ → ℝ} (hρc : Continuous ρ)
    (hρs : HasCompactSupport ρ) (hfc : Continuous f) (hfp : IsLatticePeriodic Γ f)
    (k : dualLattice2Pi Γ) :
    fourierCoeffLattice Γ (fun z ↦ ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z : ℂ)) k =
      (∫ t : ℂ, (ρ t : ℂ) * latticeChar (-k) t) *
        fourierCoeffLattice Γ (fun z ↦ (f z : ℂ)) k := by
  let b := Module.Free.chooseBasis ℤ Γ
  let β := b.ofZLatticeBasis ℝ Γ
  let D := ZSpan.fundamentalDomain β
  have hFD : IsAddFundamentalDomain Γ D volume := ZLattice.isAddFundamentalDomain b volume
  have hcov : ((ZLattice.covolume Γ volume : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_pos Γ volume).ne'
  have hconv_ofReal (z : ℂ) :
      ((ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z : ℂ) =
        ∫ t : ℂ, (ρ t : ℂ) * (f (z - t) : ℂ) := by
    have hi : Integrable fun t : ℂ ↦ ρ t * f (z - t) :=
      (hρc.mul (hfc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hρs.mul_right
    simpa only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_mul] using
      (Complex.ofRealCLM.integral_comp_comm hi).symm
  classical
  simp only [fourierCoeffLattice_def, k.2, ↓reduceIte]
  simp_rw [hconv_ofReal]
  have hmul_in (z : ℂ) :
      latticeChar (-k) z * (∫ t : ℂ, (ρ t : ℂ) * (f (z - t) : ℂ)) =
        ∫ t : ℂ, latticeChar (-k) z * ((ρ t : ℂ) * (f (z - t) : ℂ)) :=
    (integral_const_mul _ _).symm
  simp_rw [hmul_in]
  let G : ℂ → ℂ → ℂ := fun z t ↦ latticeChar (-k) z * ((ρ t : ℂ) * (f (z - t) : ℂ))
  have hGc : Continuous (Function.uncurry G) :=
    ((contDiff_latticeChar (-k)).continuous.comp continuous_fst).mul
      ((Complex.continuous_ofReal.comp (hρc.comp continuous_snd)).mul
        (Complex.continuous_ofReal.comp (hfc.comp (continuous_fst.sub continuous_snd))))
  obtain ⟨R₁, hR₁⟩ := (ZSpan.fundamentalDomain_isBounded β).subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := hρs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) (|R₁| + |R₂|)).exists_bound_of_continuousOn
    hfc.continuousOn
  obtain ⟨Mρ, hMρ⟩ := (isCompact_closedBall (0 : ℂ) |R₂|).exists_bound_of_continuousOn
    hρc.continuousOn
  have hMρ_nn : 0 ≤ Mρ := by
    have h0 := hMρ 0 (mem_closedBall_self (abs_nonneg R₂))
    exact (norm_nonneg (ρ 0)).trans h0
  have hMf_nn : 0 ≤ Mf := by
    have h0 := hMf 0 (mem_closedBall_self (add_nonneg (abs_nonneg R₁) (abs_nonneg R₂)))
    exact (norm_nonneg (f 0)).trans h0
  have hG_int_row (z : ℂ) : Integrable (fun t : ℂ ↦ G z t) := by
    refine Continuous.integrable_of_hasCompactSupport
      (hGc.comp (continuous_const.prodMk continuous_id)) ?_
    refine HasCompactSupport.of_support_subset_isCompact hρs.isCompact fun t ht ↦ ?_
    by_contra ht0
    have : ρ t = 0 := image_eq_zero_of_notMem_tsupport ht0
    exact ht (by simp [G, this])
  have hD_fin : volume D < ⊤ := (ZSpan.fundamentalDomain_isBounded β).measure_lt_top
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simp [hD_fin]⟩
  have hG_prod : Integrable (Function.uncurry G) ((volume.restrict D).prod volume) := by
    rw [integrable_prod_iff hGc.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hG_int_row, ?_⟩
    have h_meas : AEStronglyMeasurable (fun z : ℂ ↦ ∫ t : ℂ, ‖G z t‖) (volume.restrict D) :=
      hGc.aestronglyMeasurable.norm.integral_prod_right'
    refine Integrable.mono' (integrable_const (volume.real (closedBall (0 : ℂ) |R₂|) * (Mρ * Mf)))
      h_meas ?_
    filter_upwards [ae_restrict_mem₀ hFD.nullMeasurableSet] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hz_ball : ‖z‖ ≤ |R₁| := (mem_closedBall_zero_iff.mp (hR₁ hz)).trans (le_abs_self R₁)
    have hbd (t : ℂ) : ‖G z t‖ ≤ (closedBall (0 : ℂ) |R₂|).indicator (fun _ ↦ Mρ * Mf) t := by
      by_cases ht : t ∈ tsupport ρ
      · have ht_ball : t ∈ closedBall (0 : ℂ) |R₂| := by
          have := mem_closedBall_zero_iff.mp (hR₂ ht)
          exact mem_closedBall_zero_iff.mpr (this.trans (le_abs_self R₂))
        rw [Set.indicator_of_mem ht_ball]
        have hzt : z - t ∈ closedBall (0 : ℂ) (|R₁| + |R₂|) := by
          rw [mem_closedBall_zero_iff]
          calc ‖z - t‖ ≤ ‖z‖ + ‖t‖ := norm_sub_le z t
            _ ≤ |R₁| + |R₂| := add_le_add hz_ball (mem_closedBall_zero_iff.mp ht_ball)
        calc ‖G z t‖ = ‖latticeChar (-k) z‖ * (‖ρ t‖ * ‖f (z - t)‖) := by
              simp [G, Complex.norm_real]
          _ = ‖ρ t‖ * ‖f (z - t)‖ := by rw [norm_latticeChar, one_mul]
          _ ≤ Mρ * Mf := mul_le_mul (hMρ t ht_ball) (hMf (z - t) hzt) (norm_nonneg _) hMρ_nn
      · have hρ0 : ρ t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp only [G, hρ0, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg hMρ_nn hMf_nn) t
    calc ∫ t : ℂ, ‖G z t‖ ≤ ∫ t : ℂ, (closedBall (0 : ℂ) |R₂|).indicator (fun _ ↦ Mρ * Mf) t :=
          integral_mono (hG_int_row z).norm
            ((integrableOn_const isBounded_closedBall.measure_lt_top.ne).integrable_indicator
              measurableSet_closedBall)
            hbd
      _ = volume.real (closedBall (0 : ℂ) |R₂|) * (Mρ * Mf) := by
          rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  rw [integral_integral_swap hG_prod]
  have hshift_int (t : ℂ) :
      ∫ z in D, latticeChar (-k) z * ((ρ t : ℂ) * (f (z - t) : ℂ)) =
        ((ρ t : ℂ) * latticeChar (-k) t) * ∫ w in D, latticeChar (-k) w * (f w : ℂ) := by
    have hsplit (z : ℂ) :
        latticeChar (-k) z * ((ρ t : ℂ) * (f (z - t) : ℂ)) =
          ((ρ t : ℂ) * latticeChar (-k) t) * (latticeChar (-k) (z - t) * (f (z - t) : ℂ)) := by
      have hc : latticeChar (-k) z = latticeChar (-k) (z - t) * latticeChar (-k) t := by
        rw [← latticeChar_add_right]; ring_nf
      rw [hc]; ring
    simp_rw [hsplit]
    rw [integral_const_mul]
    congr 1
    let h : ℂ → ℂ := fun w ↦ latticeChar (-k) w * (f w : ℂ)
    have : MeasurableVAdd Γ ℂ := (inferInstance : MeasurableVAdd Γ.toAddSubgroup ℂ)
    have : VAddInvariantMeasure Γ ℂ volume :=
      (inferInstance : VAddInvariantMeasure Γ.toAddSubgroup ℂ volume)
    have : VAddCommClass ℂ Γ ℂ := ⟨fun a g b ↦ add_left_comm a (g : ℂ) b⟩
    have hFD' : IsAddFundamentalDomain Γ ((-t) +ᵥ D) volume := hFD.vadd_of_comm (-t)
    have heq_img : (fun z ↦ z + (-t)) '' D = (-t) +ᵥ D := by
      ext w; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm (-t)]
    have himg := (measurePreserving_add_right volume (-t)).setIntegral_image_emb
      (measurableEmbedding_addRight (-t)) h D
    rw [heq_img] at himg
    have hfc₁ := fourierCoeffLattice_eq_of_isAddFundamentalDomain hfp.ofReal k.2 hFD
    have hfc₂ := fourierCoeffLattice_eq_of_isAddFundamentalDomain hfp.ofReal k.2 hFD'
    have hin : ∫ w in (-t) +ᵥ D, h w = ∫ w in D, h w :=
      mul_left_cancel₀ (inv_ne_zero hcov) (hfc₂.symm.trans hfc₁)
    rw [show (fun z ↦ h (z - t)) = (fun z ↦ h (z + -t)) from funext fun z ↦ by rw [sub_eq_add_neg]]
    exact himg.symm.trans hin
  dsimp only [G]
  simp_rw [hshift_int, integral_mul_const]
  ring

private theorem invLaplacian_real_c1 {u g : ℂ → ℝ} (hu_cont : Continuous u)
    (hu_per : IsLatticePeriodic Γ u) (hg_cont : Continuous g) (hg_per : IsLatticePeriodic Γ g)
    (hg0 : fourierCoeffLattice Γ (fun z ↦ (g z : ℂ)) 0 = 0)
    (hu_coeff : ∀ k : dualLattice2Pi Γ,
      fourierCoeffLattice Γ (fun z ↦ (u z : ℂ)) k =
        invLaplacianCoeff Γ (fun z ↦ (g z : ℂ)) k) :
    ContDiff ℝ 1 u := by
  let ρB (n : ℕ) : ContDiffBump (0 : ℂ) :=
    ⟨(2 * (n + 1 : ℝ))⁻¹, (n + 1 : ℝ)⁻¹, by positivity, by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]; linarith⟩
  let ρ (n : ℕ) : ℂ → ℝ := (ρB n).normed volume
  let uN (n : ℕ) : ℂ → ℝ := ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u
  let gN (n : ℕ) : ℂ → ℝ := ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hρ_cd (n : ℕ) : ContDiff ℝ ∞ (ρ n) := (ρB n).contDiff_normed
  have hρ_cs (n : ℕ) : HasCompactSupport (ρ n) := (ρB n).hasCompactSupport_normed
  have hΔ_eq (n : ℕ) : Δ (uN n) = gN n := by
    have huN_cd : ContDiff ℝ ∞ (uN n) :=
      (hρ_cs n).contDiff_convolution_left _ (hρ_cd n) hu_cont.locallyIntegrable
    have hgN_cd : ContDiff ℝ ∞ (gN n) :=
      (hρ_cs n).contDiff_convolution_left _ (hρ_cd n) hg_cont.locallyIntegrable
    have huN_per : IsLatticePeriodic Γ (uN n) := isLatticePeriodic_convolution_real hu_per
    have hgN_per : IsLatticePeriodic Γ (gN n) := isLatticePeriodic_convolution_real hg_per
    have hΔ_cd2 : ContDiff ℝ 2 (uN n) := huN_cd.of_le (by simp)
    have hΔ_per : IsLatticePeriodic Γ (fun z ↦ (Δ (uN n) z : ℂ)) := by
      rw [show (fun z ↦ (Δ (uN n) z : ℂ)) =
          (4 : ℂ) • wzDeriv (wzBarDeriv (fun w ↦ (uN n w : ℂ))) from
        funext fun z ↦ by
          rw [laplacian_ofReal_eq_laplacian2D hΔ_cd2 z, laplacian2D_def]; simp]
      exact huN_per.ofReal.wzBarDeriv.wzDeriv.const_smul 4
    have hΔ_cont : Continuous (fun z ↦ (Δ (uN n) z : ℂ)) :=
      Complex.continuous_ofReal.comp hΔ_cd2.continuous_laplacian
    have heqC : (fun z ↦ (Δ (uN n) z : ℂ)) = (fun z ↦ (gN n z : ℂ)) := by
      refine eq_of_fourierCoeffLattice_eq hΔ_cont (Complex.continuous_ofReal.comp hgN_cd.continuous)
        hΔ_per hgN_per.ofReal fun k ↦ ?_
      rw [show (fun z ↦ (Δ (uN n) z : ℂ)) = laplacian2D (fun w ↦ (uN n w : ℂ)) from
        funext (laplacian_ofReal_eq_laplacian2D hΔ_cd2),
        fourierCoeffLattice_laplacian2D (f := fun w ↦ (uN n w : ℂ))
          (Complex.ofRealCLM.contDiff.comp hΔ_cd2) huN_per.ofReal k.2,
        fourierCoeffLattice_convolution_real (hρ_cd n).continuous (hρ_cs n) hu_cont hu_per k,
        fourierCoeffLattice_convolution_real (hρ_cd n).continuous (hρ_cs n) hg_cont hg_per k,
        hu_coeff k]
      by_cases hk0 : k = 0
      · subst hk0; simp [invLaplacianCoeff, hg0]
      · have hkn : ‖(k : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (ZeroMemClass.coe_eq_zero.not.mpr hk0)
        simp only [invLaplacianCoeff, hk0, ↓reduceIte]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hkn]
    exact funext fun z ↦ Complex.ofReal_injective (congrFun heqC z)
  have h_ibp (φ : ℂ → ℝ) (hφ2 : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      ∫ z : ℂ, Δ φ z * u z = ∫ z : ℂ, φ z * g z := by
    let φT : 𝓓((⊤ : Opens ℂ), ℝ) := ⟨φ, hφ2, hφc, Set.subset_univ _⟩
    have h_step (n : ℕ) : ∫ z : ℂ, Δ φ z * uN n z = ∫ z : ℂ, φ z * gN n z := by
      have huN_cd2 : ContDiffOn ℝ 2 (uN n) (⊤ : Opens ℂ) :=
        ((hρ_cs n).contDiff_convolution_left _ (hρ_cd n)
          hu_cont.locallyIntegrable).contDiffOn.of_le (by simp)
      have hφT_coe : (φT : ℂ → ℝ) = φ := rfl
      have h := ContDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
        (μ := volume) huN_cd2 φT
      simpa only [hφT_coe, hΔ_eq n, smul_eq_mul] using h
    have hρ_tend : Tendsto (fun n ↦ (ρB n).rOut) atTop (𝓝 0) := by
      simpa only [ρB, Function.comp_def] using tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h_conv_lim {f : ℂ → ℝ} (hf : Continuous f) (ψ : ℂ → ℝ) (hψc : Continuous ψ)
        (hψs : HasCompactSupport ψ) :
        Tendsto (fun n ↦ ∫ z : ℂ, ψ z * (ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z)
          atTop (𝓝 (∫ z : ℂ, ψ z * f z)) := by
      obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_closedBall 0
      obtain ⟨Mf, hMf⟩ := (isCompact_closedBall (0 : ℂ) (|R| + 1)).exists_bound_of_continuousOn
        hf.continuousOn
      have hMf_nn : 0 ≤ Mf := by
        have h0 := hMf 0 (mem_closedBall_self (add_nonneg (abs_nonneg R) zero_le_one))
        exact (norm_nonneg (f 0)).trans h0
      refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖ψ z‖ * Mf)
        (fun n ↦ (hψc.mul ((hρ_cs n).continuous_convolution_left _ (hρ_cd n).continuous
          hf.locallyIntegrable)).aestronglyMeasurable)
        ((hψc.norm.mul_const Mf).integrable_of_hasCompactSupport
          (hψs.norm.comp_left (g := (· * Mf)) (zero_mul Mf)))
        (fun n ↦ ae_of_all _ fun z ↦ ?_) (ae_of_all _ fun z ↦ ?_)
      · by_cases hz : z ∈ tsupport ψ
        · have hz_ball : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.mp (hR hz)).trans (le_abs_self R)
          have hconv_bd :
              ‖(ρ n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) z‖ ≤ Mf := by
            simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
              Real.norm_eq_abs]
            have hle_int :
                |∫ t : ℂ, ρ n t * f (z - t)| ≤ ∫ t : ℂ, ρ n t * Mf := by
              refine (abs_integral_le_integral_abs).trans
                (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                  (((hρ_cd n).continuous.integrable_of_hasCompactSupport (hρ_cs n)).mul_const Mf)
                  (ae_of_all _ fun t ↦ ?_))
              dsimp only
              by_cases ht : t ∈ Function.support (ρ n)
              · have ht1 : ‖t‖ ≤ 1 := by
                  have ht_out := (ρB n).support_normed_eq.subset ht
                  rw [mem_ball_zero_iff] at ht_out
                  have hro : (ρB n).rOut ≤ 1 := by
                    dsimp only [ρB]
                    exact inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
                  exact ht_out.le.trans hro
                have hzt : z - t ∈ closedBall (0 : ℂ) (|R| + 1) := by
                  rw [mem_closedBall_zero_iff]
                  exact (norm_sub_le z t).trans (add_le_add hz_ball ht1)
                rw [abs_mul, abs_of_nonneg ((ρB n).nonneg_normed t)]
                exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hMf (z - t) hzt)
                  ((ρB n).nonneg_normed t)
              · have hρ0 : ρ n t = 0 := Function.notMem_support.mp ht
                simp [hρ0]
            calc |∫ t : ℂ, ρ n t * f (z - t)| ≤ ∫ t : ℂ, ρ n t * Mf := hle_int
              _ = (∫ t : ℂ, ρ n t) * Mf := integral_mul_const _ _
              _ = Mf := by rw [(ρB n).integral_normed (μ := volume), one_mul]
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hconv_bd (abs_nonneg _)
        · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
          simp [hψ0]
      · exact tendsto_const_nhds.mul
          (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hρ_tend hf z)
    exact tendsto_nhds_unique
      ((h_conv_lim hu_cont (Δ φ) (hφ2.of_le (by simp) : ContDiff ℝ 2 φ).continuous_laplacian
        hφc.laplacian).congr h_step)
      (h_conv_lim hg_cont φ hφ2.continuous hφc)
  rw [contDiff_iff_contDiffAt]
  intro x₀
  let η : ContDiffBump x₀ := ⟨2, 3, by norm_num, by norm_num⟩
  let h : ℂ → ℝ := fun z ↦ -(η z * g z)
  have hh_cont : Continuous h := (η.continuous.mul hg_cont).neg
  have hh_supp : HasCompactSupport h := η.hasCompactSupport.mul_right.neg
  let w : ℂ → ℝ := TauCeti.planarNewtonianKernel ⋆ h
  have hw_c1 : ContDiff ℝ 1 w := by
    have h0 := TauCeti.contDiff_succ_planarNewtonianKernel_convolution (k := 0)
      (contDiff_zero.mpr hh_cont) hh_supp
    simpa using h0
  let Ω : Opens ℂ := ⟨ball x₀ 2, isOpen_ball⟩
  have hw_weak : WeaklyHarmonicOn volume Ω (u - w) := weaklyHarmonicOn_iff.mpr
    ⟨(hu_cont.sub hw_c1.continuous).continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet,
      fun φ ↦ by
        have hΔφc : Continuous (Δ (φ : ℂ → ℝ)) :=
          (φ.contDiff.of_le (by simp) : ContDiff ℝ 2 (φ : ℂ → ℝ)).continuous_laplacian
        have hint1 : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z * u z) :=
          (hΔφc.mul hu_cont).integrable_of_hasCompactSupport φ.hasCompactSupport.laplacian.mul_right
        have hint2 : Integrable (fun z ↦ Δ (φ : ℂ → ℝ) z * w z) :=
          (hΔφc.mul hw_c1.continuous).integrable_of_hasCompactSupport
            φ.hasCompactSupport.laplacian.mul_right
        have hw_pair : ∫ z : ℂ, Δ (φ : ℂ → ℝ) z * w z = ∫ z : ℂ, (φ : ℂ → ℝ) z * g z := by
          rw [TauCeti.integral_laplacian_mul_planarNewtonianKernel_convolution hh_cont hh_supp
            (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, ← integral_neg]
          refine integral_congr_ae (.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
          · have hz_ball : z ∈ closedBall x₀ η.rIn := ball_subset_closedBall (φ.tsupport_subset hz)
            simp [h, η.one_of_mem_closedBall hz_ball]
          · simp [image_eq_zero_of_notMem_tsupport hz]
        simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
        rw [integral_sub hint1 hint2, h_ibp (φ : ℂ → ℝ) φ.contDiff φ.hasCompactSupport, hw_pair,
          sub_self]⟩
  have hharm : HarmonicOnNhd (u - w) Ω :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (hu_cont.sub hw_c1.continuous).continuousOn).mpr
      hw_weak
  have huw_c1 : ContDiffAt ℝ 1 (u - w) x₀ :=
    (hharm x₀ (mem_ball_self two_pos)).1.of_le (by norm_num)
  rw [show u = (u - w) + w by ext z; simp]
  exact huw_c1.add hw_c1.contDiffAt

end EllipticReg

private theorem invLaplacian_c1_of_second_deriv {f g : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (hfp : IsLatticePeriodic Γ f) (hg : Continuous g) (hgp : IsLatticePeriodic Γ g)
    (hg0 : fourierCoeffLattice Γ g 0 = 0)
    (hbound : ∀ k : dualLattice2Pi Γ,
      ‖fourierCoeffLattice Γ g k‖ ≤ (1 / 4 : ℝ) * ‖(k : ℂ)‖ ^ 2 * ‖fourierCoeffLattice Γ f k‖) :
    ContDiff ℝ 1 (invLaplacian Γ g) ∧ IsLatticePeriodic Γ (invLaplacian Γ g) ∧
      ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ (invLaplacian Γ g) k =
        invLaplacianCoeff Γ g k := by
  classical
  have hs0 := summable_fourierCoeffLattice_of_contDiff_two hf hfp
  have hle (k : dualLattice2Pi Γ) :
      ‖invLaplacianCoeff Γ g k‖ ≤ (1 / 4 : ℝ) * ‖fourierCoeffLattice Γ f k‖ := by
    by_cases hk0 : k = 0
    · simp [invLaplacianCoeff, hk0]
    · have hkn : ‖(k : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (ZeroMemClass.coe_eq_zero.not.mpr hk0)
      simp only [invLaplacianCoeff, hk0, ↓reduceIte, norm_mul, norm_neg, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact ((mul_le_mul_of_nonneg_left (hbound k) (by positivity)).trans_eq
        (by field_simp [pow_ne_zero 2 hkn]))
  have hs_coeff : Summable (fun k : dualLattice2Pi Γ ↦ ‖invLaplacianCoeff Γ g k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hs0.mul_left (1 / 4))
  have hc0 := contDiff_nat_latticeFourierSeries (m := 0) fun j hj ↦ by
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simpa using hs_coeff
  rw [← invLaplacian_eq_latticeFourierSeries] at hc0
  set U := invLaplacian Γ g
  have hU_cont : Continuous U := hc0.1.continuous
  have hU_per : IsLatticePeriodic Γ U := hc0.2.1
  have hU_coeff : ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ U k = invLaplacianCoeff Γ g k :=
    hc0.2.2
  have hre_0 : fourierCoeffLattice Γ (fun z ↦ ((g z).re : ℂ)) 0 = 0 := by
    rw [fourierCoeffLattice_re_apply hg, neg_zero]
    have hg0' : fourierCoeffLattice Γ g 0 = 0 := hg0
    simp [hg0']
  have him_0 : fourierCoeffLattice Γ (fun z ↦ ((g z).im : ℂ)) 0 = 0 := by
    rw [fourierCoeffLattice_im_apply hg, neg_zero]
    have hg0' : fourierCoeffLattice Γ g 0 = 0 := hg0
    simp [hg0']
  have hre_coeff (k : dualLattice2Pi Γ) :
      fourierCoeffLattice Γ (fun z ↦ ((U z).re : ℂ)) k =
        invLaplacianCoeff Γ (fun z ↦ ((g z).re : ℂ)) k := by
    rw [fourierCoeffLattice_re_apply hU_cont, hU_coeff k, ← Submodule.coe_neg, hU_coeff (-k)]
    by_cases hk0 : k = 0
    · subst hk0; simp [invLaplacianCoeff]
    · have hnk0 : (-k) ≠ 0 := neg_ne_zero.mpr hk0
      simp only [invLaplacianCoeff, hk0, hnk0, ↓reduceIte, fourierCoeffLattice_re_apply hg,
        Submodule.coe_neg, norm_neg, map_mul, map_neg, conj_ofReal]
      ring
  have him_coeff (k : dualLattice2Pi Γ) :
      fourierCoeffLattice Γ (fun z ↦ ((U z).im : ℂ)) k =
        invLaplacianCoeff Γ (fun z ↦ ((g z).im : ℂ)) k := by
    rw [fourierCoeffLattice_im_apply hU_cont, hU_coeff k, ← Submodule.coe_neg, hU_coeff (-k)]
    by_cases hk0 : k = 0
    · subst hk0; simp [invLaplacianCoeff]
    · have hnk0 : (-k) ≠ 0 := neg_ne_zero.mpr hk0
      simp only [invLaplacianCoeff, hk0, hnk0, ↓reduceIte, fourierCoeffLattice_im_apply hg,
        Submodule.coe_neg, norm_neg, map_mul, map_neg, conj_ofReal]
      ring
  have hre_c1 : ContDiff ℝ 1 (fun z ↦ (U z).re) :=
    invLaplacian_real_c1 (Complex.continuous_re.comp hU_cont)
      (isLatticePeriodic_iff.mpr fun γ hγ z ↦
        congrArg Complex.re (isLatticePeriodic_iff.mp hU_per γ hγ z))
      (Complex.continuous_re.comp hg)
      (isLatticePeriodic_iff.mpr fun γ hγ z ↦
        congrArg Complex.re (isLatticePeriodic_iff.mp hgp γ hγ z))
      hre_0 hre_coeff
  have him_c1 : ContDiff ℝ 1 (fun z ↦ (U z).im) :=
    invLaplacian_real_c1 (Complex.continuous_im.comp hU_cont)
      (isLatticePeriodic_iff.mpr fun γ hγ z ↦
        congrArg Complex.im (isLatticePeriodic_iff.mp hU_per γ hγ z))
      (Complex.continuous_im.comp hg)
      (isLatticePeriodic_iff.mpr fun γ hγ z ↦
        congrArg Complex.im (isLatticePeriodic_iff.mp hgp γ hγ z))
      him_0 him_coeff
  have hU_c1 : ContDiff ℝ 1 U := by
    rw [show U = fun z ↦ ((U z).re : ℂ) + ((U z).im : ℂ) * Complex.I by
      ext z; exact (Complex.re_add_im (U z)).symm]
    exact (Complex.ofRealCLM.contDiff.comp hre_c1).add
      ((Complex.ofRealCLM.contDiff.comp him_c1).mul contDiff_const)
  exact ⟨hU_c1, hU_per, hU_coeff⟩

private theorem invLaplacian_wzDeriv_two_c1 {Λ : ℂ → ℂ} (hΛ2 : ContDiff ℝ 2 Λ)
    (hΛp : IsLatticePeriodic Γ Λ) :
    ContDiff ℝ 1 (invLaplacian Γ (wzDeriv (wzDeriv Λ))) ∧
      IsLatticePeriodic Γ (invLaplacian Γ (wzDeriv (wzDeriv Λ))) ∧
      ∀ k : dualLattice2Pi Γ, fourierCoeffLattice Γ (invLaplacian Γ (wzDeriv (wzDeriv Λ))) k =
        invLaplacianCoeff Γ (wzDeriv (wzDeriv Λ)) k :=
  invLaplacian_c1_of_second_deriv hΛ2 hΛp
    (contDiff_wzDeriv (contDiff_wzDeriv hΛ2 (m := 1) (by norm_num))
      (m := 0) (by norm_num)).continuous
    hΛp.wzDeriv.wzDeriv
    (by rw [fourierCoeffLattice_wzDeriv_two hΛ2 hΛp (zero_mem _)]; simp)
    fun k ↦ by rw [fourierCoeffLattice_wzDeriv_two hΛ2 hΛp k.2]; simp

private theorem invLaplacian_wzBarDeriv_two_c1 {Λ : ℂ → ℂ} (hΛ2 : ContDiff ℝ 2 Λ)
    (hΛp : IsLatticePeriodic Γ Λ) :
    ContDiff ℝ 1 (invLaplacian Γ (wzBarDeriv (wzBarDeriv Λ))) ∧
      IsLatticePeriodic Γ (invLaplacian Γ (wzBarDeriv (wzBarDeriv Λ))) ∧
      ∀ k : dualLattice2Pi Γ,
        fourierCoeffLattice Γ (invLaplacian Γ (wzBarDeriv (wzBarDeriv Λ))) k =
          invLaplacianCoeff Γ (wzBarDeriv (wzBarDeriv Λ)) k :=
  invLaplacian_c1_of_second_deriv hΛ2 hΛp
    (contDiff_wzBarDeriv (contDiff_wzBarDeriv hΛ2 (m := 1) (by norm_num))
      (m := 0) (by norm_num)).continuous
    hΛp.wzBarDeriv.wzBarDeriv
    (by rw [fourierCoeffLattice_wzBarDeriv_two hΛ2 hΛp (zero_mem _)]; simp)
    fun k ↦ by rw [fourierCoeffLattice_wzBarDeriv_two hΛ2 hΛp k.2]; simp

/-- Equivalence of the nonlocal Wirtinger equation and the quadratic Fourier Killing system for
`C²` `Γ`-periodic real functions, under `a = (a₁ + i a₂) / 4` and `c = c₁ + i c₂`. -/
theorem satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem {lam : ℂ → ℝ}
    (hlam : ContDiff ℝ 2 lam) (hper : IsLatticePeriodic Γ lam) (a₁ a₂ c₁ c₂ : ℝ) :
    SatisfiesPseudodiffKillingEq Γ (((a₁ : ℂ) + Complex.I * a₂) / 4) ((c₁ : ℂ) + Complex.I * c₂)
        lam ↔
      SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam := by
  classical
  set Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
  set a : ℂ := ((a₁ : ℂ) + Complex.I * a₂) / 4; set c : ℂ := (c₁ : ℂ) + Complex.I * c₂
  have hΛ3 : ContDiff ℝ 2 Λ := Complex.ofRealCLM.contDiff.comp hlam
  have hΛp : IsLatticePeriodic Γ Λ := hper.ofReal
  have hU := invLaplacian_wzDeriv_two_c1 hΛ3 hΛp
  have hUb := invLaplacian_wzBarDeriv_two_c1 hΛ3 hΛp
  set U := invLaplacian Γ (wzDeriv (wzDeriv Λ))
  set Ub := invLaplacian Γ (wzBarDeriv (wzBarDeriv Λ))
  set P : ℂ → ℂ := fun w ↦ Λ w * (c * U w + a)
  set Q : ℂ → ℂ := fun w ↦ Λ w * (conj c * Ub w + conj a)
  have hΛ1 : ContDiff ℝ 1 Λ := hΛ3.of_le (by norm_num)
  have hP1 : ContDiff ℝ 1 P := hΛ1.mul ((contDiff_const.mul hU.1).add contDiff_const)
  have hQ1 : ContDiff ℝ 1 Q := hΛ1.mul ((contDiff_const.mul hUb.1).add contDiff_const)
  have hPp : IsLatticePeriodic Γ P :=
    hΛp.fun_mul ((hU.2.1.const_smul c).fun_add (isLatticePeriodic_const Γ a))
  have hQp : IsLatticePeriodic Γ Q :=
    hΛp.fun_mul ((hUb.2.1.const_smul (conj c)).fun_add (isLatticePeriodic_const Γ (conj a)))
  set LHS : ℂ → ℂ := wzDeriv P + wzBarDeriv Q
  have hLHS_cont : Continuous LHS :=
    (contDiff_wzDeriv hP1 (by norm_num) : ContDiff ℝ 0 _).continuous.add
      (contDiff_wzBarDeriv hQ1 (by norm_num) : ContDiff ℝ 0 _).continuous
  have hLHS_per : IsLatticePeriodic Γ LHS := hPp.wzDeriv.add hQp.wzBarDeriv
  have hsub_mul {V : ℂ → ℂ} (hVc : Continuous V) (hVp : IsLatticePeriodic Γ V)
      (hV0 : fourierCoeffLattice Γ V (0 : dualLattice2Pi Γ) = 0) (n : dualLattice2Pi Γ) :
      HasSum (fun k : {k : dualLattice2Pi Γ // k ≠ 0} ↦
        fourierCoeffLattice Γ V k.1 * fourierCoeffLattice Γ Λ (n.1 - k.1.1))
        (fourierCoeffLattice Γ (V * Λ) n) :=
    (hasSum_subtype_iff_of_support_subset (s := {k : dualLattice2Pi Γ | k ≠ 0}) fun k hk ↦ by
      by_contra hk0; simp only [Set.mem_ofPred_eq, not_not] at hk0
      exact hk (by dsimp only; rw [hk0, hV0, zero_mul])).mpr
      (hasSum_fourierCoeffLattice_mul hVc hΛ1.continuous hVp hΛp n)
  have hkey (n : dualLattice2Pi Γ) :
      HasSum (fun k : {k : dualLattice2Pi Γ // k ≠ 0} ↦
          (fourierKillingKernel c₁ c₂ n.1 k.1.1 : ℂ) *
            fourierCoeffLattice Γ Λ k.1.1 * fourierCoeffLattice Γ Λ (n.1 - k.1.1))
        (((a₁ * n.1.re + a₂ * n.1.im : ℝ) : ℂ) * fourierCoeffLattice Γ Λ n.1 +
          4 * Complex.I * fourierCoeffLattice Γ LHS n.1) := by
    have hmulU := hsub_mul hU.1.continuous hU.2.1 (by rw [hU.2.2 0]; simp [invLaplacianCoeff]) n
    have hmulUb := hsub_mul hUb.1.continuous hUb.2.1 (by rw [hUb.2.2 0]; simp [invLaplacianCoeff]) n
    have hLHS_coeff : fourierCoeffLattice Γ LHS n =
        Complex.I / 2 * conj n.1 * (c * fourierCoeffLattice Γ (U * Λ) n +
          a * fourierCoeffLattice Γ Λ n) +
        Complex.I / 2 * n.1 * (conj c * fourierCoeffLattice Γ (Ub * Λ) n +
          conj a * fourierCoeffLattice Γ Λ n) := by
      rw [fourierCoeffLattice_add (contDiff_wzDeriv hP1 (by norm_num) : ContDiff ℝ 0 _).continuous
        (contDiff_wzBarDeriv hQ1 (by norm_num) : ContDiff ℝ 0 _).continuous,
        fourierCoeffLattice_wzDeriv hP1 hPp n.2, fourierCoeffLattice_wzBarDeriv hQ1 hQp n.2,
        show P = c • (U * Λ) + a • Λ by ext w; simp [P]; ring,
        show Q = conj c • (Ub * Λ) + conj a • Λ by ext w; simp [Q]; ring,
        fourierCoeffLattice_add ((hU.1.continuous.mul hΛ1.continuous).const_smul c)
          (hΛ1.continuous.const_smul a),
        fourierCoeffLattice_add ((hUb.1.continuous.mul hΛ1.continuous).const_smul (conj c))
          (hΛ1.continuous.const_smul (conj a)),
        fourierCoeffLattice_smul, fourierCoeffLattice_smul,
        fourierCoeffLattice_smul, fourierCoeffLattice_smul]
    refine hasSum_congr_fun_sum
      ((hmulU.mul_left (4 * Complex.I * (Complex.I / 2 * conj n.1 * c))).add
        (hmulUb.mul_left (4 * Complex.I * (Complex.I / 2 * n.1 * conj c)))) ?_ ?_
    · intro k; rw [hU.2.2 k.1, hUb.2.2 k.1]
      simp only [invLaplacianCoeff, k.2, ↓reduceIte,
        fourierCoeffLattice_wzDeriv_two (hΛ3.of_le (by norm_num)) hΛp k.1.2,
        fourierCoeffLattice_wzBarDeriv_two (hΛ3.of_le (by norm_num)) hΛp k.1.2]
      have hkn : ‖(k.1 : ℂ)‖ ^ 2 = k.1.1.re ^ 2 + k.1.1.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      suffices hkern :
          4 * Complex.I * (Complex.I / 2 * conj n.1 * c) *
              ((-(‖(k.1 : ℂ)‖ ^ 2)⁻¹ : ℂ) * (-(1 / 4 : ℂ) * conj k.1.1 ^ 2)) +
            4 * Complex.I * (Complex.I / 2 * n.1 * conj c) *
              ((-(‖(k.1 : ℂ)‖ ^ 2)⁻¹ : ℂ) * (-(1 / 4 : ℂ) * k.1.1 ^ 2)) =
          (fourierKillingKernel c₁ c₂ n.1 k.1.1 : ℂ) by
        linear_combination fourierCoeffLattice Γ Λ k.1.1 *
          fourierCoeffLattice Γ Λ (n.1 - k.1.1) * hkern
      have hpoly :
          4 * Complex.I * (Complex.I / 2 * conj n.1 * c) * (-(1 / 4 : ℂ) * conj k.1.1 ^ 2) +
            4 * Complex.I * (Complex.I / 2 * n.1 * conj c) * (-(1 / 4 : ℂ) * k.1.1 ^ 2) =
          -((c₁ * (-n.1.re * k.1.1.re ^ 2 + 2 * n.1.im * k.1.1.re * k.1.1.im +
              n.1.re * k.1.1.im ^ 2) +
            c₂ * (-n.1.im * k.1.1.re ^ 2 - 2 * n.1.re * k.1.1.re * k.1.1.im +
              n.1.im * k.1.1.im ^ 2) : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [c, sq, div_eq_mul_inv] <;> ring
      rw [hkn, ofReal_inv, fourierKillingKernel_def, ofReal_div, div_eq_mul_inv]
      linear_combination (-((k.1.1.re ^ 2 + k.1.1.im ^ 2 : ℝ) : ℂ)⁻¹) * hpoly
    · rw [hLHS_coeff]
      have ha_conj : conj a = ((a₁ : ℂ) - Complex.I * a₂) * (4 : ℂ)⁻¹ := by
        dsimp only [a]; rw [div_eq_mul_inv, map_mul, map_add, conj_ofReal, map_mul, conj_I,
          conj_ofReal, neg_mul, ← sub_eq_add_neg, map_inv₀, map_ofNat]
      suffices hlin :
          4 * Complex.I * (Complex.I / 2 * conj n.1 * a + Complex.I / 2 * n.1 * conj a) +
            ((a₁ * n.1.re + a₂ * n.1.im : ℝ) : ℂ) = 0 by
        linear_combination -fourierCoeffLattice Γ Λ n.1 * hlin
      rw [ha_conj]; dsimp only [a]
      apply Complex.ext
      · simp [div_eq_mul_inv]; ring
      · simp [div_eq_mul_inv]
  have hLHS_iff : SatisfiesPseudodiffKillingEq Γ a c lam ↔
      ∀ n : dualLattice2Pi Γ, fourierCoeffLattice Γ LHS n = 0 :=
    ⟨fun h n ↦ by rw [show LHS = 0 from funext h]; simp,
      fun h z ↦ congrFun (eq_zero_of_fourierCoeffLattice_eq_zero hLHS_cont hLHS_per h) z⟩
  rw [hLHS_iff, satisfiesFourierKillingSystem_def]
  refine forall_congr' fun n ↦ ⟨fun h0 ↦ by simpa [h0] using hkey n, fun hs ↦ ?_⟩
  have hmul : 4 * Complex.I * fourierCoeffLattice Γ LHS n.1 = 0 := by
    linear_combination -(hs.unique (hkey n))
  exact (mul_eq_zero.mp hmul).resolve_left (by simp [Complex.I_ne_zero])

/-- Every one-dimensional periodic smooth function solves both the quadratic Fourier Killing system
and the nonlocal Wirtinger equation for suitable constants with `(c₁, c₂) ≠ (0, 0)`. -/
theorem exists_killing_params_of_isOneDimensionalPeriodic {lam : ℂ → ℝ}
    (h1D : IsOneDimensionalPeriodic Γ lam) :
    ∃ a₁ a₂ c₁ c₂ : ℝ, (c₁, c₂) ≠ (0, 0) ∧
      SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam ∧
      SatisfiesPseudodiffKillingEq Γ (((a₁ : ℂ) + Complex.I * a₂) / 4) ((c₁ : ℂ) + Complex.I * c₂)
        lam := by
  obtain ⟨hPer, μ, α, β, hμ, hlam⟩ := isOneDimensionalPeriodic_iff.mp h1D
  have hSmooth : ContDiff ℝ ∞ lam := by
    rw [funext hlam]
    exact hμ.comp ((contDiff_const.mul Complex.reCLM.contDiff).add
      (contDiff_const.mul Complex.imCLM.contDiff))
  obtain ⟨L, hL1, hSpec⟩ :=
    (isOneDimensionalPeriodic_iff_spectrum_subset_line hSmooth hPer).mp h1D
  obtain ⟨w₀, hw₀_ne, hw₀_span⟩ := finrank_eq_one_iff'.mp hL1
  have hw_ne : (w₀ : ℂ) ≠ 0 := ZeroMemClass.coe_eq_zero.not.mpr hw₀_ne
  set α : ℝ := (w₀ : ℂ).re; set β : ℝ := (w₀ : ℂ).im
  set c₁ : ℝ := (3 * α ^ 2 - β ^ 2) * β; set c₂ : ℝ := -(α ^ 2 - 3 * β ^ 2) * α
  have hc_ne : (c₁, c₂) ≠ (0, 0) := fun h0 ↦ by
    have hsq_pos : 0 < α ^ 2 + β ^ 2 := by
      rw [show α ^ 2 + β ^ 2 = Complex.normSq (w₀ : ℂ) by
        dsimp only [α, β]; rw [Complex.normSq_apply]; ring]
      exact Complex.normSq_pos.mpr hw_ne
    have hcube : c₁ ^ 2 + c₂ ^ 2 = (α ^ 2 + β ^ 2) ^ 3 := by dsimp only [c₁, c₂]; ring
    rw [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2] at hcube; linarith [pow_pos hsq_pos 3]
  have hsys : SatisfiesFourierKillingSystem Γ 0 0 c₁ c₂ lam := fun n ↦ by
    set Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
    have hterm (k : {k : dualLattice2Pi Γ // k ≠ 0}) :
        (fourierKillingKernel c₁ c₂ n.1 k.1.1 : ℂ) *
          fourierCoeffLattice Γ Λ k.1.1 * fourierCoeffLattice Γ Λ (n.1 - k.1.1) = 0 := by
      by_cases hk0 : fourierCoeffLattice Γ Λ k.1.1 = 0
      · simp [hk0]
      · by_cases hnk0 : fourierCoeffLattice Γ Λ (n.1 - k.1.1) = 0
        · simp [hnk0]
        · have hkL : k.1.1 ∈ L := hSpec (mem_latticeSpectrum_iff.mpr ⟨k.1.2, hk0⟩)
          have hnkL : n.1 - k.1.1 ∈ L :=
            hSpec (mem_latticeSpectrum_iff.mpr ⟨Submodule.sub_mem _ n.2 k.1.2, hnk0⟩)
          have hnL : n.1 ∈ L := by simpa using L.add_mem hkL hnkL
          obtain ⟨s, hs⟩ := hw₀_span ⟨k.1.1, hkL⟩; obtain ⟨t, ht⟩ := hw₀_span ⟨n.1, hnL⟩
          have hks : k.1.1 = (s : ℂ) * (w₀ : ℂ) := by
            simpa [real_smul] using (congrArg Subtype.val hs).symm
          have hnt : n.1 = (t : ℂ) * (w₀ : ℂ) := by
            simpa [real_smul] using (congrArg Subtype.val ht).symm
          have hkern0 : fourierKillingKernel c₁ c₂ n.1 k.1.1 = 0 := by
            rw [fourierKillingKernel_def, hks, hnt]
            simp only [mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
            dsimp only [c₁, c₂, α, β]; rw [div_eq_zero_iff]; left; ring
          simp [hkern0]
    simp [hterm]
  exact ⟨0, 0, c₁, c₂, hc_ne, hsys,
    (satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
      (hSmooth.of_le (by simp)) hPer 0 0 c₁ c₂).mpr hsys⟩

end WithLattice

/-! ### Integer-indexed Fourier Killing system -/

/-- Up to rotation and homothety `w ≠ 0`, every dual lattice `dualLattice2Pi Γ` admits a `ℤ`-basis
`(e 0, e 1) = (w, w * (b + d * I))` with `0 ≤ b < 1` and `0 < d`. -/
theorem exists_normalized_basis_dualLattice2Pi (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] :
    ∃ (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ)) (w : ℂ) (b d : ℝ),
      w ≠ 0 ∧ 0 ≤ b ∧ b < 1 ∧ 0 < d ∧
        (e 0 : ℂ) = w ∧ (e 1 : ℂ) = w * ((b : ℂ) + (d : ℂ) * Complex.I) := by
  let e₀ := dualLatticeBasis (stdBasis Γ)
  let β := e₀.ofZLatticeBasis ℝ (dualLattice2Pi Γ)
  set w : ℂ := β 0
  have hw : w ≠ 0 := β.ne_zero 0
  set τ₀ : ℂ := β 1 / w
  have hτ_im : τ₀.im ≠ 0 := fun him0 ↦ by
    have hb1 : β 1 = τ₀.re • β 0 := by
      rw [real_smul, show (τ₀.re : ℂ) = τ₀ from Complex.ext rfl (by simp [him0]),
        div_mul_cancel₀ _ hw]
    have hr := congrArg (fun x ↦ β.repr x 1) hb1
    rw [map_smul] at hr; simp [β.repr_self] at hr
  set s : ℤ := if 0 < τ₀.im then 1 else -1
  have hs2 : s * s = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hd_pos : 0 < (s : ℝ) * τ₀.im := by
    dsimp only [s]; split_ifs with h
    · simp [h]
    · push Not at h; have := lt_of_le_of_ne h hτ_im; simp; linarith
  set m : ℤ := ⌊(s : ℝ) * τ₀.re⌋
  let M : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x ↦ ![x 0 - m * x 1, s * x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      invFun := fun y ↦ ![y 0 + m * s * y 1, s * y 1]
      left_inv := fun x ↦ by
        ext i; fin_cases i <;> simp
        · linear_combination m * x 1 * hs2
        · linear_combination x 1 * hs2
      right_inv := fun y ↦ by
        ext i; fin_cases i <;> simp
        · ring
        · linear_combination y 1 * hs2 }
  let e := e₀.map (e₀.equivFun.trans (M.trans e₀.equivFun.symm))
  set b : ℝ := Int.fract ((s : ℝ) * τ₀.re)
  set d : ℝ := (s : ℝ) * τ₀.im
  have he0_coe (i : Fin 2) : (e₀ i : ℂ) = β i := (e₀.ofZLatticeBasis_apply ℝ _ i).symm
  refine ⟨e, w, b, d, hw, Int.fract_nonneg _, Int.fract_lt_one _, hd_pos, ?_, ?_⟩
  · change (e₀.equivFun.symm (M (e₀.equivFun (e₀ 0))) : ℂ) = w
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, Fin.sum_univ_two]
    simp [M, he0_coe, w]
  · change (e₀.equivFun.symm (M (e₀.equivFun (e₀ 1))) : ℂ) = _
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, Fin.sum_univ_two]
    simp only [M, Basis.equivFun_self, Fin.isValue, one_ne_zero, ↓reduceIte, zero_sub, mul_one,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, SetLike.val_smul, he0_coe, zsmul_eq_mul]
    have hβ1 : β 1 = τ₀ * w := (div_mul_cancel₀ _ hw).symm
    rw [hβ1, show b = (s : ℝ) * τ₀.re - m from rfl]
    apply Complex.ext <;> simp [w, d] <;> ring

/-- First basis component `ψ₁(n₁, n₂; k₁, k₂; b, d)` of the integer-coordinate Fourier kernel. -/
noncomputable def psi1Kernel (n₁ n₂ k₁ k₂ : ℤ) (b d : ℝ) : ℝ :=
  d * (n₂ * k₁ ^ 2 + 2 * (n₁ + 2 * b * n₂) * k₁ * k₂ +
      (2 * b * n₁ + (3 * b ^ 2 - d ^ 2) * n₂) * k₂ ^ 2) /
    ((k₁ + b * k₂) ^ 2 + d ^ 2 * k₂ ^ 2)

/-- Unfolding lemma for `psi1Kernel`. -/
theorem psi1Kernel_def (n₁ n₂ k₁ k₂ : ℤ) (b d : ℝ) :
    psi1Kernel n₁ n₂ k₁ k₂ b d =
      d * (n₂ * k₁ ^ 2 + 2 * (n₁ + 2 * b * n₂) * k₁ * k₂ +
          (2 * b * n₁ + (3 * b ^ 2 - d ^ 2) * n₂) * k₂ ^ 2) /
        ((k₁ + b * k₂) ^ 2 + d ^ 2 * k₂ ^ 2) := by rfl

/-- Second basis component `ψ₂(n₁, n₂; k₁, k₂; b, d)` of the integer-coordinate Fourier kernel. -/
noncomputable def psi2Kernel (n₁ n₂ k₁ k₂ : ℤ) (b d : ℝ) : ℝ :=
  (-(n₁ + b * n₂) * k₁ ^ 2 + 2 * (-b * n₁ + (d ^ 2 - b ^ 2) * n₂) * k₁ * k₂ +
      ((d ^ 2 - b ^ 2) * n₁ + b * (3 * d ^ 2 - b ^ 2) * n₂) * k₂ ^ 2) /
    ((k₁ + b * k₂) ^ 2 + d ^ 2 * k₂ ^ 2)

/-- Unfolding lemma for `psi2Kernel`. -/
theorem psi2Kernel_def (n₁ n₂ k₁ k₂ : ℤ) (b d : ℝ) :
    psi2Kernel n₁ n₂ k₁ k₂ b d =
      (-(n₁ + b * n₂) * k₁ ^ 2 + 2 * (-b * n₁ + (d ^ 2 - b ^ 2) * n₂) * k₁ * k₂ +
          ((d ^ 2 - b ^ 2) * n₁ + b * (3 * d ^ 2 - b ^ 2) * n₂) * k₂ ^ 2) /
        ((k₁ + b * k₂) ^ 2 + d ^ 2 * k₂ ^ 2) := by rfl

/-- Combined integer-coordinate kernel `ψ = c₁ ψ₁ + c₂ ψ₂`. -/
noncomputable def psiKernel (n₁ n₂ k₁ k₂ : ℤ) (c₁ c₂ b d : ℝ) : ℝ :=
  c₁ * psi1Kernel n₁ n₂ k₁ k₂ b d + c₂ * psi2Kernel n₁ n₂ k₁ k₂ b d

/-- Unfolding lemma for `psiKernel`. -/
theorem psiKernel_def (n₁ n₂ k₁ k₂ : ℤ) (c₁ c₂ b d : ℝ) :
    psiKernel n₁ n₂ k₁ k₂ c₁ c₂ b d =
      c₁ * psi1Kernel n₁ n₂ k₁ k₂ b d + c₂ * psi2Kernel n₁ n₂ k₁ k₂ b d := by rfl

/-- Integer-coordinate form of the quadratic Fourier Killing system for `lamCheck : ℤ × ℤ → ℂ`. -/
def SatisfiesIntFourierKillingSystem (b d a₁ a₂ c₁ c₂ : ℝ) (lamCheck : ℤ × ℤ → ℂ) : Prop :=
  ∀ n : ℤ × ℤ,
    HasSum (fun k : {k : ℤ × ℤ // k ≠ (0, 0)} ↦
        (psiKernel n.1 n.2 k.1.1 k.1.2 c₁ c₂ b d : ℂ) *
          lamCheck k.1 * lamCheck (n.1 - k.1.1, n.2 - k.1.2))
      (((a₁ * n.1 + a₂ * n.2 : ℝ) : ℂ) * lamCheck n)

/-- Unfolding lemma for `SatisfiesIntFourierKillingSystem`. -/
theorem satisfiesIntFourierKillingSystem_def (b d a₁ a₂ c₁ c₂ : ℝ) (lamCheck : ℤ × ℤ → ℂ) :
    SatisfiesIntFourierKillingSystem b d a₁ a₂ c₁ c₂ lamCheck =
      ∀ n : ℤ × ℤ,
        HasSum (fun k : {k : ℤ × ℤ // k ≠ (0, 0)} ↦
            (psiKernel n.1 n.2 k.1.1 k.1.2 c₁ c₂ b d : ℂ) *
              lamCheck k.1 * lamCheck (n.1 - k.1.1, n.2 - k.1.2))
          (((a₁ * n.1 + a₂ * n.2 : ℝ) : ℂ) * lamCheck n) := by rfl

/-- Algebraic identity relating `fourierKillingKernel` at `n₁ + (b + i d) n₂`, `k₁ + (b + i d) k₂`
to `psiKernel` with constants `(-c₂, c₁)`. -/
theorem fourierKillingKernel_eq_psiKernel (n₁ n₂ k₁ k₂ : ℤ) (c₁ c₂ b d : ℝ) :
    fourierKillingKernel c₁ c₂
        (((n₁ : ℝ) + b * n₂ : ℝ) + ((d * n₂ : ℝ) : ℂ) * Complex.I)
        (((k₁ : ℝ) + b * k₂ : ℝ) + ((d * k₂ : ℝ) : ℂ) * Complex.I) =
      psiKernel n₁ n₂ k₁ k₂ (-c₂) c₁ b d := by
  rw [fourierKillingKernel_def, psiKernel_def, psi1Kernel_def, psi2Kernel_def]
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]; ring

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- Equivalence of `SatisfiesFourierKillingSystem` and `SatisfiesIntFourierKillingSystem` when
`e 0 = 1, e 1 = b + i d` form a `ℤ`-basis of `dualLattice2Pi Γ`. -/
theorem satisfiesFourierKillingSystem_iff_int (e : Module.Basis (Fin 2) ℤ (dualLattice2Pi Γ))
    {b d : ℝ} (he0 : (e 0 : ℂ) = 1) (he1 : (e 1 : ℂ) = (b : ℂ) + (d : ℂ) * Complex.I)
    (a₁ a₂ c₁ c₂ : ℝ) (lam : ℂ → ℝ) :
    SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam ↔
      SatisfiesIntFourierKillingSystem b d a₁ (b * a₁ + d * a₂) (-c₂) c₁
        (fun p : ℤ × ℤ ↦ fourierCoeffLattice Γ (fun z ↦ (lam z : ℂ))
          (((p.1 : ℝ) + b * p.2 : ℝ) + ((d * p.2 : ℝ) : ℂ) * Complex.I)) := by
  let nodePt (p : ℤ × ℤ) : ℂ := (((p.1 : ℝ) + b * p.2 : ℝ) + ((d * p.2 : ℝ) : ℂ) * Complex.I)
  let φ : (ℤ × ℤ) ≃ dualLattice2Pi Γ := (finTwoArrowEquiv ℤ).symm.trans e.equivFun.symm.toEquiv
  have hφ0 : φ (0, 0) = 0 := by
    apply e.equivFun.injective
    simp only [φ, Equiv.trans_apply, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply,
      map_zero]; ext i; fin_cases i <;> rfl
  have hφ_val (p : ℤ × ℤ) : (φ p : ℂ) = nodePt p := by
    change (e.equivFun.symm ((finTwoArrowEquiv ℤ).symm p) : ℂ) = nodePt p
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum, Fin.sum_univ_two, SetLike.val_smul,
      SetLike.val_smul, he0, he1]
    simp only [finTwoArrowEquiv_symm_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zsmul_eq_mul, nodePt]; push_cast; ring
  let eqvNz : {k : ℤ × ℤ // k ≠ (0, 0)} ≃ {k : dualLattice2Pi Γ // k ≠ 0} :=
    { toFun := fun k ↦ ⟨φ k.1, fun h0 ↦ k.2 (φ.injective (h0.trans hφ0.symm))⟩
      invFun := fun k ↦ ⟨φ.symm k.1, fun h0 ↦ k.2 (by rw [← φ.apply_symm_apply k.1, h0, hφ0])⟩
      left_inv := fun k ↦ Subtype.ext (φ.symm_apply_apply k.1)
      right_inv := fun k ↦ Subtype.ext (φ.apply_symm_apply k.1) }
  have hnode_sub (n k : ℤ × ℤ) : nodePt n - nodePt k = nodePt (n.1 - k.1, n.2 - k.2) := by
    simp only [nodePt]; push_cast; ring
  have hsum_rhs (n : ℤ × ℤ) :
      ((a₁ * (nodePt n).re + a₂ * (nodePt n).im : ℝ) : ℂ) =
        ((a₁ * n.1 + (b * a₁ + d * a₂) * n.2 : ℝ) : ℂ) := by
    simp only [nodePt, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]; push_cast; ring
  have heqv_val (k : {k : ℤ × ℤ // k ≠ (0, 0)}) : ((eqvNz k).1 : ℂ) = nodePt k.1 := hφ_val k.1
  refine ⟨fun h n ↦ hasSum_congr_fun_sum (eqvNz.hasSum_iff.mpr (h (φ n))) (fun k ↦ ?_) ?_,
    fun h m ↦ ?_⟩
  · dsimp only [Function.comp_apply]
    rw [hφ_val n, heqv_val k, hnode_sub, fourierKillingKernel_eq_psiKernel]
  · rw [hφ_val n, hsum_rhs n]
  · refine (φ.apply_symm_apply m) ▸ eqvNz.hasSum_iff.mp (hasSum_congr_fun_sum (h (φ.symm m))
      (fun k ↦ ?_) ?_)
    · dsimp only [Function.comp_apply]
      rw [hφ_val (φ.symm m), heqv_val k, hnode_sub, fourierKillingKernel_eq_psiKernel]
    · rw [hφ_val (φ.symm m), hsum_rhs (φ.symm m)]

end WithLattice

/-! ### Constant-shift invariance and three-line spectral theorems -/

/-- The third-order linear Wirtinger PDE `c ∂_z³ lam + conj c ∂_{z̄}³ lam = 0`. -/
def SatisfiesThirdOrderWirtingerEq (c : ℂ) (lam : ℂ → ℝ) : Prop :=
  ∀ z : ℂ,
    c * wzDeriv (wzDeriv (wzDeriv (fun w ↦ (lam w : ℂ)))) z +
      conj c * wzBarDeriv (wzBarDeriv (wzBarDeriv (fun w ↦ (lam w : ℂ)))) z = 0

/-- Unfolding lemma for `SatisfiesThirdOrderWirtingerEq`. -/
theorem satisfiesThirdOrderWirtingerEq_def (c : ℂ) (lam : ℂ → ℝ) :
    SatisfiesThirdOrderWirtingerEq c lam =
      ∀ z : ℂ,
        c * wzDeriv (wzDeriv (wzDeriv (fun w ↦ (lam w : ℂ)))) z +
          conj c * wzBarDeriv (wzBarDeriv (wzBarDeriv (fun w ↦ (lam w : ℂ)))) z = 0 := by rfl

/-- Pointwise characterization of `SatisfiesThirdOrderWirtingerEq`. -/
@[simp, grind =]
theorem satisfiesThirdOrderWirtingerEq_iff {c : ℂ} {lam : ℂ → ℝ} :
    SatisfiesThirdOrderWirtingerEq c lam ↔
      ∀ z : ℂ,
        c * wzDeriv (wzDeriv (wzDeriv (fun w ↦ (lam w : ℂ)))) z +
          conj c * wzBarDeriv (wzBarDeriv (wzBarDeriv (fun w ↦ (lam w : ℂ)))) z = 0 := by rfl

private noncomputable def thirdOrderOp (c : ℂ) (Λ : ℂ → ℂ) (z : ℂ) : ℂ :=
  c * wzDeriv (wzDeriv (wzDeriv Λ)) z + conj c * wzBarDeriv (wzBarDeriv (wzBarDeriv Λ)) z

section WithLattice
variable {Γ : Submodule ℤ ℂ} [DiscreteTopology Γ] [IsZLattice ℝ Γ]

private theorem thirdOrderOp_props {Λ : ℂ → ℂ} (hΛ3 : ContDiff ℝ 3 Λ)
    (hΛp : IsLatticePeriodic Γ Λ) (c : ℂ) :
    Continuous (thirdOrderOp c Λ) ∧ IsLatticePeriodic Γ (thirdOrderOp c Λ) ∧
      ∀ k ∈ dualLattice2Pi Γ, fourierCoeffLattice Γ (thirdOrderOp c Λ) k =
        c * (-(Complex.I / 8) * conj k ^ 3 * fourierCoeffLattice Γ Λ k) +
          conj c * (-(Complex.I / 8) * k ^ 3 * fourierCoeffLattice Γ Λ k) :=
  ⟨(continuous_const.mul (continuous_wzDeriv_three hΛ3)).add
      (continuous_const.mul (continuous_wzBarDeriv_three hΛ3)),
    (hΛp.wzDeriv.wzDeriv.wzDeriv.const_smul c).fun_add
      (hΛp.wzBarDeriv.wzBarDeriv.wzBarDeriv.const_smul (conj c)),
    fun k hk ↦ by
      change fourierCoeffLattice Γ (c • wzDeriv (wzDeriv (wzDeriv Λ)) +
        conj c • wzBarDeriv (wzBarDeriv (wzBarDeriv Λ))) k = _
      rw [fourierCoeffLattice_add ((continuous_wzDeriv_three hΛ3).const_smul c)
        ((continuous_wzBarDeriv_three hΛ3).const_smul _), fourierCoeffLattice_smul,
        fourierCoeffLattice_smul, fourierCoeffLattice_wzDeriv_three hΛ3 hΛp hk,
        fourierCoeffLattice_wzBarDeriv_three hΛ3 hΛp hk]⟩

/-- Homogeneous cubic spectral constraint for `C³` `Γ`-periodic solutions to the third-order
Wirtinger PDE. -/
theorem satisfiesThirdOrderWirtingerEq_iff_cubic_spectrum {lam : ℂ → ℝ} (hlam : ContDiff ℝ 3 lam)
    (hper : IsLatticePeriodic Γ lam) (c : ℂ) :
    SatisfiesThirdOrderWirtingerEq c lam ↔
      ∀ k ∈ latticeSpectrum Γ (fun z ↦ (lam z : ℂ)),
        c.re * (k.re ^ 2 - 3 * k.im ^ 2) * k.re +
          c.im * (3 * k.re ^ 2 - k.im ^ 2) * k.im = 0 := by
  set Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
  have hΛ3 : ContDiff ℝ 3 Λ := Complex.ofRealCLM.contDiff.comp hlam
  obtain ⟨hS_cont, hS_per, hSn⟩ := thirdOrderOp_props (Γ := Γ) hΛ3 hper.ofReal c
  have hSc (k : ℂ) (hk : k ∈ dualLattice2Pi Γ) :
      fourierCoeffLattice Γ (thirdOrderOp c Λ) k =
        -(Complex.I / 4) * ((c.re * (k.re ^ 2 - 3 * k.im ^ 2) * k.re +
            c.im * (3 * k.re ^ 2 - k.im ^ 2) * k.im : ℝ) : ℂ) *
          fourierCoeffLattice Γ Λ k := by
    rw [hSn k hk]
    suffices halg : c * (-(Complex.I / 8) * conj k ^ 3) + conj c * (-(Complex.I / 8) * k ^ 3) =
        -(Complex.I / 4) * ((c.re * (k.re ^ 2 - 3 * k.im ^ 2) * k.re +
            c.im * (3 * k.re ^ 2 - k.im ^ 2) * k.im : ℝ) : ℂ) by
      linear_combination fourierCoeffLattice Γ Λ k * halg
    apply Complex.ext <;> simp [pow_three, sq] <;> ring
  refine ⟨fun hS0 k hk ↦ ?_, fun hcub z ↦ ?_⟩
  · obtain ⟨hk_mem, hkne⟩ := mem_latticeSpectrum_iff.mp hk
    have h0 : fourierCoeffLattice Γ (thirdOrderOp c Λ) k = 0 := by
      rw [show thirdOrderOp c Λ = 0 from funext hS0]; simp
    rw [hSc k hk_mem] at h0
    exact Complex.ofReal_eq_zero.mp (((mul_eq_zero.mp
      ((mul_eq_zero.mp h0).resolve_right hkne)).resolve_left (by simp [Complex.I_ne_zero])))
  · refine congrFun (eq_zero_of_fourierCoeffLattice_eq_zero hS_cont hS_per fun k ↦ ?_) z
    rw [hSc k.1 k.2]
    by_cases hck : fourierCoeffLattice Γ Λ k.1 = 0
    · simp [hck]
    · rw [hcub k.1 (mem_latticeSpectrum_iff.mpr ⟨k.2, hck⟩)]; simp

private theorem fderiv_shift_mul {Λ V : ℂ → ℂ} {z : ℂ} (hΛ : DifferentiableAt ℝ Λ z)
    (hV : DifferentiableAt ℝ V z) (lam₀ : ℝ) (c₀ a₀ v : ℂ) :
    _root_.fderiv ℝ (fun w ↦ (Λ w + (lam₀ : ℂ)) * (c₀ * V w + a₀)) z v =
      _root_.fderiv ℝ (fun w ↦ Λ w * (c₀ * V w + a₀)) z v +
        (lam₀ : ℂ) * c₀ * _root_.fderiv ℝ V z v := by
  have h1 : DifferentiableAt ℝ (fun w ↦ Λ w * (c₀ * V w + a₀)) z :=
    hΛ.mul ((differentiableAt_const c₀).mul hV |>.add (differentiableAt_const a₀))
  have h2 : DifferentiableAt ℝ (fun w ↦ (lam₀ : ℂ) * (c₀ * V w + a₀)) z :=
    (differentiableAt_const _).mul
      ((differentiableAt_const c₀).mul hV |>.add (differentiableAt_const a₀))
  rw [show (fun w ↦ (Λ w + (lam₀ : ℂ)) * (c₀ * V w + a₀)) =
      (fun w ↦ Λ w * (c₀ * V w + a₀)) + fun w ↦ (lam₀ : ℂ) * (c₀ * V w + a₀) by
        ext w; simp only [Pi.add_apply]; ring,
    fderiv_add h1 h2, show (fun w ↦ (lam₀ : ℂ) * (c₀ * V w + a₀)) =
      fun w ↦ (((lam₀ : ℂ) * c₀) • V) w + (lam₀ : ℂ) * a₀ by ext w; simp; ring,
    fderiv_add_const, fderiv_const_smul hV]
  simp only [add_apply, smul_apply, smul_eq_mul]

/-- Constant-shift characterization for the nonlocal Wirtinger equation. -/
theorem proposition_1_1 {lam : ℂ → ℝ} (hlam : ContDiff ℝ 3 lam) (hper : IsLatticePeriodic Γ lam)
    (a c : ℂ) :
    ((∃ lam₀ : ℝ, lam₀ ≠ 0 ∧ SatisfiesPseudodiffKillingEq Γ a c lam ∧
        SatisfiesPseudodiffKillingEq Γ a c (fun z ↦ lam z + lam₀)) →
      SatisfiesThirdOrderWirtingerEq c lam) ∧
    (SatisfiesPseudodiffKillingEq Γ a c lam → SatisfiesThirdOrderWirtingerEq c lam →
      ∀ lam₀ : ℝ, SatisfiesPseudodiffKillingEq Γ a c (fun z ↦ lam z + lam₀)) := by
  classical
  set Λ : ℂ → ℂ := fun z ↦ (lam z : ℂ)
  have hΛ3 : ContDiff ℝ 3 Λ := Complex.ofRealCLM.contDiff.comp hlam
  have hΛp : IsLatticePeriodic Γ Λ := hper.ofReal
  have hU := invLaplacian_wzDeriv_two_c1 (hΛ3.of_le (by norm_num)) hΛp
  have hUb := invLaplacian_wzBarDeriv_two_c1 (hΛ3.of_le (by norm_num)) hΛp
  set U := invLaplacian Γ (wzDeriv (wzDeriv Λ))
  set Ub := invLaplacian Γ (wzBarDeriv (wzBarDeriv Λ))
  set R : ℂ → ℂ := fun z ↦ c * wzDeriv U z + conj c * wzBarDeriv Ub z
  obtain ⟨hS_cont, hS_per, hSn⟩ := thirdOrderOp_props (Γ := Γ) hΛ3 hΛp c
  have hR_cont : Continuous R :=
    (continuous_const.mul (contDiff_wzDeriv hU.1 (by norm_num) : ContDiff ℝ 0 _).continuous).add
      (continuous_const.mul (contDiff_wzBarDeriv hUb.1 (by norm_num) : ContDiff ℝ 0 _).continuous)
  have hR_per : IsLatticePeriodic Γ R :=
    (hU.2.1.wzDeriv.const_smul c).fun_add (hUb.2.1.wzBarDeriv.const_smul (conj c))
  have hRS : (∀ z, R z = 0) ↔ SatisfiesThirdOrderWirtingerEq c lam := by
    have hcoeff (n : dualLattice2Pi Γ) : fourierCoeffLattice Γ R n =
        @ite _ (n = 0) (Classical.propDecidable _) 0
          ((-(‖(n : ℂ)‖ ^ 2)⁻¹ : ℂ) * fourierCoeffLattice Γ (thirdOrderOp c Λ) n) := by
      have hRn : fourierCoeffLattice Γ R n =
          c * (Complex.I / 2 * conj n.1 * invLaplacianCoeff Γ (wzDeriv (wzDeriv Λ)) n) +
            conj c * (Complex.I / 2 * n.1 * invLaplacianCoeff Γ (wzBarDeriv (wzBarDeriv Λ)) n) := by
        change fourierCoeffLattice Γ (c • wzDeriv U + conj c • wzBarDeriv Ub) n = _
        rw [fourierCoeffLattice_add
          ((contDiff_wzDeriv hU.1 (by norm_num) : ContDiff ℝ 0 _).continuous.const_smul c)
          ((contDiff_wzBarDeriv hUb.1 (by norm_num) : ContDiff ℝ 0 _).continuous.const_smul _),
          fourierCoeffLattice_smul, fourierCoeffLattice_smul,
          fourierCoeffLattice_wzDeriv hU.1 hU.2.1 n.2,
          fourierCoeffLattice_wzBarDeriv hUb.1 hUb.2.1 n.2, hU.2.2 n, hUb.2.2 n]
      by_cases hn0 : n = 0
      · subst hn0; exact hRn.trans (by simp [invLaplacianCoeff])
      · simp only [hRn, hSn n n.2, invLaplacianCoeff, hn0, ↓reduceIte,
          fourierCoeffLattice_wzDeriv_two (hΛ3.of_le (by norm_num)) hΛp n.2,
          fourierCoeffLattice_wzBarDeriv_two (hΛ3.of_le (by norm_num)) hΛp n.2]; ring
    refine ⟨fun hR0 z ↦ ?_, fun hS0 z ↦ ?_⟩
    · refine congrFun (eq_zero_of_fourierCoeffLattice_eq_zero hS_cont hS_per fun n ↦ ?_) z
      by_cases hn0 : n = 0
      · subst hn0; exact (hSn 0 (zero_mem _)).trans (by simp)
      · have hr : fourierCoeffLattice Γ R n = 0 := by
          rw [show R = 0 from funext hR0]; exact fourierCoeffLattice_zero Γ n
        rw [hcoeff n] at hr; simp only [hn0, ↓reduceIte] at hr
        exact (mul_eq_zero.mp hr).resolve_left (by simp [ZeroMemClass.coe_eq_zero.not.mpr hn0])
    · refine congrFun (eq_zero_of_fourierCoeffLattice_eq_zero hR_cont hR_per fun n ↦ ?_) z
      have hs : fourierCoeffLattice Γ (thirdOrderOp c Λ) n = 0 := by
        rw [show thirdOrderOp c Λ = 0 from funext hS0]; exact fourierCoeffLattice_zero Γ n
      simp [hcoeff n, hs]
  have hshift (lam₀ : ℝ) (z : ℂ) :
      (wzDeriv (fun w ↦ ((lam w + lam₀ : ℝ) : ℂ) *
          (c * invLaplacian Γ (wzDeriv (wzDeriv (fun u ↦ ((lam u + lam₀ : ℝ) : ℂ)))) w + a)) z +
        wzBarDeriv (fun w ↦ ((lam w + lam₀ : ℝ) : ℂ) *
          (conj c * invLaplacian Γ (wzBarDeriv (wzBarDeriv (fun u ↦ ((lam u + lam₀ : ℝ) : ℂ)))) w +
            conj a)) z) =
      (wzDeriv (fun w ↦ Λ w * (c * U w + a)) z +
        wzBarDeriv (fun w ↦ Λ w * (conj c * Ub w + conj a)) z) + (lam₀ : ℂ) * R z := by
    have hfd_add (g : ℂ → ℂ) (c₀ : ℂ) : wzDeriv (fun w ↦ g w + c₀) = wzDeriv g := by
      ext w; simp [wzDeriv_apply, fderiv_add_const]
    have hfbd_add (g : ℂ → ℂ) (c₀ : ℂ) : wzBarDeriv (fun w ↦ g w + c₀) = wzBarDeriv g := by
      ext w; simp [wzBarDeriv_apply, fderiv_add_const]
    rw [show wzDeriv (wzDeriv (fun u ↦ ((lam u + lam₀ : ℝ) : ℂ))) = wzDeriv (wzDeriv Λ) by
          simp only [ofReal_add, hfd_add]; rfl,
      show wzBarDeriv (wzBarDeriv (fun u ↦ ((lam u + lam₀ : ℝ) : ℂ))) = wzBarDeriv (wzBarDeriv Λ) by
          simp only [ofReal_add, hfbd_add]; rfl]
    have hΛz := (hΛ3.of_le (by norm_num) : ContDiff ℝ 1 Λ).differentiable one_ne_zero z
    have hUz := hU.1.differentiable one_ne_zero z; have hUbz := hUb.1.differentiable one_ne_zero z
    rw [show (fun w ↦ ((lam w + lam₀ : ℝ) : ℂ) * (c * invLaplacian Γ (wzDeriv (wzDeriv Λ)) w + a)) =
          fun w ↦ (Λ w + (lam₀ : ℂ)) * (c * U w + a) by ext w; simp [Λ, U],
      show (fun w ↦ ((lam w + lam₀ : ℝ) : ℂ) *
          (conj c * invLaplacian Γ (wzBarDeriv (wzBarDeriv Λ)) w + conj a)) =
          fun w ↦ (Λ w + (lam₀ : ℂ)) * (conj c * Ub w + conj a) by ext w; simp [Λ, Ub]]
    simp only [R, wzDeriv_apply, wzBarDeriv_apply]
    rw [fderiv_shift_mul hΛz hUz, fderiv_shift_mul hΛz hUz,
      fderiv_shift_mul hΛz hUbz, fderiv_shift_mul hΛz hUbz]; ring
  refine ⟨fun ⟨lam₀, hne, h1, h2⟩ ↦ hRS.mp fun z ↦ ?_, fun h1 h2 lam₀ z ↦ ?_⟩
  · have hz := hshift lam₀ z; rw [h2 z, h1 z, zero_add] at hz
    exact (mul_eq_zero.mp hz.symm).resolve_left (Complex.ofReal_ne_zero.mpr hne)
  · rw [hshift lam₀ z, h1 z, hRS.mpr h2 z, mul_zero, add_zero]

/-- Fourier-system corollary of `proposition_1_1` for `C³` `Γ`-periodic real functions. -/
theorem proposition_1_1_fourier {lam : ℂ → ℝ} (hlam : ContDiff ℝ 3 lam)
    (hper : IsLatticePeriodic Γ lam) (a₁ a₂ c₁ c₂ : ℝ) :
    ((∃ lam₀ : ℝ, lam₀ ≠ 0 ∧ SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam ∧
        SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ (fun z ↦ lam z + lam₀)) →
      SatisfiesThirdOrderWirtingerEq ((c₁ : ℂ) + Complex.I * c₂) lam) ∧
    (SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ lam →
      SatisfiesThirdOrderWirtingerEq ((c₁ : ℂ) + Complex.I * c₂) lam →
      ∀ lam₀ : ℝ, SatisfiesFourierKillingSystem Γ a₁ a₂ c₁ c₂ (fun z ↦ lam z + lam₀)) := by
  have hp11 := proposition_1_1 hlam hper (((a₁ : ℂ) + Complex.I * a₂) / 4)
    ((c₁ : ℂ) + Complex.I * c₂)
  have hiff0 := satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
    (hlam.of_le (by norm_num)) hper a₁ a₂ c₁ c₂
  have hiff_shift (lam₀ : ℝ) := satisfiesPseudodiffKillingEq_iff_satisfiesFourierKillingSystem
    (lam := fun z ↦ lam z + lam₀) ((hlam.add contDiff_const).of_le (by norm_num))
    (hper.fun_add (isLatticePeriodic_const Γ lam₀)) a₁ a₂ c₁ c₂
  exact ⟨fun ⟨lam₀, hne, hs1, hs2⟩ ↦ hp11.1 ⟨lam₀, hne, hiff0.mpr hs1, (hiff_shift lam₀).mpr hs2⟩,
    fun hs1 h3 lam₀ ↦ (hiff_shift lam₀).mp (hp11.2 (hiff0.mpr hs1) h3 lam₀)⟩

end WithLattice

/-- Three-line spectral characterization: for every lattice `Γ` and every `c ≠ 0`, there exist
three `1`-dimensional real subspaces `L₀, L₁, L₂ ⊂ ℂ` meeting pairwise at angle `π / 3` such that a
`C³` `Γ`-periodic real function solves `c ∂_z³ lam + conj c ∂_{z̄}³ lam = 0` if and only if its
spectrum is contained in `L₀ ∪ L₁ ∪ L₂`. -/
theorem proposition_1_2 (Γ : Submodule ℤ ℂ) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {c : ℂ} (hc : c ≠ 0) :
    ∃ (α : ℝ) (L₀ L₁ L₂ : Submodule ℝ ℂ),
      c = (‖c‖ : ℂ) * ((-Real.sin (3 * α) : ℂ) + Complex.I * Real.cos (3 * α)) ∧
      L₀ = ℝ ∙ Complex.exp (Complex.I * (α : ℂ)) ∧
      L₁ = ℝ ∙ Complex.exp (Complex.I * ((α + Real.pi / 3 : ℝ) : ℂ)) ∧
      L₂ = ℝ ∙ Complex.exp (Complex.I * ((α + 2 * (Real.pi / 3) : ℝ) : ℂ)) ∧
      Module.finrank ℝ L₀ = 1 ∧ Module.finrank ℝ L₁ = 1 ∧ Module.finrank ℝ L₂ = 1 ∧
      |⟪Complex.exp (Complex.I * (α : ℂ)),
          Complex.exp (Complex.I * ((α + Real.pi / 3 : ℝ) : ℂ))⟫| = Real.cos (Real.pi / 3) ∧
      |⟪Complex.exp (Complex.I * ((α + Real.pi / 3 : ℝ) : ℂ)),
          Complex.exp (Complex.I * ((α + 2 * (Real.pi / 3) : ℝ) : ℂ))⟫| =
        Real.cos (Real.pi / 3) ∧
      |⟪Complex.exp (Complex.I * (α : ℂ)),
          Complex.exp (Complex.I * ((α + 2 * (Real.pi / 3) : ℝ) : ℂ))⟫| =
        Real.cos (Real.pi / 3) ∧
      ∀ lam : ℂ → ℝ, ContDiff ℝ 3 lam → IsLatticePeriodic Γ lam →
        (SatisfiesThirdOrderWirtingerEq c lam ↔
          latticeSpectrum Γ (fun z ↦ (lam z : ℂ)) ⊆
            (L₀ : Set ℂ) ∪ (L₁ : Set ℂ) ∪ (L₂ : Set ℂ)) := by
  set z₀ : ℂ := -Complex.I * c; set α : ℝ := z₀.arg / 3
  have hz₀_norm : ‖z₀‖ = ‖c‖ := by simp [z₀]
  have hcos3 : ‖c‖ * Real.cos (3 * α) = c.im := by
    have h := Complex.norm_mul_cos_arg z₀
    rw [hz₀_norm, show z₀.arg = 3 * α by dsimp only [α]; ring] at h; simpa [z₀] using h
  have hsin3 : -‖c‖ * Real.sin (3 * α) = c.re := by
    have h := Complex.norm_mul_sin_arg z₀
    rw [hz₀_norm, show z₀.arg = 3 * α by dsimp only [α]; ring] at h
    have him : z₀.im = -c.re := by simp [z₀]
    linarith
  have hc_polar : c = (‖c‖ : ℂ) * ((-Real.sin (3 * α) : ℂ) + Complex.I * Real.cos (3 * α)) := by
    apply Complex.ext <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, neg_re,
      neg_im, neg_zero, Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero, add_zero, zero_add,
      mul_neg] <;> linarith
  let u (θ : ℝ) : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hu_re (θ : ℝ) : (u θ).re = Real.cos θ := by
    simpa [u, mul_comm] using Complex.exp_ofReal_mul_I_re θ
  have hu_im (θ : ℝ) : (u θ).im = Real.sin θ := by
    simpa [u, mul_comm] using Complex.exp_ofReal_mul_I_im θ
  have hmem_line (θ : ℝ) (k : ℂ) :
      k ∈ (ℝ ∙ u θ : Submodule ℝ ℂ) ↔ k.re * Real.sin θ - k.im * Real.cos θ = 0 := by
    rw [Submodule.mem_span_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ by subst hr; simp [real_smul, hu_re, hu_im]; ring, fun hdet ↦
      ⟨k.re * Real.cos θ + k.im * Real.sin θ, Complex.ext ?_ ?_⟩⟩
    · simp only [real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hu_re]
      linear_combination k.re * Real.cos_sq_add_sin_sq θ - Real.sin θ * hdet
    · simp only [real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, hu_im]
      linear_combination k.im * Real.cos_sq_add_sin_sq θ + Real.cos θ * hdet
  have hang (θ₁ θ₂ : ℝ) : ⟪u θ₁, u θ₂⟫ = Real.cos (θ₂ - θ₁) := by
    rw [Complex.inner]
    simp only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add, hu_re, hu_im, Real.cos_sub]
  set L₀ : Submodule ℝ ℂ := ℝ ∙ u α
  set L₁ : Submodule ℝ ℂ := ℝ ∙ u (α + Real.pi / 3)
  set L₂ : Submodule ℝ ℂ := ℝ ∙ u (α + 2 * (Real.pi / 3))
  refine ⟨α, L₀, L₁, L₂, hc_polar, rfl, rfl, rfl,
    finrank_span_singleton (Complex.exp_ne_zero _),
    finrank_span_singleton (Complex.exp_ne_zero _),
    finrank_span_singleton (Complex.exp_ne_zero _),
    by rw [hang, show α + Real.pi / 3 - α = Real.pi / 3 by ring, Real.cos_pi_div_three]; norm_num,
    by rw [hang, show α + 2 * (Real.pi / 3) - (α + Real.pi / 3) = Real.pi / 3 by ring,
         Real.cos_pi_div_three]; norm_num,
    by rw [hang, show α + 2 * (Real.pi / 3) - α = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
         Real.cos_pi_div_three]; norm_num,
    fun lam hlam hper ↦ ?_⟩
  rw [satisfiesThirdOrderWirtingerEq_iff_cubic_spectrum hlam hper c]
  have hfact (k : ℂ) :
      c.re * (k.re ^ 2 - 3 * k.im ^ 2) * k.re + c.im * (3 * k.re ^ 2 - k.im ^ 2) * k.im =
        -4 * ‖c‖ * ((k.re * Real.sin α - k.im * Real.cos α) *
          (k.re * Real.sin (α + Real.pi / 3) - k.im * Real.cos (α + Real.pi / 3)) *
          (k.re * Real.sin (α + 2 * (Real.pi / 3)) - k.im * Real.cos (α + 2 * (Real.pi / 3)))) := by
    rw [← hsin3, ← hcos3,
      show Real.sin (3 * α) = 3 * Real.sin α * Real.cos α ^ 2 - Real.sin α ^ 3 by
        rw [show 3 * α = α + (α + α) by ring, Real.sin_add, Real.sin_add, Real.cos_add]; ring,
      show Real.cos (3 * α) = Real.cos α ^ 3 - 3 * Real.cos α * Real.sin α ^ 2 by
        rw [show 3 * α = α + (α + α) by ring, Real.cos_add, Real.sin_add, Real.cos_add]; ring,
      show α + 2 * (Real.pi / 3) = α - Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_add α, Real.cos_add α, Real.sin_sub α,
      Real.cos_sub α, Real.sin_pi_div_three, Real.cos_pi_div_three]
    ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  have hc4_ne : -4 * ‖c‖ ≠ 0 := by linarith [norm_pos_iff.mpr hc]
  have hzero_iff (k : ℂ) :
      c.re * (k.re ^ 2 - 3 * k.im ^ 2) * k.re + c.im * (3 * k.re ^ 2 - k.im ^ 2) * k.im = 0 ↔
        k ∈ (L₀ : Set ℂ) ∪ (L₁ : Set ℂ) ∪ (L₂ : Set ℂ) := by
    rw [hfact k, mul_eq_zero, or_iff_right hc4_ne, mul_eq_zero, mul_eq_zero]
    simp only [Set.mem_union, SetLike.mem_coe, L₀, L₁, L₂, hmem_line]
  exact ⟨fun h k hk ↦ (hzero_iff k).mp (h k hk), fun h k hk ↦ (hzero_iff k).mpr (h hk)⟩

end Papers.arxiv_2011_09603
