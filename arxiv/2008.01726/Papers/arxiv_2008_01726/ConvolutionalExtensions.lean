module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisiana X. Cundin, "General Solution For
   Generalised Newell-Whitehead-Segel Equations", arXiv:2008.01726 (v1),
   https://arxiv.org/abs/2008.01726v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_01726.Defs
public import Papers.arxiv_2008_01726.AppendixConvolution
public import Papers.arxiv_2008_01726.ConvolutionalComplications
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatial Multi-Kernel Convolutions and Section 2.3 Boundary Decay

Formalizes the spatial $n$-fold convolution and product Fourier bridges for $K^{(1)}$ and
$K^{(2)}$ (Section 2.2, lines 513–535) and the exponential `erfc` tail bound with temporal and
spatial boundary decay for `fisherFirstOrderSpatial` (Section 2.3, line 587) of Luisiana X.
Cundin, *General Solution For Generalised Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_01726.finConv`, `Papers.arxiv_2008_01726.integrable_finConv`,
  `Papers.arxiv_2008_01726.fourier_finConv`,
  `Papers.arxiv_2008_01726.multiKernel_finConv_weighted_solves_fourier`, and
  `Papers.arxiv_2008_01726.fourier_mul_of_integrable`: $n$-fold spatial convolution and product
  Fourier bridges for $K^{(1)}$ and $K^{(2)}$.
- `Papers.arxiv_2008_01726.erfc_le_exp_neg_sq`,
  `Papers.arxiv_2008_01726.tendsto_fisherFirstOrderSpatial_time_atTop`,
  `Papers.arxiv_2008_01726.tendsto_fisherFirstOrderSpatial_space_atTop`, and
  `Papers.arxiv_2008_01726.tendsto_fisherFirstOrderSpatial_space_atBot`: Exponential `erfc`
  tail bound and spatial/temporal boundary decay of `fisherFirstOrderSpatial`.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 2.2 (lines 513–535) and Section 2.3 (line 587).
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Filter Set Real
open scoped NNReal Topology FourierTransform Convolution

public section

/-! ### Part 1: Section 2.2 Spatial Multi-Kernel Convolutions and Product Bridges -/

/-- `(n + 1)`-fold spatial convolution $K_0 * K_1 * \cdots * K_n$ on `ℝ` with respect to
Lebesgue measure (Section 2.2, eq. lines 515 & 532). -/
noncomputable def finConv : (n : ℕ) → (Fin (n + 1) → (ℝ → ℂ)) → ℝ → ℂ
  | 0, K => K 0
  | n + 1, K =>
      MeasureTheory.convolution (finConv n fun i ↦ K i.castSucc) (K (Fin.last (n + 1)))
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume

@[simp]
theorem finConv_zero (K : Fin 1 → (ℝ → ℂ)) : finConv 0 K = K 0 := by
  unfold finConv; rfl

@[simp]
theorem finConv_succ (n : ℕ) (K : Fin (n + 2) → (ℝ → ℂ)) :
    finConv (n + 1) K =
      MeasureTheory.convolution (finConv n fun i ↦ K i.castSucc) (K (Fin.last (n + 1)))
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume := by
  conv_lhs => unfold finConv

/-- Integrability of the `(n + 1)`-fold spatial convolution `finConv n K` when each factor `K i`
is integrable. -/
theorem integrable_finConv :
    ∀ (n : ℕ) (K : Fin (n + 1) → (ℝ → ℂ)), (∀ i, Integrable (K i) volume) →
      Integrable (finConv n K) volume
  | 0, K, hK => hK 0
  | n + 1, K, hK => by
      rw [finConv_succ]
      exact (integrable_finConv n (fun i ↦ K i.castSucc) (fun i ↦ hK i.castSucc)
        ).integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) (hK (Fin.last (n + 1)))

/-- Spatial Fourier transform of the `(n + 1)`-fold convolution `finConv n K` equals the product
$\prod_{i=0}^n \mathscr{F}\{K_i\}(s)$ (Section 2.2, line 532). -/
theorem fourier_finConv :
    ∀ (n : ℕ) (K : Fin (n + 1) → (ℝ → ℂ)), (∀ i, Integrable (K i) volume) →
      ∀ s : ℝ, 𝓕 (finConv n K) s = ∏ i : Fin (n + 1), 𝓕 (K i) s
  | 0, K, _, s => by simp
  | n + 1, K, hK, s => by
      have ih := fourier_finConv n (fun i ↦ K i.castSucc) (fun i ↦ hK i.castSucc) s
      have hint := integrable_finConv n (fun i ↦ K i.castSucc) (fun i ↦ hK i.castSucc)
      rw [finConv_succ, fourier_convolution hint (hK (Fin.last (n + 1))) s, ih]
      conv_rhs => rw [Fin.prod_univ_castSucc]

/-- Combining `fourier_finConv` with `multiKernel_weighted_pde_solves_fourier`: for integrable
kernels `K i` whose Fourier transforms are real-valued (`kProd s = (𝓕 (finConv n K) s).re`),
`uHat(s, t) = g(s, t) h₂(s, t)^{-1/(p-1)}` solves the Fourier PDE weighted by `∏ i, 𝓕 (K i) s`.
-/
theorem multiKernel_finConv_weighted_solves_fourier
    (D b ε : ℝ) {p : ℕ} (hp : 2 ≤ p) (C : ℝ → ℝ)
    {n : ℕ} {K : Fin (n + 1) → (ℝ → ℂ)} (hK : ∀ i, Integrable (K i) volume)
    (hK_real : ∀ s : ℝ, ((∏ i : Fin (n + 1), 𝓕 (K i) s).re : ℂ) = ∏ i : Fin (n + 1), 𝓕 (K i) s)
    (s : ℝ) {t : ℝ}
    (hh : 0 < multiKernelWeightedH D b ε p C (fun σ ↦ (𝓕 (finConv n K) σ).re) s t) :
    let kProd : ℝ → ℝ := fun σ ↦ (𝓕 (finConv n K) σ).re
    let uHat : ℝ → ℝ → ℂ := fun ξ τ ↦
      ((heatKernelFourier D ξ τ * (multiKernelWeightedH D b ε p C kProd ξ τ) ^
        (-(1 : ℝ) / ((p : ℝ) - 1)) : ℝ) : ℂ)
    deriv (fun τ ↦ uHat s τ) t + ((D * (2 * π * s) ^ 2 + b : ℝ) : ℂ) * uHat s t =
      (ε : ℂ) * (∏ i : Fin (n + 1), 𝓕 (K i) s) * (uHat s t) ^ p := by
  intro kProd uHat
  have hreal := multiKernel_weighted_pde_solves_fourier D b ε hp C kProd s hh
  dsimp only at hreal
  have hk_eq : ((kProd s : ℝ) : ℂ) = ∏ i : Fin (n + 1), 𝓕 (K i) s := by
    dsimp only [kProd]; rw [fourier_finConv n K hK s, hK_real s]
  have hreal_c : ((deriv (fun τ ↦ heatKernelFourier D s τ *
      (multiKernelWeightedH D b ε p C kProd s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) t +
      (D * (2 * π * s) ^ 2 + b) * (heatKernelFourier D s t *
        (multiKernelWeightedH D b ε p C kProd s t) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) : ℝ) : ℂ) =
      ((ε * kProd s * (heatKernelFourier D s t *
        (multiKernelWeightedH D b ε p C kProd s t) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) ^ p : ℝ) : ℂ) :=
    congr_arg Complex.ofReal hreal
  have hdiff_H : DifferentiableAt ℝ (fun τ ↦ multiKernelWeightedH D b ε p C kProd s τ) t := by
    let ψ : ℝ → ℝ := fun τ ↦
      kProd s * (heatKernelFourier D s τ) ^ (p - 1) * Real.exp (-b * ((p : ℝ) - 1) * τ)
    have hψ : Continuous ψ := by dsimp only [ψ, heatKernelFourier_apply]; fun_prop
    have hI : DifferentiableAt ℝ
        (fun τ ↦ C s - ε * ((p : ℝ) - 1) * ∫ u in (0 : ℝ)..τ, ψ u) t :=
      (((hψ.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul
        (ε * ((p : ℝ) - 1))).const_sub (C s)).differentiableAt
    have hE : DifferentiableAt ℝ (fun τ ↦ Real.exp (b * ((p : ℝ) - 1) * τ)) t := by fun_prop
    exact (hE.mul hI).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ multiKernelWeightedH_apply D b ε p C kProd s τ)
  have hdiff : DifferentiableAt ℝ (fun τ ↦ heatKernelFourier D s τ *
      (multiKernelWeightedH D b ε p C kProd s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) t :=
    (hasDerivAt_heatKernelFourier_t D s t).differentiableAt.mul
      (hdiff_H.hasDerivAt.rpow_const (Or.inl hh.ne')).differentiableAt
  have hd_c : deriv (fun τ ↦ uHat s τ) t = ((deriv (fun τ ↦ heatKernelFourier D s τ *
      (multiKernelWeightedH D b ε p C kProd s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) t : ℝ) : ℂ) :=
    (hdiff.hasDerivAt.ofReal_comp).deriv
  rw [hd_c]; dsimp only [uHat]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] at hreal_c ⊢
  rw [← hk_eq]; exact hreal_c

/-- Spatial Fourier transform of a pointwise product `f₁ * f₂` equals the frequency convolution
`(𝓕 f₁) ⋆ (𝓕 f₂)` under $L^1$ and continuity hypotheses (Section 2.2, line 521). -/
theorem fourier_mul_of_integrable
    {f₁ f₂ : ℝ → ℂ} (hf₁_c : Continuous f₁) (hf₂_c : Continuous f₂)
    (hf₁_int : Integrable f₁ volume) (hf₂_int : Integrable f₂ volume)
    (hF₁_int : Integrable (𝓕 f₁) volume) (hF₂_int : Integrable (𝓕 f₂) volume)
    (hF_bdd : BddAbove (Set.range fun s ↦ ‖𝓕 f₁ s‖)) (s : ℝ) :
    𝓕 (fun x ↦ f₁ x * f₂ x) s =
      MeasureTheory.convolution (𝓕 f₁) (𝓕 f₂)
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume s := by
  let g : ℝ → ℂ :=
    MeasureTheory.convolution (𝓕 f₁) (𝓕 f₂) (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume
  have hF₁_cont : Continuous (𝓕 f₁) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hf₁_int
  have hg_cont : Continuous g :=
    BddAbove.continuous_convolution_left_of_integrable (ContinuousLinearMap.mul ℝ ℂ)
      hF_bdd hF₁_cont hF₂_int
  have hg_int : Integrable g volume :=
    hF₁_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hF₂_int
  have hinv_g : ∀ x : ℝ, 𝓕⁻ g x = f₁ x * f₂ x := fun x ↦ by
    have hinv1 : 𝓕⁻ (𝓕 f₁) x = f₁ x := congr_fun (hf₁_c.fourierInv_fourier_eq hf₁_int hF₁_int) x
    have hinv2 : 𝓕⁻ (𝓕 f₂) x = f₂ x := congr_fun (hf₂_c.fourierInv_fourier_eq hf₂_int hF₂_int) x
    let ψ : ℝ → ℂ := fun σ ↦ Complex.exp (↑(2 * π * x * σ) * Complex.I)
    have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
    have hprod : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * (𝓕 f₁ p.2 * 𝓕 f₂ (p.1 - p.2)))
        (volume.prod volume) := by
      have hc := hF₁_int.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hF₂_int
      refine hc.mono ((hψ_cont.comp continuous_fst).aestronglyMeasurable.mul
        hc.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl
    have hlhs : 𝓕⁻ g x = ∫ σ : ℝ, ψ σ * ∫ u : ℝ, 𝓕 f₁ u * 𝓕 f₂ (σ - u) := by
      rw [Real.fourierInv_eq']
      congr 1 with σ; dsimp only [ψ, g, ContinuousLinearMap.mul_apply']
      rw [MeasureTheory.convolution_def, real_inner_comm, RCLike.inner_apply, conj_trivial,
        smul_eq_mul]
      congr 2; push_cast; ring
    calc
      𝓕⁻ g x = ∫ σ : ℝ, ψ σ * ∫ u : ℝ, 𝓕 f₁ u * 𝓕 f₂ (σ - u) := hlhs
      _ = ∫ σ : ℝ, ∫ u : ℝ, ψ σ * (𝓕 f₁ u * 𝓕 f₂ (σ - u)) := by
          congr 1 with σ; rw [← MeasureTheory.integral_const_mul]
      _ = ∫ u : ℝ, ∫ σ : ℝ, ψ σ * (𝓕 f₁ u * 𝓕 f₂ (σ - u)) :=
          MeasureTheory.integral_integral_swap hprod
      _ = ∫ u : ℝ, ∫ v : ℝ, ψ (v + u) * (𝓕 f₁ u * 𝓕 f₂ v) := by
          congr 1 with u
          simpa only [sub_add_cancel] using MeasureTheory.integral_sub_right_eq_self
            (fun v : ℝ ↦ ψ (v + u) * (𝓕 f₁ u * 𝓕 f₂ v)) u (μ := volume)
      _ = ∫ u : ℝ, (ψ u * 𝓕 f₁ u) * ∫ v : ℝ, ψ v * 𝓕 f₂ v := by
          congr 1 with u
          have hchar : ∀ v : ℝ, ψ (v + u) * (𝓕 f₁ u * 𝓕 f₂ v) =
              (ψ u * 𝓕 f₁ u) * (ψ v * 𝓕 f₂ v) := fun v ↦ by
            have hadd : ψ (v + u) = ψ v * ψ u := by
              simp only [ψ, ← Complex.exp_add]; congr 1; push_cast; ring
            rw [hadd]; ring
          simp_rw [hchar]; exact MeasureTheory.integral_const_mul _ _
      _ = 𝓕⁻ (𝓕 f₁) x * 𝓕⁻ (𝓕 f₂) x := by
          rw [MeasureTheory.integral_mul_const]
          have hf_eq : ∀ h : ℝ → ℂ, 𝓕⁻ h x = ∫ σ : ℝ, ψ σ * h σ := fun h ↦ by
            rw [Real.fourierInv_eq']; congr 1 with σ
            rw [real_inner_comm, RCLike.inner_apply, conj_trivial, smul_eq_mul]
            congr 2; push_cast; ring
          rw [hf_eq (𝓕 f₁), hf_eq (𝓕 f₂)]
      _ = f₁ x * f₂ x := by rw [hinv1, hinv2]
  have hf_prod_int : Integrable (fun x ↦ f₁ x * f₂ x) volume := by
    have hf₁_bd : ∀ x : ℝ, ‖f₁ x‖ ≤ ∫ ξ, ‖𝓕 f₁ ξ‖ := fun x ↦ by
      have hinv := congr_fun (hf₁_c.fourierInv_fourier_eq hf₁_int hF₁_int) x
      rw [← hinv, Real.fourierInv_eq']
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
      congr 1 with ξ
      rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (hf₂_int.norm.const_mul (∫ ξ, ‖𝓕 f₁ ξ‖)).mono'
      ((hf₁_c.aestronglyMeasurable).mul hf₂_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf₁_bd x) (norm_nonneg _)
  have hFg_eq : 𝓕 g = fun σ ↦ f₁ (-σ) * f₂ (-σ) := by
    ext σ
    have hinv_neg : 𝓕⁻ g (-σ) = f₁ (-σ) * f₂ (-σ) := hinv_g (-σ)
    rw [← hinv_neg, Real.fourierInv_eq_fourier_neg, neg_neg]
  have hFg_int : Integrable (𝓕 g) volume := by
    rw [hFg_eq]
    exact hf_prod_int.comp_neg
  have hfun : (fun x ↦ f₁ x * f₂ x) = 𝓕⁻ g := funext fun x ↦ (hinv_g x).symm
  rw [hfun]
  exact congr_fun (hg_cont.fourier_fourierInv_eq hg_int hFg_int) s

/-! ### Part 2: Section 2.3 `erfc` Tail Bound and Spatial/Temporal Boundary Decay -/

private lemma integral_Ioi_zero_exp_neg_sq :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) = √π / 2 := by
  have hint : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have hsplit := (MeasureTheory.integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint).symm
  have hiic : (∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) := by
    have hneg := integral_comp_neg_Ioi 0 (fun t : ℝ ↦ Real.exp (-t ^ 2))
    rw [neg_zero] at hneg
    simpa [neg_sq] using hneg.symm
  rw [Set.compl_Ioi, hiic] at hsplit
  have hg : (∫ t : ℝ, Real.exp (-t ^ 2)) = √π := by simpa using integral_gaussian (1 : ℝ)
  linarith

/-- Upper Gaussian tail bound for `TauCeti.Real.erfc`: `erfc z ≤ exp (-z ^ 2)` for `0 ≤ z`. -/
theorem erfc_le_exp_neg_sq {z : ℝ} (hz : 0 ≤ z) :
    TauCeti.Real.erfc z ≤ Real.exp (-z ^ 2) := by
  have hgauss : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  have h_add : (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) =
      (∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2)) + ∫ t in Ioi z, Real.exp (-t ^ 2) := by
    have hu := MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi_same (a := 0) (b := z))
      measurableSet_Ioi hgauss.integrableOn hgauss.integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi hz, ← intervalIntegral.integral_of_le hz] at hu
    exact hu
  have herfc_eq : TauCeti.Real.erfc z =
      (2 / √π) * ∫ t in Ioi z, Real.exp (-t ^ 2) := by
    rw [TauCeti.Real.erfc_def, TauCeti.Real.erf_def]
    have h1 : (2 / √π) * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = 1 := by
      rw [integral_Ioi_zero_exp_neg_sq]
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    have h2 := congr_arg ((2 / √π) * ·) h_add
    rw [mul_add] at h2
    linarith
  have hshift : (∫ t in Ioi z, Real.exp (-t ^ 2)) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(u + z) ^ 2) := by
    have hleft : (∫ t : ℝ, Set.indicator (Ioi z) (fun t ↦ Real.exp (-t ^ 2)) t) =
        ∫ u : ℝ, Set.indicator (Ioi (0 : ℝ)) (fun u ↦ Real.exp (-(u + z) ^ 2)) u := by
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun u ↦ Set.indicator (Ioi (0 : ℝ)) (fun u ↦ Real.exp (-(u + z) ^ 2)) u) (-z)]
      congr 1 with t
      simp only [Set.indicator_apply, Set.mem_Ioi]
      split_ifs with h1 h2 h2
      · congr 2; ring
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    simp only [MeasureTheory.integral_indicator measurableSet_Ioi] at hleft
    exact hleft
  have hbd : (∫ u in Ioi (0 : ℝ), Real.exp (-(u + z) ^ 2)) ≤
      Real.exp (-z ^ 2) * ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2) := by
    have hint_sh : IntegrableOn (fun u : ℝ ↦ Real.exp (-(u + z) ^ 2)) (Ioi 0) :=
      (hgauss.comp_add_right z).integrableOn
    have hint_rhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-z ^ 2) * Real.exp (-u ^ 2)) (Ioi 0) :=
      (hgauss.const_mul _).integrableOn
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hint_sh hint_rhs measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  rw [herfc_eq, hshift]
  have hpos : 0 ≤ 2 / √π := by positivity
  calc
    (2 / √π) * ∫ u in Ioi (0 : ℝ), Real.exp (-(u + z) ^ 2)
      ≤ (2 / √π) * (Real.exp (-z ^ 2) * ∫ u in Ioi (0 : ℝ), Real.exp (-u ^ 2)) :=
        mul_le_mul_of_nonneg_left hbd hpos
    _ = Real.exp (-z ^ 2) := by
        rw [integral_Ioi_zero_exp_neg_sq]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun M ↦ Filter.eventually_atTop.mpr ⟨max 0 M ^ 2, fun _ hx ↦
    (le_max_right 0 M).trans (Real.le_sqrt_of_sq_le hx)⟩

private lemma tendsto_erfc_time_atTop {D' c : ℝ} (hD' : 0 < D') (hc : 0 < c) (a : ℝ) :
    Tendsto (fun t : ℝ ↦ TauCeti.Real.erfc ((c * t + a) / (2 * √(D' * t)))) atTop (𝓝 0) := by
  have hlow : Tendsto (fun t : ℝ ↦ (c / (2 * √D')) * √t - |a| / (2 * √D')) atTop atTop :=
    (tendsto_sqrt_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
  have harg : Tendsto (fun t : ℝ ↦ (c * t + a) / (2 * √(D' * t))) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hlow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hsqt_ge : 1 ≤ √t := by simpa using Real.sqrt_le_sqrt ht
    have hsq_pos : 0 < √t := by positivity
    have hD_pos : 0 < √D' := by positivity
    have h1 : -(|a| / (2 * √D')) ≤ -|a| / (2 * √(D' * t)) := by
      rw [Real.sqrt_mul hD'.le t, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (abs_nonneg a) (by positivity)
        (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hD_pos.le hsqt_ge) (by positivity))
    have h2 : -|a| / (2 * √(D' * t)) ≤ a / (2 * √(D' * t)) :=
      div_le_div_of_nonneg_right (neg_abs_le a) (by positivity)
    have hc_eq : (c / (2 * √D')) * √t = (c * t) / (2 * √(D' * t)) := by
      rw [Real.sqrt_mul hD'.le t]
      nth_rw 2 [← Real.mul_self_sqrt ht_pos.le]
      field_simp [hD_pos.ne', hsq_pos.ne']
    rw [sub_eq_add_neg, add_div, hc_eq]
    exact add_le_add_right (h1.trans h2) _
  exact TauCeti.Real.tendsto_erfc_atTop.comp harg

/-- Temporal boundary decay (Section 2.3, line 587): for $D > 0$, $b > 0$, $\epsilon, x \in
\mathbb{R}$, `fisherFirstOrderSpatial D b ε x t → 0` as $t \to \infty$. -/
theorem tendsto_fisherFirstOrderSpatial_time_atTop
    {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (ε x : ℝ) :
    Tendsto (fun t ↦ fisherFirstOrderSpatial D b ε x t) atTop (𝓝 0) := by
  have hexp_b : Tendsto (fun t ↦ Real.exp (-b * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hb)).congr fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring)
  have hG_lim : Tendsto (fun t ↦ heatKernel D x t * Real.exp (-b * t)) atTop (𝓝 0) := by
    have hbd : ∀ᶠ t in atTop,
        0 ≤ heatKernel D x t * Real.exp (-b * t) ∧
          heatKernel D x t * Real.exp (-b * t) ≤ (√(4 * π * D))⁻¹ * Real.exp (-b * t) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht_pos : 0 < t := by linarith
      refine ⟨mul_nonneg (heatKernel_pos hD ht_pos x).le (Real.exp_nonneg _), ?_⟩
      rw [heatKernel_apply]
      have h4πD : 0 ≤ 4 * π * D := by positivity
      have hsq : √(4 * π * D) ≤ √(4 * π * D * t) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_right h4πD ht)
      have hinv : (√(4 * π * D * t))⁻¹ ≤ (√(4 * π * D))⁻¹ := inv_anti₀ (by positivity) hsq
      have hexp1 : Real.exp (-x ^ 2 / (4 * D * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hexp1).trans hinv)
        (Real.exp_nonneg _)
    have hlim : Tendsto (fun t ↦ (√(4 * π * D))⁻¹ * Real.exp (-b * t)) atTop (𝓝 0) := by
      have h := hexp_b.const_mul (√(4 * π * D))⁻¹
      rwa [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hbd.mono fun _ h ↦ h.1) (hbd.mono fun _ h ↦ h.2)
  have h1 := (tendsto_erfc_time_atTop hD (by positivity : 0 < 2 * √(D * b)) (-x)).const_mul
    (Real.exp (-(x * √(b / D))) / (4 * √(D * b)))
  have h2 := (tendsto_erfc_time_atTop hD (by positivity : 0 < 2 * √(D * b)) x).const_mul
    (Real.exp (x * √(b / D)) / (4 * √(D * b)))
  have h3 := (tendsto_erfc_time_atTop (by positivity : 0 < 2 * D)
    (by positivity : 0 < 4 * √(D * b)) (-x)).const_mul
    (Real.exp (-(x * √(b / D))) / (4 * √(D * b)))
  have h4 := (tendsto_erfc_time_atTop (by positivity : 0 < 2 * D)
    (by positivity : 0 < 4 * √(D * b)) x).const_mul
    (Real.exp (x * √(b / D)) / (4 * √(D * b)))
  simp_rw [← sub_eq_add_neg] at h1 h3
  have hsum := (hG_lim.add ((h1.add h2).const_mul ε)).sub ((h3.add h4).const_mul ε)
  simpa [mul_zero, add_zero, sub_zero, fisherFirstOrderSpatial_apply] using hsum

private lemma tendsto_exp_neg_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / a)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / a) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 1 / a))).congr fun x ↦ by
        dsimp only [Function.comp_apply, id_eq]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun x ↦ (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.exp_le_exp]
  have hsq : x ≤ x ^ 2 := by nlinarith
  have hdiv : x / a ≤ x ^ 2 / a := div_le_div_of_nonneg_right hsq ha.le
  linarith [show -(1 / a) * x = -(x / a) by ring, show -x ^ 2 / a = -(x ^ 2 / a) by ring]

private lemma tendsto_erfcResolventKernel_space_atTop
    {D b τ : ℝ} (hD : 0 < D) (hb : 0 < b) (hτ : 0 < τ) :
    Tendsto (fun x : ℝ ↦ erfcResolventKernel D b x τ) atTop (𝓝 0) := by
  let s := √(D * b)
  have hs : 0 < s := by positivity
  have hs_sq : s ^ 2 = D * b := Real.sq_sqrt (by positivity)
  have h_b1 : Tendsto (fun x : ℝ ↦ Real.exp (b * τ) * Real.exp (-(b * x / s)) / (4 * s) *
      TauCeti.Real.erfc ((2 * τ * s - x) / (2 * √(D * τ)))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ (Real.exp (b * τ) / (2 * s)) * Real.exp (-(b / s) * x))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-(b / s) * x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp
            (tendsto_id.const_mul_atTop (by positivity : 0 < b / s))).congr fun x ↦ by
            dsimp only [Function.comp_apply, id_eq]; ring)
      have h := h0.const_mul (Real.exp (b * τ) / (2 * s))
      rwa [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le)
      (Eventually.of_forall fun x ↦ ?_)
    have hlt2 := (TauCeti.Real.erfc_lt_two ((2 * τ * s - x) / (2 * √(D * τ)))).le
    rw [show -(b * x / s) = -(b / s) * x by ring]
    have hpos : 0 ≤ Real.exp (b * τ) * Real.exp (-(b / s) * x) / (4 * s) := by positivity
    calc
      Real.exp (b * τ) * Real.exp (-(b / s) * x) / (4 * s) *
          TauCeti.Real.erfc ((2 * τ * s - x) / (2 * √(D * τ)))
        ≤ Real.exp (b * τ) * Real.exp (-(b / s) * x) / (4 * s) * 2 :=
          mul_le_mul_of_nonneg_left hlt2 hpos
      _ = Real.exp (b * τ) / (2 * s) * Real.exp (-(b / s) * x) := by ring
  have h_b2 : Tendsto (fun x : ℝ ↦ Real.exp (b * τ) * Real.exp (b * x / s) / (4 * s) *
      TauCeti.Real.erfc ((2 * τ * s + x) / (2 * √(D * τ)))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun x : ℝ ↦ (4 * s)⁻¹ * Real.exp (-x ^ 2 / (4 * D * τ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (4 * s)⁻¹)).mul
        (tendsto_exp_neg_sq_atTop (by positivity : 0 < 4 * D * τ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun x ↦ mul_nonneg (by positivity) (TauCeti.Real.erfc_pos _).le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    have hz : 0 ≤ (2 * τ * s + x) / (2 * √(D * τ)) := by positivity
    have herfc := erfc_le_exp_neg_sq hz
    have hquad : b * τ + b * x / s - ((2 * τ * s + x) / (2 * √(D * τ))) ^ 2 =
        -x ^ 2 / (4 * D * τ) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity),
        show b = s ^ 2 / D by rw [hs_sq]; field_simp [hD.ne']]
      field_simp [hD.ne', hτ.ne', hs.ne']; ring
    calc
      Real.exp (b * τ) * Real.exp (b * x / s) / (4 * s) *
          TauCeti.Real.erfc ((2 * τ * s + x) / (2 * √(D * τ)))
        ≤ Real.exp (b * τ) * Real.exp (b * x / s) / (4 * s) *
            Real.exp (-((2 * τ * s + x) / (2 * √(D * τ))) ^ 2) :=
          mul_le_mul_of_nonneg_left herfc (by positivity)
      _ = (4 * s)⁻¹ * Real.exp (b * τ + b * x / s - ((2 * τ * s + x) / (2 * √(D * τ))) ^ 2) := by
          rw [show Real.exp (b * τ) * Real.exp (b * x / s) / (4 * s) *
              Real.exp (-((2 * τ * s + x) / (2 * √(D * τ))) ^ 2) =
            (4 * s)⁻¹ * (Real.exp (b * τ) * Real.exp (b * x / s) *
              Real.exp (-((2 * τ * s + x) / (2 * √(D * τ))) ^ 2)) by ring,
            ← Real.exp_add, ← Real.exp_add, sub_eq_add_neg]
      _ = (4 * s)⁻¹ * Real.exp (-x ^ 2 / (4 * D * τ)) := by rw [hquad]
  simpa [erfcResolventKernel_apply, s] using h_b1.add h_b2

/-- Positive spatial boundary decay (Section 2.3, line 587): for $D > 0$, $b > 0$, $t > 0$,
$\epsilon \in \mathbb{R}$, `fisherFirstOrderSpatial D b ε x t → 0` as $x \to +\infty$. -/
theorem tendsto_fisherFirstOrderSpatial_space_atTop
    {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (ε : ℝ) :
    Tendsto (fun x ↦ fisherFirstOrderSpatial D b ε x t) atTop (𝓝 0) := by
  rw [funext fun x ↦ fisherFirstOrderSpatial_eq_erfcResolventKernel hD hb ε x t]
  have hG : Tendsto (fun x : ℝ ↦ heatKernel D x t * Real.exp (-b * t)) atTop (𝓝 0) := by
    simp_rw [heatKernel_apply]
    simpa using ((tendsto_const_nhds.mul (tendsto_exp_neg_sq_atTop (by positivity))).mul_const
      (Real.exp (-b * t)))
  have h1 := (tendsto_erfcResolventKernel_space_atTop hD hb ht).const_mul (ε * Real.exp (-b * t))
  have h2 := (tendsto_erfcResolventKernel_space_atTop hD hb (by positivity : 0 < 2 * t)).const_mul
    (ε * Real.exp (-2 * b * t))
  simpa using (hG.add h1).sub h2

/-- Negative spatial boundary decay (Section 2.3, line 587): for $D > 0$, $b > 0$, $t > 0$,
$\epsilon \in \mathbb{R}$, `fisherFirstOrderSpatial D b ε x t → 0` as $x \to -\infty$. -/
theorem tendsto_fisherFirstOrderSpatial_space_atBot
    {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (ε : ℝ) :
    Tendsto (fun x ↦ fisherFirstOrderSpatial D b ε x t) atBot (𝓝 0) := by
  have heven : ∀ x : ℝ, fisherFirstOrderSpatial D b ε (-x) t =
      fisherFirstOrderSpatial D b ε x t := fun x ↦ by
    rw [fisherFirstOrderSpatial_eq_erfcResolventKernel hD hb,
      fisherFirstOrderSpatial_eq_erfcResolventKernel hD hb]
    have hG : heatKernel D (-x) t = heatKernel D x t := by simp [heatKernel_apply]
    have hE : ∀ τ, erfcResolventKernel D b (-x) τ = erfcResolventKernel D b x τ := fun τ ↦ by
      rw [erfcResolventKernel_apply, erfcResolventKernel_apply, add_comm]
      congr 2 <;> ring_nf
    rw [hG, hE t, hE (2 * t)]
  refine ((tendsto_fisherFirstOrderSpatial_space_atTop hD hb ht ε).comp
    tendsto_neg_atBot_atTop).congr fun x ↦ ?_
  exact heven x

end

end Papers.arxiv_2008_01726
