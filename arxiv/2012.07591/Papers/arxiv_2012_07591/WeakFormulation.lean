module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Robert Meyer, Nils Hendrik
   Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese, "A moving boundary
   approach of capturing diffusants penetration into rubber: FEM approximation and comparison
   with laboratory measurements", arXiv:2012.07591, https://arxiv.org/abs/2012.07591. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalComplex
public import Papers.arxiv_2012_07591.LandauTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sobolev `H¹(0, 1)` Weak Formulation of the Fixed-Domain Model

Formalization of the variational (weak) formulation of the Landau fixed-domain problem on
`(0, 1)` from Section 4:

1. **Real Sobolev test space `H¹(0, 1)`**: `IsRealH1UnitInterval φ` defined via complexification
   into `TauCeti.IsInH1Interval 0 1`, together with real integration by parts
   `integral_secondDeriv_mul_add_deriv_mul` on `C²([0, 1]) × H¹(0, 1)` derived directly from
   `TauCeti.integral_deriv_mul_star_add_mul_deriv_star`.
2. **Weak formulation**: `SolvesWeakLandauModel` capturing the integral equation over `(0, 1)` for
   all test functions `φ ∈ H¹(0, 1)` incorporating the Robin boundary term at `y = 0` and the
   Stefan boundary term at `y = 1`.
3. **Strong-weak equivalence**: `solvesWeakLandauModel_iff_solvesLandauModel` proving that for
   `C^{1,2}` solutions with `C²([0, 1])` spatial slices and continuous time derivatives, the
   classical Landau PDE system holds if and only if the `H¹(0, 1)` weak formulation holds,
   using `TauCeti.eq_zero_on_Ioo_of_integral_mul_star_h1Zero` (Du Bois–Reymond lemma) in the
   interior and `TauCeti.leftAffineTest` / `TauCeti.rightAffineTest` for the Robin and Stefan
   boundary conditions.

## Main declarations
- `Papers.arxiv_2012_07591.IsRealH1UnitInterval`
- `Papers.arxiv_2012_07591.integral_deriv_mul_add_mul_deriv`
- `Papers.arxiv_2012_07591.integral_secondDeriv_mul_add_deriv_mul`
- `Papers.arxiv_2012_07591.SolvesWeakLandauModel`
- `Papers.arxiv_2012_07591.solvesWeakLandauModel_iff_solvesLandauModel`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_07591

open Set MeasureTheory intervalIntegral

/-! ### Real Sobolev Space `H¹(0, 1)` and Integration by Parts -/

/-- Membership predicate for the real Sobolev space `H¹(0, 1)` on `[0, 1]`, defined via
complexification into `TauCeti.IsInH1Interval 0 1`. -/
def IsRealH1UnitInterval (φ : ℝ → ℝ) : Prop :=
  TauCeti.IsInH1Interval 0 1 (fun y ↦ (φ y : ℂ))

/-- Definitional expansion of `IsRealH1UnitInterval`. -/
theorem isRealH1UnitInterval_def (φ : ℝ → ℝ) :
    IsRealH1UnitInterval φ = TauCeti.IsInH1Interval 0 1 (fun y ↦ (φ y : ℂ)) :=
  rfl

@[simp, grind =]
theorem isRealH1UnitInterval_iff {φ : ℝ → ℝ} :
    IsRealH1UnitInterval φ ↔ TauCeti.IsInH1Interval 0 1 (fun y ↦ (φ y : ℂ)) :=
  Iff.rfl

private lemma deriv_ofReal_comp (φ : ℝ → ℝ) (y : ℝ) :
    deriv (fun t : ℝ ↦ ((φ t : ℝ) : ℂ)) y = ((deriv φ y : ℝ) : ℂ) := by
  by_cases hφ : DifferentiableAt ℝ φ y
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hφ.hasDerivAt).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ ((φ t : ℝ) : ℂ)) y := by
      intro hc
      have hre : φ = fun t : ℝ ↦ Complex.reCLM ((fun s : ℝ ↦ ((φ s : ℝ) : ℂ)) t) := by
        ext t; simp
      exact hφ (hre ▸ Complex.reCLM.differentiableAt.comp y hc)
    rw [deriv_zero_of_not_differentiableAt hφ, deriv_zero_of_not_differentiableAt hnc,
      Complex.ofReal_zero]

private lemma derivWithin_eq_deriv_on_Ioo (f : ℝ → ℝ) {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    derivWithin f (Set.Icc 0 1) y = deriv f y := by
  have hnhds : Set.Icc 0 1 ∈ nhds y :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 1, Ioo_subset_Icc_self, isOpen_Ioo, hy⟩
  exact derivWithin_of_mem_nhds hnhds

/-- First-order integration by parts on `H¹(0, 1)`:
`∫₀¹ u'(y) v(y) dy + ∫₀¹ u(y) v'(y) dy = u(1) v(1) - u(0) v(0)`. -/
theorem integral_deriv_mul_add_mul_deriv {u v : ℝ → ℝ}
    (hu : IsRealH1UnitInterval u) (hv : IsRealH1UnitInterval v) :
    (∫ y in (0 : ℝ)..1, deriv u y * v y) + (∫ y in (0 : ℝ)..1, u y * deriv v y) =
      u 1 * v 1 - u 0 * v 0 := by
  have hibp := TauCeti.integral_deriv_mul_star_add_mul_deriv_star zero_le_one hu hv
  have h1 : (∫ y in (0 : ℝ)..1, deriv (fun t : ℝ ↦ ((u t : ℝ) : ℂ)) y * star ((v y : ℝ) : ℂ)) =
      ((∫ y in (0 : ℝ)..1, deriv u y * v y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [deriv_ofReal_comp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have h2 : (∫ y in (0 : ℝ)..1, ((u y : ℝ) : ℂ) * star (deriv (fun t : ℝ ↦ ((v t : ℝ) : ℂ)) y)) =
      ((∫ y in (0 : ℝ)..1, u y * deriv v y : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [deriv_ofReal_comp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  rw [h1, h2] at hibp
  exact Complex.ofReal_injective (by
    simpa only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.star_def, Complex.conj_ofReal] using hibp)

/-- Second-order integration by parts for `f ∈ C²([0, 1])` against any `φ ∈ H¹(0, 1)`:
`∫₀¹ f''(y) φ(y) dy + ∫₀¹ f'(y) φ'(y) dy = f'(1) φ(1) - f'(0) φ(0)`, where
`f' = derivWithin f [0, 1]` and `f'' = deriv f'`. -/
theorem integral_secondDeriv_mul_add_deriv_mul {f φ : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) (hφ : IsRealH1UnitInterval φ) :
    (∫ y in (0 : ℝ)..1, deriv (derivWithin f (Set.Icc 0 1)) y * φ y) +
      (∫ y in (0 : ℝ)..1, derivWithin f (Set.Icc 0 1) y * deriv φ y) =
      derivWithin f (Set.Icc 0 1) 1 * φ 1 - derivWithin f (Set.Icc 0 1) 0 * φ 0 := by
  have hf' : ContDiffOn ℝ 1 (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hf.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hf'c : ContDiffOn ℝ 1 (Complex.ofRealCLM ∘ derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf'
  have hH1 : IsRealH1UnitInterval (derivWithin f (Set.Icc 0 1)) :=
    TauCeti.isInH1Interval_of_contDiffOn hf'c
  exact integral_deriv_mul_add_mul_deriv hH1 hφ

/-! ### Weak Formulation Predicate -/

/-- Weak formulation predicate for the Landau fixed-domain problem on `(0, 1)`:
for every `τ ∈ (0, T*)` and every test function `φ ∈ H¹(0, 1)`,
`∫₀¹ ∂_τ w(τ, y) φ(y) dy - ∫₀¹ y (h'(τ)/h(τ)) ∂_y w(τ, y) φ(y) dy
  + h(τ)⁻² ∫₀¹ ∂_y w(τ, y) φ'(y) dy
  - (Bi / h(τ)) (bDim(τ) - H w(τ, 0)) φ(0) + (h'(τ)/h(τ)) w(τ, 1) φ(1) = 0`,
coupled with the interface ODE `h'(τ) = A₀ (w(τ, 1) - σDim(h(τ)))` and initial data. -/
def SolvesWeakLandauModel (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim w₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  0 < h 0 ∧
  (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
  ContinuousOn h (Set.Icc 0 Tstar) ∧
  DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
  ContinuousOn (Function.uncurry w) (closedFixedDomain Tstar) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    IsRealH1UnitInterval (w τ) ∧
    ContinuousOn (fun y ↦ deriv (fun τ' ↦ w τ' y) τ) (Set.Icc 0 1)) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar, ∀ φ : ℝ → ℝ, IsRealH1UnitInterval φ →
    (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ w τ' y) τ * φ y) -
      (∫ y in (0 : ℝ)..1, y * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) y * φ y) +
      (∫ y in (0 : ℝ)..1, (1 / (h τ) ^ 2) * derivWithin (w τ) (Set.Icc 0 1) y * deriv φ y) -
      (1 / h τ) * Bi * (bDim τ - H * w τ 0) * φ 0 +
      (deriv h τ / h τ) * w τ 1 * φ 1 = 0) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    deriv h τ = A₀ * (w τ 1 - σDim (h τ))) ∧
  (∀ y ∈ Set.Icc 0 1, w 0 y = w₀ y) ∧
  h 0 = h₀

/-- Definitional expansion of `SolvesWeakLandauModel`. -/
theorem solvesWeakLandauModel_def (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim w₀ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    SolvesWeakLandauModel Bi A₀ H h₀ Tstar bDim σDim w₀ w h =
      (0 < h 0 ∧
      (∀ τ ∈ Set.Icc 0 Tstar, 0 < h τ) ∧
      ContinuousOn h (Set.Icc 0 Tstar) ∧
      DifferentiableOn ℝ h (Set.Ioo 0 Tstar) ∧
      ContinuousOn (Function.uncurry w) (closedFixedDomain Tstar) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        IsRealH1UnitInterval (w τ) ∧
        ContinuousOn (fun y ↦ deriv (fun τ' ↦ w τ' y) τ) (Set.Icc 0 1)) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar, ∀ φ : ℝ → ℝ, IsRealH1UnitInterval φ →
        (∫ y in (0 : ℝ)..1, deriv (fun τ' ↦ w τ' y) τ * φ y) -
          (∫ y in (0 : ℝ)..1,
            y * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) y * φ y) +
          (∫ y in (0 : ℝ)..1,
            (1 / (h τ) ^ 2) * derivWithin (w τ) (Set.Icc 0 1) y * deriv φ y) -
          (1 / h τ) * Bi * (bDim τ - H * w τ 0) * φ 0 +
          (deriv h τ / h τ) * w τ 1 * φ 1 = 0) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        deriv h τ = A₀ * (w τ 1 - σDim (h τ))) ∧
      (∀ y ∈ Set.Icc 0 1, w 0 y = w₀ y) ∧
      h 0 = h₀) :=
  rfl

/-! ### Private Helpers for Strong-Weak Equivalence -/

private lemma isRealH1UnitInterval_of_contDiffOn2 {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) :
    IsRealH1UnitInterval f := by
  have hf1 : ContDiffOn ℝ 1 (fun y : ℝ ↦ (f y : ℂ)) (Set.Icc 0 1) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.of_le (by norm_num))
  exact TauCeti.isInH1Interval_of_contDiffOn hf1

private lemma isRealH1UnitInterval_parts {f : ℝ → ℂ} (hf : TauCeti.IsInH1Interval 0 1 f) :
    IsRealH1UnitInterval (fun y ↦ (f y).re) ∧
      IsRealH1UnitInterval (fun y ↦ (f y).im) := by
  have hre_eq : (fun y : ℝ ↦ ((f y).re : ℂ)) = (2 : ℂ)⁻¹ • (f + fun y ↦ star (f y)) := by
    ext y; apply Complex.ext
    · simp; ring
    · simp
  have him_eq : (fun y : ℝ ↦ ((f y).im : ℂ)) =
      -(Complex.I * (2 : ℂ)⁻¹) • (f - fun y ↦ star (f y)) := by
    ext y; apply Complex.ext
    · simp; ring
    · simp
  refine ⟨?_, ?_⟩
  · rw [isRealH1UnitInterval_iff, hre_eq]
    exact (hf.add hf.star).const_smul _
  · rw [isRealH1UnitInterval_iff, him_eq]
    exact (hf.sub hf.star).const_smul _

private lemma intervalIntegrable_re_of_complex {f : ℝ → ℂ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun y : ℝ ↦ (f y).re) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (Complex.reCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf))

private lemma intervalIntegrable_ofReal_of_real {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun y : ℝ ↦ ((f y : ℝ) : ℂ)) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (Complex.ofRealCLM.integrable_comp
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf))

private lemma intervalIntegrable_realH1_mul {g φ : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hφ : IsRealH1UnitInterval φ) :
    IntervalIntegrable (fun y ↦ g y * φ y) volume 0 1 := by
  have hgL2 : TauCeti.IsInL2Interval 0 1 (fun y ↦ (g y : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn (Complex.continuous_ofReal.comp_continuousOn hg)
  have hmul := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval
    zero_le_one hgL2 hφ.isInL2Interval
  exact IntervalIntegrable.congr_ae (intervalIntegrable_re_of_complex hmul)
    (Filter.Eventually.of_forall fun y ↦ by simp)

private lemma intervalIntegrable_cont_mul_deriv {g φ : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (hφ : IsRealH1UnitInterval φ) :
    IntervalIntegrable (fun y ↦ g y * deriv φ y) volume 0 1 := by
  have hgL2 : TauCeti.IsInL2Interval 0 1 (fun y ↦ (g y : ℂ)) :=
    TauCeti.isInL2Interval_of_continuousOn (Complex.continuous_ofReal.comp_continuousOn hg)
  have hdφ : TauCeti.IsInL2Interval 0 1 (deriv fun y : ℝ ↦ ((φ y : ℝ) : ℂ)) :=
    TauCeti.isInL2Interval_iff.mpr hφ.memLp_deriv
  have hmul := TauCeti.intervalIntegrable_mul_star_of_isInL2Interval zero_le_one hgL2 hdφ
  exact IntervalIntegrable.congr_ae (intervalIntegrable_re_of_complex hmul)
    (Filter.Eventually.of_forall fun y ↦ by simp [deriv_ofReal_comp])

private lemma ae_uIoc_mem_Ioo :
    ∀ᵐ y ∂(volume : Measure ℝ), y ∈ uIoc 0 1 → y ∈ Set.Ioo 0 1 := by
  rw [uIoc_of_le zero_le_one, ae_iff]
  refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton (1 : ℝ))
  simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hy
  exact le_antisymm hy.1.2 (hy.2.resolve_left (not_le_of_gt hy.1.1))

private lemma integral_congr_Ioo {f g : ℝ → ℝ} (h : ∀ y ∈ Set.Ioo 0 1, f y = g y) :
    (∫ y in (0 : ℝ)..1, f y) = ∫ y in (0 : ℝ)..1, g y := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_mem_Ioo] with y hy hmem
  exact h y (hy hmem)

private lemma eq_zero_on_Ioo_of_real_integral {R : ℝ → ℝ} (hRCont : ContinuousOn R (Set.Icc 0 1))
    (hZero : ∀ ψ : ℝ → ℝ, IsRealH1UnitInterval ψ → ψ 0 = 0 → ψ 1 = 0 →
      (∫ y in (0 : ℝ)..1, R y * ψ y) = 0)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 1) : R y = 0 := by
  have horth : ∀ f : ℝ → ℂ, TauCeti.IsInH1ZeroInterval 0 1 f →
      (∫ η in (0 : ℝ)..1, ((R η : ℝ) : ℂ) * star (f η)) = 0 := by
    intro f hf
    obtain ⟨hre, him⟩ := isRealH1UnitInterval_parts hf.isInH1Interval
    have h1 := hZero (fun η ↦ (f η).re) hre
      (by rw [hf.left_eq_zero]; simp) (by rw [hf.right_eq_zero]; simp)
    have h2 := hZero (fun η ↦ (f η).im) him
      (by rw [hf.left_eq_zero]; simp) (by rw [hf.right_eq_zero]; simp)
    have hIntRe := intervalIntegrable_ofReal_of_real (intervalIntegrable_realH1_mul hRCont hre)
    have hIntIm := intervalIntegrable_ofReal_of_real (intervalIntegrable_realH1_mul hRCont him)
    have hdecomp : (fun η : ℝ ↦ ((R η : ℝ) : ℂ) * star (f η)) =
        fun η : ℝ ↦ ((R η * (f η).re : ℝ) : ℂ) -
          Complex.I * ((R η * (f η).im : ℝ) : ℂ) := by
      ext η; apply Complex.ext <;> simp
    rw [hdecomp,
      intervalIntegral.integral_sub hIntRe (IntervalIntegrable.const_mul hIntIm Complex.I),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, h1, h2]
    simp
  have hCR : ContinuousOn (fun η : ℝ ↦ ((R η : ℝ) : ℂ)) (Set.Ioo 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hRCont.mono Ioo_subset_Icc_self)
  exact Complex.ofReal_injective
    (TauCeti.eq_zero_on_Ioo_of_integral_mul_star_h1Zero hCR horth hy)

/-- **Master Green identity** on `(0, 1)` for a `C²([0, 1])` spatial slice `u` with continuous
time derivative `ut` against any `H¹(0, 1)` test function `φ`. -/
private lemma integral_landauResidual_mul_eq {Bi bτ H hτ dhτ : ℝ}
    {u ut φ : ℝ → ℝ} (huC2 : ContDiffOn ℝ 2 u (Set.Icc 0 1))
    (hutCont : ContinuousOn ut (Set.Icc 0 1)) (hφ : IsRealH1UnitInterval φ) :
    (∫ y in (0 : ℝ)..1,
      (ut y - y * (dhτ / hτ) * derivWithin u (Set.Icc 0 1) y -
        (1 / hτ ^ 2) * derivWithin (derivWithin u (Set.Icc 0 1)) (Set.Icc 0 1) y) * φ y) =
    ((∫ y in (0 : ℝ)..1, ut y * φ y) -
      (∫ y in (0 : ℝ)..1, y * (dhτ / hτ) * derivWithin u (Set.Icc 0 1) y * φ y) +
      (∫ y in (0 : ℝ)..1, (1 / hτ ^ 2) * derivWithin u (Set.Icc 0 1) y * deriv φ y) -
      (1 / hτ) * Bi * (bτ - H * u 0) * φ 0 + (dhτ / hτ) * u 1 * φ 1) +
    ((1 / hτ) * Bi * (bτ - H * u 0) + (1 / hτ ^ 2) * derivWithin u (Set.Icc 0 1) 0) * φ 0 -
    ((dhτ / hτ) * u 1 + (1 / hτ ^ 2) * derivWithin u (Set.Icc 0 1) 1) * φ 1 := by
  let u' := derivWithin u (Set.Icc 0 1)
  let u'' := derivWithin u' (Set.Icc 0 1)
  have hu'C1 : ContDiffOn ℝ 1 u' (Set.Icc 0 1) :=
    huC2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
  have hu'Cont : ContinuousOn u' (Set.Icc 0 1) := hu'C1.continuousOn
  have hu''Cont : ContinuousOn u'' (Set.Icc 0 1) :=
    hu'C1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hInt1 : IntervalIntegrable (fun y ↦ ut y * φ y) volume 0 1 :=
    intervalIntegrable_realH1_mul hutCont hφ
  have hInt2 : IntervalIntegrable (fun y ↦ y * (dhτ / hτ) * u' y * φ y) volume 0 1 := by
    have hc : ContinuousOn (fun y : ℝ ↦ y * (dhτ / hτ) * u' y) (Set.Icc 0 1) :=
      ((continuousOn_id.mul continuousOn_const).mul hu'Cont)
    exact intervalIntegrable_realH1_mul hc hφ
  have hInt3 : IntervalIntegrable (fun y ↦ (1 / hτ ^ 2) * u'' y * φ y) volume 0 1 :=
    intervalIntegrable_realH1_mul (continuousOn_const.mul hu''Cont) hφ
  have hsplit : (∫ y in (0 : ℝ)..1, (ut y - y * (dhτ / hτ) * u' y - (1 / hτ ^ 2) * u'' y) * φ y) =
      (∫ y in (0 : ℝ)..1, ut y * φ y) -
        (∫ y in (0 : ℝ)..1, y * (dhτ / hτ) * u' y * φ y) -
        (∫ y in (0 : ℝ)..1, (1 / hτ ^ 2) * u'' y * φ y) := by
    have hfun : (fun y ↦ (ut y - y * (dhτ / hτ) * u' y - (1 / hτ ^ 2) * u'' y) * φ y) =
        fun y ↦ (ut y * φ y - y * (dhτ / hτ) * u' y * φ y) - (1 / hτ ^ 2) * u'' y * φ y := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_sub (hInt1.sub hInt2) hInt3,
      intervalIntegral.integral_sub hInt1 hInt2]
  have hibp := integral_secondDeriv_mul_add_deriv_mul huC2 hφ
  have hu''_eq : (∫ y in (0 : ℝ)..1, u'' y * φ y) =
      ∫ y in (0 : ℝ)..1, deriv u' y * φ y :=
    integral_congr_Ioo fun y hy ↦ by
      dsimp only [u'']; rw [derivWithin_eq_deriv_on_Ioo u' hy]
  have hI3_eq : (∫ y in (0 : ℝ)..1, (1 / hτ ^ 2) * u'' y * φ y) =
      (1 / hτ ^ 2) * (u' 1 * φ 1 - u' 0 * φ 0) -
        ∫ y in (0 : ℝ)..1, (1 / hτ ^ 2) * u' y * deriv φ y := by
    have h1 : (∫ y in (0 : ℝ)..1, (1 / hτ ^ 2) * u'' y * φ y) =
        (1 / hτ ^ 2) * ∫ y in (0 : ℝ)..1, u'' y * φ y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    have h2 : (∫ y in (0 : ℝ)..1, (1 / hτ ^ 2) * u' y * deriv φ y) =
        (1 / hτ ^ 2) * ∫ y in (0 : ℝ)..1, u' y * deriv φ y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [h1, h2, hu''_eq]
    linear_combination (1 / hτ ^ 2) * hibp
  rw [hsplit, hI3_eq]
  ring

/-- **Strong–Weak Formulation Equivalence Theorem**:
for `C^{1,2}` space-time regular solutions `(w, h)` whose spatial slices `w(τ, ·)` belong to
`C²([0, 1])` with continuous time derivatives `∂_τ w(τ, ·)` on `[0, 1]`, `(w, h)` satisfies the
`H¹(0, 1)` weak formulation `SolvesWeakLandauModel` if and only if `(w, h)` solves the classical
Landau fixed-domain PDE problem `SolvesLandauModel`. -/
theorem solvesWeakLandauModel_iff_solvesLandauModel
    {Bi A₀ H h₀ Tstar : ℝ} (bDim σDim w₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (h : ℝ → ℝ)
    (hReg : IsFixedDomainRegular Tstar w)
    (hSmooth : ∀ τ ∈ Set.Ioo 0 Tstar,
      ContDiffOn ℝ 2 (w τ) (Set.Icc 0 1) ∧
      ContinuousOn (fun y ↦ deriv (fun τ' ↦ w τ' y) τ) (Set.Icc 0 1)) :
    SolvesWeakLandauModel Bi A₀ H h₀ Tstar bDim σDim w₀ w h ↔
      SolvesLandauModel Bi A₀ H h₀ Tstar bDim σDim w₀ w h := by
  rw [solvesWeakLandauModel_def, solvesLandauModel_def]
  constructor
  · rintro ⟨h0pos, hLpos, hLcont, hLdiff, _, _, hWeak, hODE, hInitW, hInitH⟩
    have hResCont : ∀ τ ∈ Set.Ioo 0 Tstar, ContinuousOn (fun η : ℝ ↦
        deriv (fun τ' ↦ w τ' η) τ - η * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) η -
          (1 / h τ ^ 2) * derivWithin (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1) η)
        (Set.Icc 0 1) := by
      intro τ hτ
      obtain ⟨hwC2, hutCont⟩ := hSmooth τ hτ
      have hu'C1 : ContDiffOn ℝ 1 (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1) :=
        hwC2.derivWithin (uniqueDiffOn_Icc zero_lt_one) (by norm_num)
      have hu''Cont : ContinuousOn
          (derivWithin (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1)) (Set.Icc 0 1) :=
        hu'C1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
      exact (hutCont.sub ((continuousOn_id.mul continuousOn_const).mul hu'C1.continuousOn)).sub
        (continuousOn_const.mul hu''Cont)
    have hResVanish : ∀ τ ∈ Set.Ioo 0 Tstar, ∀ η ∈ Set.Ioo 0 1,
        deriv (fun τ' ↦ w τ' η) τ - η * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) η -
          (1 / h τ ^ 2) * derivWithin (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1) η = 0 := by
      intro τ hτ η hη
      obtain ⟨hwC2, hutCont⟩ := hSmooth τ hτ
      refine eq_zero_on_Ioo_of_real_integral (hResCont τ hτ) (fun ψ hψ hψ0 hψ1 ↦ ?_) hη
      rw [integral_landauResidual_mul_eq hwC2 hutCont hψ, hWeak τ hτ ψ hψ, hψ0, hψ1]
      ring
    refine ⟨h0pos, hLpos, hLcont, hLdiff, hReg, ?_, ?_, ?_, hODE, hInitW, hInitH⟩
    · intro τ y hτy
      rw [mem_fixedDomain_iff] at hτy
      have hR := hResVanish τ hτy.1 y hτy.2
      rwa [derivWithin_eq_deriv_on_Ioo (derivWithin (w τ) (Set.Icc 0 1)) hτy.2] at hR
    · intro τ hτ
      have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
      obtain ⟨hwC2, hutCont⟩ := hSmooth τ hτ
      let φL : ℝ → ℝ := fun η ↦ (TauCeti.leftAffineTest 0 1 η).re
      have hφL : IsRealH1UnitInterval φL :=
        (isRealH1UnitInterval_parts (TauCeti.isInH1Interval_leftAffineTest 0 1)).1
      have hGreen := integral_landauResidual_mul_eq (Bi := Bi) (bτ := bDim τ) (H := H)
        (hτ := h τ) (dhτ := deriv h τ) hwC2 hutCont hφL
      rw [hWeak τ hτ φL hφL] at hGreen
      have hφL0 : φL 0 = 1 := by simp [φL]
      have hφL1 : φL 1 = 0 := by simp [φL]
      rw [hφL0, hφL1] at hGreen
      have hVolZero : (∫ η in (0 : ℝ)..1,
          (deriv (fun τ' ↦ w τ' η) τ - η * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) η -
            (1 / h τ ^ 2) * derivWithin (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1) η) *
              φL η) = 0 := by
        refine (integral_congr_Ioo (g := fun _ ↦ 0) fun η hη ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [hResVanish τ hτ η hη, zero_mul]
      rw [hVolZero] at hGreen
      have hEq : (1 / h τ) * Bi * (bDim τ - H * w τ 0) +
          (1 / h τ ^ 2) * derivWithin (w τ) (Set.Icc 0 1) 0 = 0 := by
        linear_combination -hGreen
      have hMul := congrArg (fun x ↦ h τ * x) hEq
      have halg : h τ * ((1 / h τ) * Bi * (bDim τ - H * w τ 0) +
          (1 / h τ ^ 2) * derivWithin (w τ) (Set.Icc 0 1) 0) =
          Bi * (bDim τ - H * w τ 0) - -(1 / h τ) * derivWithin (w τ) (Set.Icc 0 1) 0 := by
        field_simp [hL.ne']; ring
      rw [halg, mul_zero, sub_eq_zero] at hMul
      exact hMul.symm
    · intro τ hτ
      have hL : 0 < h τ := hLpos τ (Ioo_subset_Icc_self hτ)
      obtain ⟨hwC2, hutCont⟩ := hSmooth τ hτ
      let φR : ℝ → ℝ := fun η ↦ (TauCeti.rightAffineTest 0 1 η).re
      have hφR : IsRealH1UnitInterval φR :=
        (isRealH1UnitInterval_parts (TauCeti.isInH1Interval_rightAffineTest 0 1)).1
      have hGreen := integral_landauResidual_mul_eq (Bi := Bi) (bτ := bDim τ) (H := H)
        (hτ := h τ) (dhτ := deriv h τ) hwC2 hutCont hφR
      rw [hWeak τ hτ φR hφR] at hGreen
      have hφR0 : φR 0 = 0 := by simp [φR]
      have hφR1 : φR 1 = 1 := by simp [φR]
      rw [hφR0, hφR1] at hGreen
      have hVolZero : (∫ η in (0 : ℝ)..1,
          (deriv (fun τ' ↦ w τ' η) τ - η * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) η -
            (1 / h τ ^ 2) * derivWithin (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1) η) *
              φR η) = 0 := by
        refine (integral_congr_Ioo (g := fun _ ↦ 0) fun η hη ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [hResVanish τ hτ η hη, zero_mul]
      rw [hVolZero] at hGreen
      have hEq : (deriv h τ / h τ) * w τ 1 +
          (1 / h τ ^ 2) * derivWithin (w τ) (Set.Icc 0 1) 1 = 0 := by
        linear_combination hGreen
      have hMul := congrArg (fun x ↦ h τ * x) hEq
      have halg : h τ * ((deriv h τ / h τ) * w τ 1 +
          (1 / h τ ^ 2) * derivWithin (w τ) (Set.Icc 0 1) 1) =
          deriv h τ * w τ 1 - -(1 / h τ) * derivWithin (w τ) (Set.Icc 0 1) 1 := by
        field_simp [hL.ne']; ring
      rw [halg, mul_zero, sub_eq_zero] at hMul
      exact hMul.symm
  · rintro ⟨h0pos, hLpos, hLcont, hLdiff, hwReg, hPDE, hBC0, hBC1, hODE, hInitW, hInitH⟩
    refine ⟨h0pos, hLpos, hLcont, hLdiff, hwReg.1,
      fun τ hτ ↦ ⟨isRealH1UnitInterval_of_contDiffOn2 (hSmooth τ hτ).1, (hSmooth τ hτ).2⟩,
      ?_, hODE, hInitW, hInitH⟩
    intro τ hτ φ hφ
    obtain ⟨hwC2, hutCont⟩ := hSmooth τ hτ
    have hGreen := integral_landauResidual_mul_eq (Bi := Bi) (bτ := bDim τ) (H := H)
      (hτ := h τ) (dhτ := deriv h τ) hwC2 hutCont hφ
    have hVolZero : (∫ y in (0 : ℝ)..1,
        (deriv (fun τ' ↦ w τ' y) τ - y * (deriv h τ / h τ) * derivWithin (w τ) (Set.Icc 0 1) y -
          (1 / h τ ^ 2) * derivWithin (derivWithin (w τ) (Set.Icc 0 1)) (Set.Icc 0 1) y) *
          φ y) = 0 := by
      refine (integral_congr_Ioo (g := fun _ ↦ 0) fun y hy ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [derivWithin_eq_deriv_on_Ioo (derivWithin (w τ) (Set.Icc 0 1)) hy,
        hPDE τ y ⟨hτ, hy⟩, zero_mul]
    have hB0 : (1 / h τ) * Bi * (bDim τ - H * w τ 0) +
        (1 / h τ ^ 2) * derivWithin (w τ) (Set.Icc 0 1) 0 = 0 := by
      have hb := congrArg (fun x ↦ (1 / h τ) * x) (hBC0 τ hτ)
      linear_combination -hb
    have hB1 : (deriv h τ / h τ) * w τ 1 +
        (1 / h τ ^ 2) * derivWithin (w τ) (Set.Icc 0 1) 1 = 0 := by
      have hb := congrArg (fun x ↦ (1 / h τ) * x) (hBC1 τ hτ)
      linear_combination -hb
    rw [hVolZero, hB0, hB1] at hGreen
    simp only [zero_mul, add_zero, sub_zero] at hGreen
    exact hGreen.symm

end Papers.arxiv_2012_07591
end
