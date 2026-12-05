module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Timsit, "Moduli of Legendrian
   foliations and quadratic differentials in the Heisenberg group", arXiv:2012.02694,
   https://arxiv.org/abs/2012.02694, DOI: https://doi.org/10.2140/pjm.2021.314.233. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Quasiconformal.Modulus
public import PaperLib.Geometry.StrebelDessinModuli.QuadraticDifferential.Divisor
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Planar Quadratic Differentials, Trajectories, and Curve-Family `2`-Modulus

Foundational definitions and properties from the Introduction and Section 1.2 of Robin Timsit,
*Moduli of Legendrian foliations and quadratic differentials in the Heisenberg group*
(`arXiv:2012.02694`):

1. **Planar quadratic differentials, trajectories, `q`-length, and `q`-area** (Introduction):
   `planarCoeff`, `ofPlanarCoeff`, `forall_holomorphicAt_iff_diffOn_planarCoeff`,
   `IsPlanarHorizontalTrajectoryOn`, `IsPlanarVerticalTrajectoryOn`, `planarQLength`, `planarQArea`.
2. **Planar curve-family `2`-modulus, ratio characterization, extremal length, and bridge to
   `MeasureTheory.curvePModulus`** (Section 1.2): `planarLineIntegral`,
   `planarAdmissibleDensities`, `measurable_indicator_iff_measurable_domRestrict`,
   `planarModulus2`, `IsExtremalPlanarDensity`, `planarMinLength`, `planarEnergy2`,
   `planarExtremalLength`, `planar_inv_div_eq_of_guarded`, `planarModulus2_eq_sInf_ratio`,
   `planarModulus2_eq_sInf_ratio_of_pos`, `planarExtremalLength_eq_inv_planarModulus2`,
   `planarModulus2_eq_curvePModulus_restrict`.

## Main declarations

* `Papers.arxiv_2012_02694.planarCoeff`, `Papers.arxiv_2012_02694.ofPlanarCoeff`,
  `Papers.arxiv_2012_02694.forall_holomorphicAt_iff_diffOn_planarCoeff`.
* `Papers.arxiv_2012_02694.IsPlanarHorizontalTrajectoryOn`,
  `Papers.arxiv_2012_02694.IsPlanarVerticalTrajectoryOn`,
  `Papers.arxiv_2012_02694.planarQLength`, `Papers.arxiv_2012_02694.planarQArea`.
* `Papers.arxiv_2012_02694.planarLineIntegral`,
  `Papers.arxiv_2012_02694.planarAdmissibleDensities`,
  `Papers.arxiv_2012_02694.measurable_indicator_iff_measurable_domRestrict`,
  `Papers.arxiv_2012_02694.planarModulus2`, `Papers.arxiv_2012_02694.IsExtremalPlanarDensity`,
  `Papers.arxiv_2012_02694.planarMinLength`, `Papers.arxiv_2012_02694.planarEnergy2`,
  `Papers.arxiv_2012_02694.planarModulus2_eq_sInf_ratio`,
  `Papers.arxiv_2012_02694.planarModulus2_eq_sInf_ratio_of_pos`,
  `Papers.arxiv_2012_02694.planarExtremalLength`,
  `Papers.arxiv_2012_02694.planar_inv_div_eq_of_guarded`,
  `Papers.arxiv_2012_02694.planarExtremalLength_eq_inv_planarModulus2`,
  `Papers.arxiv_2012_02694.planarModulus2_eq_curvePModulus_restrict`.

## Source correspondence

* `main.tex`: Introduction (lines 80–95) and
  (lines 234–248).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory Metric PaperLib.MeasureTheory Set Topology
  TauCeti.RiemannSurface TauCeti.RiemannSurface.QuadraticDifferential
open scoped ENNReal Manifold NNReal Real

/-! ### Planar quadratic differentials, trajectories, `q`-length, and `q`-area -/

/-- The global complex coefficient function `f : ℂ → ℂ` of a planar quadratic differential
`q = f(z) dz^{\otimes 2}` on `ℂ`, obtained by evaluating `q` along
`(NormedSpace.fromTangentSpace z).symm 1`. -/
def planarCoeff (q : QuadraticDifferential ℂ) (z : ℂ) : ℂ :=
  q.evalDiag z ((NormedSpace.fromTangentSpace z).symm 1)

/-- Definitional unfolding of `planarCoeff`. -/
theorem planarCoeff_def (q : QuadraticDifferential ℂ) (z : ℂ) :
    planarCoeff q z = q.evalDiag z ((NormedSpace.fromTangentSpace z).symm 1) := rfl

/-- Construct a planar quadratic differential `f(z) dz^{\otimes 2}` on `ℂ` from `f : ℂ → ℂ`. -/
def ofPlanarCoeff (f : ℂ → ℂ) : QuadraticDifferential ℂ :=
  fun z ↦
    let e : TangentSpace 𝓘(ℂ) z →L[ℂ] ℂ :=
      (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).toContinuousLinearMap
    f z • e.smulRight e

/-- Definitional unfolding of `ofPlanarCoeff`. -/
theorem ofPlanarCoeff_def (f : ℂ → ℂ) :
    ofPlanarCoeff f = fun z ↦
      let e : TangentSpace 𝓘(ℂ) z →L[ℂ] ℂ :=
        (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).toContinuousLinearMap
      f z • e.smulRight e := rfl

@[simp, grind =]
theorem ofPlanarCoeff_apply (f : ℂ → ℂ) (z : ℂ) (v w : TangentSpace 𝓘(ℂ) z) :
    ofPlanarCoeff f z v w =
      f z * (NormedSpace.fromTangentSpace (𝕜 := ℂ) z v *
        NormedSpace.fromTangentSpace (𝕜 := ℂ) z w) := by
  simp only [ofPlanarCoeff_def, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul]

@[simp, grind =]
theorem planarCoeff_ofPlanarCoeff (f : ℂ → ℂ) : planarCoeff (ofPlanarCoeff f) = f := by
  ext z; simp [planarCoeff_def, evalDiag_def]

@[simp, grind =]
theorem evalDiag_eq_planarCoeff_mul_sq (q : QuadraticDifferential ℂ) (z w : ℂ) :
    q.evalDiag z ((NormedSpace.fromTangentSpace z).symm w) = planarCoeff q z * w ^ 2 := by
  have hw : (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).symm w =
      w • (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).symm 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hw, evalDiag_smul_vec, planarCoeff_def, mul_comm]

@[simp, grind =]
theorem ofPlanarCoeff_planarCoeff (q : QuadraticDifferential ℂ) :
    ofPlanarCoeff (planarCoeff q) = q := by
  funext z
  refine bilinear_ext (v := (NormedSpace.fromTangentSpace (𝕜 := ℂ) z).symm (1 : ℂ)) ?_ ?_
  · intro h0
    have h1 := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℂ) z) h0
    simp at h1
  · simp [planarCoeff_def, evalDiag_def]

@[simp, grind =]
theorem planarCoeff_zero : planarCoeff (0 : QuadraticDifferential ℂ) = 0 := rfl

@[simp, grind =]
theorem planarCoeff_add (q₁ q₂ : QuadraticDifferential ℂ) :
    planarCoeff (q₁ + q₂) = planarCoeff q₁ + planarCoeff q₂ := rfl

@[simp, grind =]
theorem planarCoeff_neg (q : QuadraticDifferential ℂ) :
    planarCoeff (-q) = -planarCoeff q := rfl

@[simp, grind =]
theorem planarCoeff_sub (q₁ q₂ : QuadraticDifferential ℂ) :
    planarCoeff (q₁ - q₂) = planarCoeff q₁ - planarCoeff q₂ := rfl

@[simp, grind =]
theorem planarCoeff_const_smul (c : ℂ) (q : QuadraticDifferential ℂ) :
    planarCoeff (c • q) = c • planarCoeff q := rfl

@[simp, grind =]
theorem coeff_refl_eq_planarCoeff (q : QuadraticDifferential ℂ) :
    q.coeff (OpenPartialHomeomorph.refl ℂ) = planarCoeff q := by
  ext w
  rw [coeff_def, planarCoeff_def, evalDiag_def, OpenPartialHomeomorph.refl_symm]
  change q (id w) (mfderiv 𝓘(ℂ) 𝓘(ℂ) id w ((NormedSpace.fromTangentSpace w).symm 1))
    (mfderiv 𝓘(ℂ) 𝓘(ℂ) id w ((NormedSpace.fromTangentSpace w).symm 1)) =
    q w ((NormedSpace.fromTangentSpace w).symm 1) ((NormedSpace.fromTangentSpace w).symm 1)
  rw [mfderiv_id, ContinuousLinearMap.id_apply, id_eq]

/-- Chart coefficient of `q` in the standard identity chart `chartAt ℂ z` equals `planarCoeff q`. -/
theorem coeff_chartAt_eq_planarCoeff (q : QuadraticDifferential ℂ) (z : ℂ) :
    q.coeff (chartAt ℂ z) = planarCoeff q := by
  rw [chartAt_self_eq, coeff_refl_eq_planarCoeff]

/-- A planar quadratic differential `q` is holomorphic at `z` iff `planarCoeff q` is analytic at
`z`. -/
theorem holomorphicAt_iff_analyticAt_planarCoeff (q : QuadraticDifferential ℂ) (z : ℂ) :
    q.HolomorphicAt z ↔ AnalyticAt ℂ (planarCoeff q) z := by
  rw [holomorphicAt_def, coeff_chartAt_eq_planarCoeff, chartAt_self_eq]; rfl

/-- On an open planar set `U ⊆ ℂ`, `q` is holomorphic at every point of `U` iff `planarCoeff q` is
complex differentiable on `U`. -/
theorem forall_holomorphicAt_iff_diffOn_planarCoeff {q : QuadraticDifferential ℂ}
    {U : Set ℂ} (hU : IsOpen U) :
    (∀ z ∈ U, q.HolomorphicAt z) ↔ DifferentiableOn ℂ (planarCoeff q) U := by
  simp_rw [holomorphicAt_iff_analyticAt_planarCoeff]
  exact Complex.analyticOnNhd_iff_differentiableOn hU

/-- A `C^1` curve `γ : ℝ → ℂ` on `I` is a **horizontal trajectory** of `q` if `q(γ'(s))` is
real and strictly positive at every `s ∈ I`. -/
def IsPlanarHorizontalTrajectoryOn (q : QuadraticDifferential ℂ) (I : Set ℝ) (γ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 1 γ I ∧
    ∀ s ∈ I,
      (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).im = 0 ∧
        0 < (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).re

/-- Definitional unfolding of `IsPlanarHorizontalTrajectoryOn`. -/
theorem isPlanarHorizontalTrajectoryOn_def (q : QuadraticDifferential ℂ) (I : Set ℝ)
    (γ : ℝ → ℂ) :
    IsPlanarHorizontalTrajectoryOn q I γ ↔
      ContDiffOn ℝ 1 γ I ∧
        ∀ s ∈ I,
          (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).im = 0 ∧
            0 < (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).re :=
  Iff.rfl

@[simp, grind =]
theorem isPlanarHorizontalTrajectoryOn_iff_planarCoeff {q : QuadraticDifferential ℂ} {I : Set ℝ}
    {γ : ℝ → ℂ} :
    IsPlanarHorizontalTrajectoryOn q I γ ↔
      ContDiffOn ℝ 1 γ I ∧
        ∀ s ∈ I,
          (planarCoeff q (γ s) * (deriv γ s) ^ 2).im = 0 ∧
            0 < (planarCoeff q (γ s) * (deriv γ s) ^ 2).re := by
  simp [isPlanarHorizontalTrajectoryOn_def]

/-- A `C^1` curve `γ : ℝ → ℂ` on `I` is a **vertical trajectory** of `q` if `q(γ'(s))` is real
and strictly negative at every `s ∈ I`. -/
def IsPlanarVerticalTrajectoryOn (q : QuadraticDifferential ℂ) (I : Set ℝ) (γ : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 1 γ I ∧
    ∀ s ∈ I,
      (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).im = 0 ∧
        (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).re < 0

/-- Definitional unfolding of `IsPlanarVerticalTrajectoryOn`. -/
theorem isPlanarVerticalTrajectoryOn_def (q : QuadraticDifferential ℂ) (I : Set ℝ) (γ : ℝ → ℂ) :
    IsPlanarVerticalTrajectoryOn q I γ ↔
      ContDiffOn ℝ 1 γ I ∧
        ∀ s ∈ I,
          (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).im = 0 ∧
            (q.evalDiag (γ s) ((NormedSpace.fromTangentSpace (γ s)).symm (deriv γ s))).re < 0 :=
  Iff.rfl

@[simp, grind =]
theorem isPlanarVerticalTrajectoryOn_iff_neg {q : QuadraticDifferential ℂ} {I : Set ℝ}
    {γ : ℝ → ℂ} :
    IsPlanarVerticalTrajectoryOn q I γ ↔ IsPlanarHorizontalTrajectoryOn (-q) I γ := by
  simp only [isPlanarVerticalTrajectoryOn_def, isPlanarHorizontalTrajectoryOn_iff_planarCoeff,
    evalDiag_eq_planarCoeff_mul_sq, planarCoeff_neg, Pi.neg_apply, neg_mul, neg_im, neg_eq_zero,
    neg_re, Left.neg_pos_iff]

/-- The **`q`-length** `l_q(γ) = ∫_I √|q(γ(s))| ‖γ'(s)‖ ds` of a curve `γ : ℝ → ℂ` on `I`. -/
def planarQLength (q : QuadraticDifferential ℂ) (I : Set ℝ) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ s in I, ENNReal.ofReal (√‖planarCoeff q (γ s)‖ * ‖deriv γ s‖)

/-- Definitional unfolding of `planarQLength`. -/
theorem planarQLength_def (q : QuadraticDifferential ℂ) (I : Set ℝ) (γ : ℝ → ℂ) :
    planarQLength q I γ = ∫⁻ s in I, ENNReal.ofReal (√‖planarCoeff q (γ s)‖ * ‖deriv γ s‖) := rfl

@[simp, grind =]
theorem planarQLength_neg (q : QuadraticDifferential ℂ) (I : Set ℝ) (γ : ℝ → ℂ) :
    planarQLength (-q) I γ = planarQLength q I γ := by simp [planarQLength_def]

/-- The **`q`-area** `Area_q(U) = ∫_U |q(z)| dL²(z)` of a planar set `U ⊆ ℂ`. -/
def planarQArea (q : QuadraticDifferential ℂ) (U : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ z in U, ENNReal.ofReal ‖planarCoeff q z‖

/-- Definitional unfolding of `planarQArea`. -/
theorem planarQArea_def (q : QuadraticDifferential ℂ) (U : Set ℂ) :
    planarQArea q U = ∫⁻ z in U, ENNReal.ofReal ‖planarCoeff q z‖ := rfl

@[simp, grind =]
theorem planarQArea_neg (q : QuadraticDifferential ℂ) (U : Set ℂ) :
    planarQArea (-q) U = planarQArea q U := by simp [planarQArea_def]

/-- Along any horizontal trajectory on `I`, both `deriv γ s` and `planarCoeff q (γ s)` are
everywhere nonzero on `I`. -/
theorem IsPlanarHorizontalTrajectoryOn.deriv_ne_zero_and_planarCoeff_ne_zero
    {q : QuadraticDifferential ℂ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsPlanarHorizontalTrajectoryOn q I γ) {s : ℝ} (hs : s ∈ I) :
    deriv γ s ≠ 0 ∧ planarCoeff q (γ s) ≠ 0 := by
  have hpos := (isPlanarHorizontalTrajectoryOn_iff_planarCoeff.mp hγ).2 s hs |>.2
  have hprod : planarCoeff q (γ s) * (deriv γ s) ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos
  exact ⟨fun hd ↦ hprod (by simp [hd]), fun hq ↦ hprod (by simp [hq])⟩

/-- Along a horizontal trajectory, `Re(q(γ(s)) γ'(s)^2) = |q(γ(s))| ‖γ'(s)‖^2`. -/
theorem IsPlanarHorizontalTrajectoryOn.re_planarCoeff_mul_deriv_sq
    {q : QuadraticDifferential ℂ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsPlanarHorizontalTrajectoryOn q I γ) {s : ℝ} (hs : s ∈ I) :
    (planarCoeff q (γ s) * (deriv γ s) ^ 2).re = ‖planarCoeff q (γ s)‖ * ‖deriv γ s‖ ^ 2 := by
  obtain ⟨him, hre⟩ := (isPlanarHorizontalTrajectoryOn_iff_planarCoeff.mp hγ).2 s hs
  set w := planarCoeff q (γ s) * (deriv γ s) ^ 2
  have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hnorm : ‖w‖ = w.re := by
    conv_lhs => rw [hw]
    rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
  simpa [w, norm_mul, norm_pow] using hnorm.symm

/-- Along a horizontal trajectory, `√(Re(q(γ(s)) γ'(s)^2)) = √|q(γ(s))| ‖γ'(s)‖`. -/
theorem IsPlanarHorizontalTrajectoryOn.sqrt_re_planarCoeff_mul_deriv_sq
    {q : QuadraticDifferential ℂ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hγ : IsPlanarHorizontalTrajectoryOn q I γ) {s : ℝ} (hs : s ∈ I) :
    √((planarCoeff q (γ s) * (deriv γ s) ^ 2).re) = √‖planarCoeff q (γ s)‖ * ‖deriv γ s‖ := by
  rw [hγ.re_planarCoeff_mul_deriv_sq hs, Real.sqrt_mul (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

/-- On a nonempty open set `I ⊆ ℝ`, a horizontal trajectory with a.e.-measurable `planarCoeff q ∘ γ`
has strictly positive `q`-length. -/
theorem IsPlanarHorizontalTrajectoryOn.planarQLength_pos_of_aemeasurable
    {q : QuadraticDifferential ℂ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hI : IsOpen I) (hne : I.Nonempty) (hγ : IsPlanarHorizontalTrajectoryOn q I γ)
    (hqm : AEMeasurable (planarCoeff q ∘ γ) (volume.restrict I)) :
    0 < planarQLength q I γ ∧ ∀ s ∈ I, deriv γ s ≠ 0 ∧ planarCoeff q (γ s) ≠ 0 := by
  refine ⟨?_, fun s hs ↦ hγ.deriv_ne_zero_and_planarCoeff_ne_zero hs⟩
  rw [planarQLength_def, pos_iff_ne_zero]; intro hzero
  have hae := (setLIntegral_eq_zero_iff' hI.measurableSet
    ((hqm.norm.sqrt.mul (measurable_deriv γ).norm.aemeasurable).ennreal_ofReal)).mp hzero
  have hae_I : ∀ᵐ s ∂volume.restrict I, False := by
    rw [ae_restrict_iff' hI.measurableSet]
    filter_upwards [hae] with s hs_zero hsI
    obtain ⟨hd, hq⟩ := hγ.deriv_ne_zero_and_planarCoeff_ne_zero hsI
    exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hq))
      (norm_pos_iff.mpr hd))).ne' (hs_zero hsI)
  rw [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at hae_I
  exact (hI.measure_pos volume hne).ne' hae_I

/-- On a nonempty open set `I ⊆ ℝ`, a horizontal trajectory along which `planarCoeff q` is
continuous has strictly positive `q`-length. -/
theorem IsPlanarHorizontalTrajectoryOn.planarQLength_pos
    {q : QuadraticDifferential ℂ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hI : IsOpen I) (hne : I.Nonempty) (hγ : IsPlanarHorizontalTrajectoryOn q I γ)
    (hq : ContinuousOn (planarCoeff q) (γ '' I)) :
    0 < planarQLength q I γ ∧ ∀ s ∈ I, deriv γ s ≠ 0 ∧ planarCoeff q (γ s) ≠ 0 :=
  hγ.planarQLength_pos_of_aemeasurable hI hne
    ((hq.comp hγ.1.continuousOn (mapsTo_image γ I)).aestronglyMeasurable
      hI.measurableSet).aemeasurable

/-- On a nonempty open set `I ⊆ ℝ`, a horizontal trajectory along which `q` is holomorphic has
strictly positive `q`-length. -/
theorem IsPlanarHorizontalTrajectoryOn.planarQLength_pos_of_holomorphicAt
    {q : QuadraticDifferential ℂ} {I : Set ℝ} {γ : ℝ → ℂ}
    (hI : IsOpen I) (hne : I.Nonempty) (hγ : IsPlanarHorizontalTrajectoryOn q I γ)
    (hq : ∀ s ∈ I, q.HolomorphicAt (γ s)) :
    0 < planarQLength q I γ ∧ ∀ s ∈ I, deriv γ s ≠ 0 ∧ planarCoeff q (γ s) ≠ 0 := by
  refine hγ.planarQLength_pos hI hne ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ((holomorphicAt_iff_analyticAt_planarCoeff q (γ s)).mp
    (hq s hs)).continuousAt.continuousWithinAt

/-! ### Planar curve-family `2`-modulus, ratio characterization, extremal length,
and bridge to `MeasureTheory.curvePModulus` -/

/-- Parametric line integral `∫_I ρ(γ(s)) ‖γ'(s)‖ ds` along `γ : ℝ → ℂ` over `I ⊆ ℝ`. -/
def planarLineIntegral (I : Set ℝ) (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ s in I, ρ (γ s) * ENNReal.ofReal ‖deriv γ s‖

/-- Definitional unfolding of `planarLineIntegral`. -/
theorem planarLineIntegral_def (I : Set ℝ) (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) :
    planarLineIntegral I ρ γ = ∫⁻ s in I, ρ (γ s) * ENNReal.ofReal ‖deriv γ s‖ := rfl

@[simp, grind =]
theorem planarLineIntegral_zero (I : Set ℝ) (γ : ℝ → ℂ) :
    planarLineIntegral I 0 γ = 0 := by simp [planarLineIntegral_def]

/-- Pull out a finite constant scalar from `planarLineIntegral`. -/
theorem planarLineIntegral_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (I : Set ℝ) (ρ : ℂ → ℝ≥0∞)
    (γ : ℝ → ℂ) : planarLineIntegral I (fun z ↦ c * ρ z) γ = c * planarLineIntegral I ρ γ := by
  simp only [planarLineIntegral_def, mul_assoc]; exact lintegral_const_mul' c _ hc

/-- Pointwise monotonicity of `planarLineIntegral` in the Borel density `ρ`. -/
theorem planarLineIntegral_mono {I : Set ℝ} {ρ₁ ρ₂ : ℂ → ℝ≥0∞} (h : ρ₁ ≤ ρ₂) (γ : ℝ → ℂ) :
    planarLineIntegral I ρ₁ γ ≤ planarLineIntegral I ρ₂ γ := by
  rw [planarLineIntegral_def, planarLineIntegral_def]; gcongr; exact h _

/-- Express `planarQLength` as `planarLineIntegral` of `z ↦ ENNReal.ofReal √‖planarCoeff q z‖`. -/
theorem planarQLength_eq_planarLineIntegral (q : QuadraticDifferential ℂ) (I : Set ℝ)
    (γ : ℝ → ℂ) :
    planarQLength q I γ = planarLineIntegral I (fun z ↦ ENNReal.ofReal √‖planarCoeff q z‖) γ := by
  rw [planarQLength_def, planarLineIntegral_def]; congr 1 with s
  exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)

/-- Borel densities `ρ` on `U ⊆ ℂ` with `planarLineIntegral I ρ γ ≥ 1` for all `γ ∈ Γ`. -/
def planarAdmissibleDensities (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) : Set (ℂ → ℝ≥0∞) :=
  {ρ | Measurable (U.domRestrict ρ) ∧ ∀ γ ∈ Γ, 1 ≤ planarLineIntegral I ρ γ}

/-- Definitional unfolding of `planarAdmissibleDensities`. -/
theorem planarAdmissibleDensities_def (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) :
    planarAdmissibleDensities U I Γ =
      {ρ | Measurable (U.domRestrict ρ) ∧ ∀ γ ∈ Γ, 1 ≤ planarLineIntegral I ρ γ} := rfl

@[simp, grind =]
theorem mem_planarAdmissibleDensities_iff {U : Set ℂ} {I : Set ℝ}
    {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞} :
    ρ ∈ planarAdmissibleDensities U I Γ ↔
      Measurable (U.domRestrict ρ) ∧ ∀ γ ∈ Γ, 1 ≤ planarLineIntegral I ρ γ := Iff.rfl

/-- On a measurable set `U`, measurability of the zero-extended indicator `U.indicator ρ` is
equivalent to measurability of the domain restriction `U.domRestrict ρ`. -/
theorem measurable_indicator_iff_measurable_domRestrict {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Zero β] {U : Set α} (hU : MeasurableSet U)
    {ρ : α → β} : Measurable (U.indicator ρ) ↔ Measurable (U.domRestrict ρ) := by
  constructor
  · intro hm; rw [show U.domRestrict ρ = (U.indicator ρ) ∘ Subtype.val by ext ⟨z, hz⟩; simp [hz]]
    exact hm.comp measurable_subtype_coe
  · intro hm s hs
    by_cases h0 : (0 : β) ∈ s
    · have hpre : U.indicator ρ ⁻¹' s = Uᶜ ∪ Subtype.val '' (U.domRestrict ρ ⁻¹' s) := by
        ext z; by_cases hz : z ∈ U
        · simp [hz]
        · simp [hz, h0]
      rw [hpre]; exact hU.compl.union (hU.subtype_image (hm hs))
    · have hpre : U.indicator ρ ⁻¹' s = Subtype.val '' (U.domRestrict ρ ⁻¹' s) := by
        ext z; by_cases hz : z ∈ U
        · simp [hz]
        · simp [hz, h0]
      rw [hpre]; exact hU.subtype_image (hm hs)

/-- Admissibility of `U.indicator ρ` is equivalent to admissibility of `ρ` whenever all curves map
`I` into `U`. -/
theorem indicator_mem_planarAdmissibleDensities_iff {U : Set ℂ} {I : Set ℝ} {Γ : Set (ℝ → ℂ)}
    (hI : MeasurableSet I) (hmaps : ∀ γ ∈ Γ, MapsTo γ I U) {ρ : ℂ → ℝ≥0∞} :
    U.indicator ρ ∈ planarAdmissibleDensities U I Γ ↔ ρ ∈ planarAdmissibleDensities U I Γ := by
  have hres : U.domRestrict (U.indicator ρ) = U.domRestrict ρ := by ext ⟨z, hz⟩; simp [hz]
  have hlin : ∀ γ ∈ Γ, planarLineIntegral I (U.indicator ρ) γ = planarLineIntegral I ρ γ := by
    intro γ hγ; rw [planarLineIntegral_def, planarLineIntegral_def]
    refine setLIntegral_congr_fun hI fun s hs ↦ ?_; rw [indicator_of_mem (hmaps γ hγ hs)]
  simp only [mem_planarAdmissibleDensities_iff, hres]
  exact and_congr_right fun _ ↦ forall₂_congr fun γ hγ ↦ by rw [hlin γ hγ]

/-- Every density admissible on a measurable set `U` has measurable indicator `U.indicator ρ`. -/
theorem measurable_indicator_of_mem_planarAdmissibleDensities {U : Set ℂ} (hU : MeasurableSet U)
    {I : Set ℝ} {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞} (hρ : ρ ∈ planarAdmissibleDensities U I Γ) :
    Measurable (U.indicator ρ) :=
  (measurable_indicator_iff_measurable_domRestrict hU).mpr hρ.1

/-- The **`2`-modulus** `M_2(Γ) = inf_{ρ ∈ adm(Γ)} ∫_U ρ(z)^2 dL^2(z)`. -/
def planarModulus2 (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  sInf ((fun ρ : ℂ → ℝ≥0∞ ↦ ∫⁻ z in U, ρ z ^ (2 : ℝ)) '' planarAdmissibleDensities U I Γ)

/-- Definitional unfolding of `planarModulus2`. -/
theorem planarModulus2_def (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) :
    planarModulus2 U I Γ =
      sInf ((fun ρ : ℂ → ℝ≥0∞ ↦ ∫⁻ z in U, ρ z ^ (2 : ℝ)) '' planarAdmissibleDensities U I Γ) :=
  rfl

@[simp, grind =]
theorem planarModulus2_empty (U : Set ℂ) (I : Set ℝ) : planarModulus2 U I ∅ = 0 := by
  rw [← nonpos_iff_eq_zero, planarModulus2_def]
  have h0 : (0 : ℂ → ℝ≥0∞) ∈ planarAdmissibleDensities U I ∅ :=
    ⟨measurable_const, fun _ h ↦ False.elim h⟩
  have hmem : (0 : ℝ≥0∞) ∈
      (fun ρ : ℂ → ℝ≥0∞ ↦ ∫⁻ z in U, ρ z ^ (2 : ℝ)) '' planarAdmissibleDensities U I ∅ :=
    ⟨0, h0, by simp⟩
  exact sInf_le hmem

/-- Monotonicity of `planarModulus2` with respect to inclusion of curve families. -/
theorem planarModulus2_mono {U : Set ℂ} {I : Set ℝ} {Γ₁ Γ₂ : Set (ℝ → ℂ)} (h : Γ₁ ⊆ Γ₂) :
    planarModulus2 U I Γ₁ ≤ planarModulus2 U I Γ₂ :=
  sInf_le_sInf (image_mono fun _ hρ ↦ ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (h hγ)⟩)

/-- For curves mapping a measurable set `I` into a measurable set `U`, `planarModulus2` coincides
with the infimum over globally measurable Borel densities on `ℂ`. -/
theorem planarModulus2_eq_sInf_measurable {U : Set ℂ} (hU : MeasurableSet U) {I : Set ℝ}
    (hI : MeasurableSet I) {Γ : Set (ℝ → ℂ)} (hmaps : ∀ γ ∈ Γ, MapsTo γ I U) :
    planarModulus2 U I Γ =
      sInf ((fun ρ : ℂ → ℝ≥0∞ ↦ ∫⁻ z in U, ρ z ^ (2 : ℝ)) ''
        {ρ | Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ planarLineIntegral I ρ γ}) := by
  rw [planarModulus2_def]; refine le_antisymm ?_ ?_
  · exact sInf_le_sInf (image_mono fun ρ ⟨hm, hadm⟩ ↦ ⟨hm.comp measurable_subtype_coe, hadm⟩)
  · refine le_sInf ?_; rintro _ ⟨ρ, hρ, rfl⟩
    have hind : U.indicator ρ ∈ {ρ | Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ planarLineIntegral I ρ γ} :=
      ⟨measurable_indicator_of_mem_planarAdmissibleDensities hU hρ,
       ((indicator_mem_planarAdmissibleDensities_iff hI hmaps).mpr hρ).2⟩
    have heq : (∫⁻ z in U, (U.indicator ρ z) ^ (2 : ℝ)) = ∫⁻ z in U, ρ z ^ (2 : ℝ) :=
      setLIntegral_congr_fun hU fun z hz ↦ by rw [indicator_of_mem hz]
    exact (sInf_le (mem_image_of_mem _ hind)).trans_eq heq

/-- A density `ρ₀` is **extremal** for `Γ` on `U` if `ρ₀ ∈ adm(Γ)` and `∫_U ρ₀^2 = M_2(Γ)`. -/
def IsExtremalPlanarDensity (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) (ρ₀ : ℂ → ℝ≥0∞) : Prop :=
  ρ₀ ∈ planarAdmissibleDensities U I Γ ∧ (∫⁻ z in U, ρ₀ z ^ (2 : ℝ)) = planarModulus2 U I Γ

/-- Definitional unfolding of `IsExtremalPlanarDensity`. -/
theorem isExtremalPlanarDensity_def (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) (ρ₀ : ℂ → ℝ≥0∞) :
    IsExtremalPlanarDensity U I Γ ρ₀ ↔
      ρ₀ ∈ planarAdmissibleDensities U I Γ ∧ (∫⁻ z in U, ρ₀ z ^ (2 : ℝ)) = planarModulus2 U I Γ :=
  Iff.rfl

@[simp, grind =]
theorem isExtremalPlanarDensity_iff {U : Set ℂ} {I : Set ℝ} {Γ : Set (ℝ → ℂ)}
    {ρ₀ : ℂ → ℝ≥0∞} :
    IsExtremalPlanarDensity U I Γ ρ₀ ↔
      ρ₀ ∈ planarAdmissibleDensities U I Γ ∧ (∫⁻ z in U, ρ₀ z ^ (2 : ℝ)) = planarModulus2 U I Γ :=
  Iff.rfl

/-- Extremality of `U.indicator ρ₀` is equivalent to extremality of `ρ₀` when curves stay in `U`. -/
theorem isExtremalPlanarDensity_indicator_iff {U : Set ℂ} (hU : MeasurableSet U) {I : Set ℝ}
    (hI : MeasurableSet I) {Γ : Set (ℝ → ℂ)} (hmaps : ∀ γ ∈ Γ, MapsTo γ I U) {ρ₀ : ℂ → ℝ≥0∞} :
    IsExtremalPlanarDensity U I Γ (U.indicator ρ₀) ↔ IsExtremalPlanarDensity U I Γ ρ₀ := by
  have heq : (∫⁻ z in U, (U.indicator ρ₀ z) ^ (2 : ℝ)) = ∫⁻ z in U, ρ₀ z ^ (2 : ℝ) :=
    setLIntegral_congr_fun hU fun z hz ↦ by rw [indicator_of_mem hz]
  rw [isExtremalPlanarDensity_iff, isExtremalPlanarDensity_iff,
    indicator_mem_planarAdmissibleDensities_iff hI hmaps, heq]

/-- Minimum `ρ`-length `L_ρ(Γ) = ⨅ γ ∈ Γ, ∫_γ ρ dl`. -/
def planarMinLength (I : Set ℝ) (ρ : ℂ → ℝ≥0∞) (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  ⨅ γ ∈ Γ, planarLineIntegral I ρ γ

/-- Definitional unfolding of `planarMinLength`. -/
theorem planarMinLength_def (I : Set ℝ) (ρ : ℂ → ℝ≥0∞) (Γ : Set (ℝ → ℂ)) :
    planarMinLength I ρ Γ = ⨅ γ ∈ Γ, planarLineIntegral I ρ γ := rfl

/-- `L^2` area/energy `A_ρ(U) = ∫_U ρ(z)^2 dL^2(z)`. -/
def planarEnergy2 (U : Set ℂ) (ρ : ℂ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ z in U, ρ z ^ (2 : ℝ)

/-- Definitional unfolding of `planarEnergy2`. -/
theorem planarEnergy2_def (U : Set ℂ) (ρ : ℂ → ℝ≥0∞) :
    planarEnergy2 U ρ = ∫⁻ z in U, ρ z ^ (2 : ℝ) := rfl

/-- Upper bound `M_2(Γ) ≤ A_ρ(U) / L_ρ(Γ)^2` for any measurable density with `0 < L_ρ(Γ) < ⊤`. -/
theorem planarModulus2_le_ratio {U : Set ℂ} {I : Set ℝ} {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞}
    (hρ : Measurable (U.domRestrict ρ)) (hpos : 0 < planarMinLength I ρ Γ)
    (hfin : planarMinLength I ρ Γ ≠ ⊤) :
    planarModulus2 U I Γ ≤ planarEnergy2 U ρ / planarMinLength I ρ Γ ^ (2 : ℝ) := by
  set L := planarMinLength I ρ Γ
  let σ : ℂ → ℝ≥0∞ := fun z ↦ L⁻¹ * ρ z
  have hσ_adm : σ ∈ planarAdmissibleDensities U I Γ := ⟨measurable_const.mul hρ, fun γ hγ ↦ by
    rw [planarLineIntegral_const_mul (ENNReal.inv_ne_top.mpr hpos.ne')]
    calc (1 : ℝ≥0∞) = L⁻¹ * L := (ENNReal.inv_mul_cancel hpos.ne' hfin).symm
      _ ≤ L⁻¹ * planarLineIntegral I ρ γ := by gcongr; exact biInf_le _ hγ⟩
  refine (sInf_le (mem_image_of_mem _ hσ_adm)).trans_eq ?_
  have hpow : ∀ z : ℂ, σ z ^ (2 : ℝ) = (L ^ (2 : ℝ))⁻¹ * ρ z ^ (2 : ℝ) := fun z ↦ by
    dsimp only [σ]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow]
  simp_rw [hpow]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hpos hfin).ne'),
    planarEnergy2_def, div_eq_mul_inv, mul_comm]

private theorem planarModulus2_eq_zero_of_minLength_eq_top {U : Set ℂ} {I : Set ℝ}
    {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞} (hρ : Measurable (U.domRestrict ρ))
    (hL : planarMinLength I ρ Γ = ⊤) (hA : planarEnergy2 U ρ ≠ ⊤) :
    planarModulus2 U I Γ = 0 := by
  rw [← nonpos_iff_eq_zero]; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
  by_cases hA0 : planarEnergy2 U ρ = 0
  · have hσ : ρ ∈ planarAdmissibleDensities U I Γ := ⟨hρ, fun γ hγ ↦ by
      have htop : planarLineIntegral I ρ γ = ⊤ := eq_top_iff.mpr (hL ▸ biInf_le _ hγ)
      rw [htop]; exact le_top⟩
    exact ((sInf_le (mem_image_of_mem _ hσ)).trans_eq hA0).trans bot_le
  · have hε0 : (ε : ℝ≥0∞) ≠ 0 := by positivity
    set B := (planarEnergy2 U ρ / ε) ^ (2⁻¹ : ℝ)
    have hB_fin : B ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.div_lt_top hA hε0).ne).ne
    obtain ⟨m, hm⟩ := exists_nat_gt B.toReal
    have hm_pos : 0 < m := m.eq_zero_or_pos.resolve_left fun hm0 ↦ by
      subst hm0; exact hm.not_ge (by simp)
    have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hm_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    let σ : ℂ → ℝ≥0∞ := fun z ↦ (m : ℝ≥0∞)⁻¹ * ρ z
    have hσ_adm : σ ∈ planarAdmissibleDensities U I Γ := ⟨measurable_const.mul hρ, fun γ hγ ↦ by
      have htop : planarLineIntegral I ρ γ = ⊤ := eq_top_iff.mpr (hL ▸ biInf_le _ hγ)
      rw [planarLineIntegral_const_mul (ENNReal.inv_ne_top.mpr hm0), htop,
        ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hm_top)]
      exact le_top⟩
    have hpow : ∀ z, σ z ^ (2 : ℝ) = ((m : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * ρ z ^ (2 : ℝ) := fun z ↦ by
      dsimp only [σ]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow]
    have hm2_pos : (m : ℝ≥0∞) ^ (2 : ℝ) ≠ 0 := (ENNReal.rpow_pos (by positivity) hm_top).ne'
    have hm2_top : (m : ℝ≥0∞) ^ (2 : ℝ) ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hm_top).ne
    have hBm : B ≤ (m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_natCast m]
      exact ENNReal.ofReal_le_ofReal hm.le
    have hdiv_le : planarEnergy2 U ρ / ε ≤ (m : ℝ≥0∞) ^ (2 : ℝ) := by
      have h1 := ENNReal.rpow_le_rpow hBm (by norm_num : (0 : ℝ) ≤ 2)
      rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h1
    have hint_le : planarEnergy2 U ρ ≤ (m : ℝ≥0∞) ^ (2 : ℝ) * ε :=
      (ENNReal.div_le_iff_le_mul (.inl hε0) (.inl ENNReal.coe_ne_top)).mp hdiv_le
    calc planarModulus2 U I Γ ≤ ∫⁻ z in U, σ z ^ (2 : ℝ) := sInf_le (mem_image_of_mem _ hσ_adm)
      _ = ((m : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * planarEnergy2 U ρ := by
          simp_rw [hpow]; rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hm2_pos)]; rfl
      _ ≤ ((m : ℝ≥0∞) ^ (2 : ℝ))⁻¹ * ((m : ℝ≥0∞) ^ (2 : ℝ) * ε) := by gcongr
      _ = ε := by rw [← mul_assoc, ENNReal.inv_mul_cancel hm2_pos hm2_top, one_mul]

/-- **Guarded ratio characterization of `planarModulus2`** ( Remark). -/
theorem planarModulus2_eq_sInf_ratio (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) :
    planarModulus2 U I Γ =
      sInf ((fun ρ : ℂ → ℝ≥0∞ ↦ planarEnergy2 U ρ / planarMinLength I ρ Γ ^ (2 : ℝ)) ''
        {ρ | Measurable (U.domRestrict ρ) ∧ 0 < planarMinLength I ρ Γ ∧
          (planarMinLength I ρ Γ ≠ ⊤ ∨ planarEnergy2 U ρ ≠ ⊤)}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ, hpos, hguard⟩, rfl⟩
    rcases eq_or_ne (planarMinLength I ρ Γ) ⊤ with htop | hfin
    · rw [planarModulus2_eq_zero_of_minLength_eq_top hρ htop
        (hguard.resolve_left (not_not.mpr htop))]
      exact bot_le
    · exact planarModulus2_le_ratio hρ hpos hfin
  · rw [planarModulus2_def]; refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ, hadm⟩, rfl⟩
    rcases eq_or_ne (planarEnergy2 U ρ) ⊤ with hA_top | hA_fin
    · change _ ≤ planarEnergy2 U ρ; rw [hA_top]; exact le_top
    · have h1le : 1 ≤ planarMinLength I ρ Γ := le_iInf₂ hadm
      have hmem : ρ ∈ {ρ | Measurable (U.domRestrict ρ) ∧ 0 < planarMinLength I ρ Γ ∧
          (planarMinLength I ρ Γ ≠ ⊤ ∨ planarEnergy2 U ρ ≠ ⊤)} :=
        ⟨hρ, zero_lt_one.trans_le h1le, Or.inr hA_fin⟩
      refine (sInf_le (mem_image_of_mem _ hmem)).trans ?_
      have h1pow : (1 : ℝ≥0∞) ≤ planarMinLength I ρ Γ ^ (2 : ℝ) := by
        simpa using ENNReal.rpow_le_rpow h1le (by norm_num : (0 : ℝ) ≤ 2)
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1pow)

/-- **Finite-minimum-length ratio characterization of `planarModulus2`**. -/
theorem planarModulus2_eq_sInf_ratio_of_pos {U : Set ℂ} {I : Set ℝ} {Γ : Set (ℝ → ℂ)}
    (hM : 0 < planarModulus2 U I Γ) :
    planarModulus2 U I Γ =
      sInf ((fun ρ : ℂ → ℝ≥0∞ ↦ planarEnergy2 U ρ / planarMinLength I ρ Γ ^ (2 : ℝ)) ''
        {ρ | Measurable (U.domRestrict ρ) ∧ 0 < planarMinLength I ρ Γ ∧
          planarMinLength I ρ Γ ≠ ⊤}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ, hpos, hfin⟩, rfl⟩
    exact planarModulus2_le_ratio hρ hpos hfin
  · rw [planarModulus2_eq_sInf_ratio]; refine sInf_le_sInf ?_
    rintro _ ⟨ρ, ⟨hρ, hpos, hguard⟩, rfl⟩
    rcases hguard with hfin | hA_fin
    · exact ⟨ρ, ⟨hρ, hpos, hfin⟩, rfl⟩
    · rcases eq_or_ne (planarMinLength I ρ Γ) ⊤ with htop | hfin
      · exact False.elim (hM.ne' (planarModulus2_eq_zero_of_minLength_eq_top hρ htop hA_fin))
      · exact ⟨ρ, ⟨hρ, hpos, hfin⟩, rfl⟩

/-- The **extremal length** `E(Γ) = sup_ρ L_ρ(Γ)^2 / A_ρ(U)`. -/
def planarExtremalLength (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  sSup ((fun ρ : ℂ → ℝ≥0∞ ↦ planarMinLength I ρ Γ ^ (2 : ℝ) / planarEnergy2 U ρ) ''
    {ρ | Measurable (U.domRestrict ρ) ∧ 0 < planarMinLength I ρ Γ ∧
      (planarMinLength I ρ Γ ≠ ⊤ ∨ planarEnergy2 U ρ ≠ ⊤)})

/-- Definitional unfolding of `planarExtremalLength`. -/
theorem planarExtremalLength_def (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) :
    planarExtremalLength U I Γ =
      sSup ((fun ρ : ℂ → ℝ≥0∞ ↦ planarMinLength I ρ Γ ^ (2 : ℝ) / planarEnergy2 U ρ) ''
        {ρ | Measurable (U.domRestrict ρ) ∧ 0 < planarMinLength I ρ Γ ∧
          (planarMinLength I ρ Γ ≠ ⊤ ∨ planarEnergy2 U ρ ≠ ⊤)}) := rfl

/-- Guarded reciprocal identity `(a / b)⁻¹ = b / a` in `ℝ≥0∞` when `b ≠ 0` and not both `a, b`
equal `⊤`. -/
theorem planar_inv_div_eq_of_guarded {a b : ℝ≥0∞} (hb0 : b ≠ 0) (hguard : b ≠ ⊤ ∨ a ≠ ⊤) :
    (a / b)⁻¹ = b / a := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inr (ENNReal.inv_ne_top.mpr hb0)), inv_inv,
    mul_comm]
  exact hguard.elim (fun hbt ↦ .inr (ENNReal.inv_ne_zero.mpr hbt)) .inl

@[simp, grind =]
theorem planarExtremalLength_eq_inv_planarModulus2 (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) :
    planarExtremalLength U I Γ = (planarModulus2 U I Γ)⁻¹ := by
  rw [planarModulus2_eq_sInf_ratio, planarExtremalLength_def, ENNReal.inv_sInf, sSup_image,
    iSup_image]
  refine iSup_congr fun ρ ↦ iSup_congr fun ⟨_, hpos, hguard⟩ ↦ ?_
  have hb0 : planarMinLength I ρ Γ ^ (2 : ℝ) ≠ 0 := by
    rcases eq_or_ne (planarMinLength I ρ Γ) ⊤ with htop | hfin
    · rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]; exact ENNReal.top_ne_zero
    · exact (ENNReal.rpow_pos hpos hfin).ne'
  have hguard' : planarMinLength I ρ Γ ^ (2 : ℝ) ≠ ⊤ ∨ planarEnergy2 U ρ ≠ ⊤ :=
    hguard.elim (fun hfin ↦ .inl (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin).ne) .inr
  exact (planar_inv_div_eq_of_guarded hb0 hguard').symm

/-- Reciprocal relation `planarModulus2 U I Γ = (planarExtremalLength U I Γ)⁻¹`. -/
theorem planarModulus2_eq_inv_planarExtremalLength (U : Set ℂ) (I : Set ℝ) (Γ : Set (ℝ → ℂ)) :
    planarModulus2 U I Γ = (planarExtremalLength U I Γ)⁻¹ := by
  rw [planarExtremalLength_eq_inv_planarModulus2, inv_inv]

private theorem isRectifiableCurve_and_curveELIntegral_eq_planarLineIntegral {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Icc 0 1)) (hdiff : ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ s)
    (hlen : (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv γ s‖) < ⊤) (ρ : ℂ → ℝ≥0∞) :
    Metric.IsRectifiableCurve γ ∧ curveELIntegral ρ γ = planarLineIntegral (Ioo 0 1) ρ γ := by
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  have hd : ∀ t : ℝ, deriv (ι ∘ γ) t = ι (deriv γ t) := fun t ↦ by
    by_cases hdt : DifferentiableAt ℝ γ t
    · exact ((ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t
        hdt.hasDerivAt).deriv
    · have hdt' : ¬ DifferentiableAt ℝ (ι ∘ γ) t := fun h ↦ hdt <| by
        simpa [Function.comp_def] using
          ((ι.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).differentiableAt).comp t h
      rw [deriv_zero_of_not_differentiableAt hdt, deriv_zero_of_not_differentiableAt hdt', map_zero]
  have hac' := absolutelyContinuousOnInterval_of_differentiableOn
    (ι.continuous.comp_continuousOn hcont)
    (fun s hs ↦ (ι : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).differentiableAt.comp s (hdiff s hs))
    (by simpa only [hd, ι.norm_map] using hlen)
  have hac : AbsolutelyContinuousOnInterval γ 0 1 := by
    simpa [Function.comp_def] using ι.symm.lipschitzWith.comp_absolutelyContinuousOnInterval hac'
  have hrect : Metric.IsRectifiableCurve γ :=
    ⟨uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hac.continuousOn,
      uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hac.boundedVariationOn⟩
  have hrect' := isRectifiableCurve_of_absolutelyContinuousOnInterval hac'
  have hev : ∀ s : Set ℝ, eVariationOn (ι ∘ γ) s = eVariationOn γ s := fun s ↦ by
    simp only [eVariationOn, Function.comp_apply, ι.isometry.edist_eq]
  have hnp : EqOn (ι ∘ naturalParameterization γ (Icc 0 1) 0)
      (naturalParameterization (ι ∘ γ) (Icc 0 1) 0)
      (Icc 0 (eVariationOn (ι ∘ γ) (Icc 0 1)).toReal) :=
    hrect'.eqOn_naturalParameterization fun t ht ↦ by
      have hv : variationOnFromTo (ι ∘ γ) (Icc 0 1) 0 t = variationOnFromTo γ (Icc 0 1) 0 t := by
        rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1, hev]
      rw [Function.comp_apply, hv, Function.comp_apply,
        hrect.naturalParameterization_variationOnFromTo ht, Function.comp_apply]
  refine ⟨hrect, ?_⟩
  have hlhs : curveELIntegral ρ γ = curveELIntegral (ρ ∘ ι.symm) (ι ∘ γ) := by
    rw [hrect.curveELIntegral_eq, hrect'.curveELIntegral_eq, ← hev (Icc 0 1)]
    refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    rw [Function.comp_apply, ← hnp hs, Function.comp_apply, ι.symm_apply_apply]
  rw [hlhs, curveELIntegral_eq_of_absolutelyContinuousOnInterval hac' (ρ ∘ ι.symm),
    planarLineIntegral_def, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp only [Function.comp_apply, ι.symm_apply_apply, hd, ι.norm_map]

/-- **Bridge between `planarModulus2` and `MeasureTheory.curvePModulus`**: for rectifiable curves
on `[0, 1]` differentiable on `(0, 1)` with images in a measurable set `U ⊆ ℂ`, the parametric
`2`-modulus `planarModulus2 U (Ioo 0 1) Γ` equals `curvePModulus (volume.restrict U) 2 Γ`. -/
theorem planarModulus2_eq_curvePModulus_restrict {U : Set ℂ} (hU : MeasurableSet U)
    {Γ : Set (ℝ → ℂ)} (hcont : ∀ γ ∈ Γ, ContinuousOn γ (Icc 0 1))
    (hdiff : ∀ γ ∈ Γ, ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ s)
    (hlen : ∀ γ ∈ Γ, (∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv γ s‖) < ⊤)
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) U) :
    planarModulus2 U (Ioo 0 1) Γ = curvePModulus (volume.restrict U) 2 Γ := by
  have hmaps_Ioo : ∀ γ ∈ Γ, MapsTo γ (Ioo 0 1) U := fun γ hγ ↦
    (hmaps γ hγ).mono_left Ioo_subset_Icc_self
  rw [planarModulus2_eq_sInf_measurable hU measurableSet_Ioo hmaps_Ioo, curvePModulus_def]
  congr 1; ext y; simp only [mem_image, mem_ofPred_eq, mem_admissibleDensities_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ, ⟨hm, hadm⟩, rfl⟩; refine ⟨ρ, ⟨hm, fun γ hγ _ ↦ ?_⟩, rfl⟩
    rw [(isRectifiableCurve_and_curveELIntegral_eq_planarLineIntegral
      (hcont γ hγ) (hdiff γ hγ) (hlen γ hγ) ρ).2]; exact hadm γ hγ
  · rintro ⟨ρ, ⟨hm, hadm⟩, rfl⟩; refine ⟨ρ, ⟨hm, fun γ hγ ↦ ?_⟩, rfl⟩
    obtain ⟨hrect, heq⟩ := isRectifiableCurve_and_curveELIntegral_eq_planarLineIntegral
      (hcont γ hγ) (hdiff γ hγ) (hlen γ hγ) ρ
    rw [← heq]; exact hadm γ hγ hrect

end Papers.arxiv_2012_02694
