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

public import PaperLib.Geometry.Complex.CRManifold.KoranyiCalculus
public import PaperLib.Geometry.Complex.CRManifold.LegendrianArcLength
public import Papers.arxiv_2012_02694.PlanarModulus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Heisenberg Quadratic Differentials, Operators, and Curve-Family `4`-Modulus

Foundational Heisenberg definitions and properties from Sections 1.1 and 1.2 of Robin Timsit,
*Moduli of Legendrian foliations and quadratic differentials in the Heisenberg group*
(`arXiv:2012.02694`):
1. **Heisenberg trajectories, `q`-length, `q`-volume, and differential operators on
   `CRHeisenberg 1`** (Section 1.1): `IsHeisenbergHorizontalTrajectoryOn`,
   `IsHeisenbergVerticalTrajectoryOn`, `heisenbergQLength`, `heisenbergQVolume`,
   `heisenbergD2Prime`, `heisenbergD2DoublePrime`, `heisenbergB2`.
2. **Heisenberg curve-family `4`-modulus, ratio characterization, and bridge to
   `MeasureTheory.curvePModulus`** (Section 1.2): `heisenbergLineIntegral`,
   `heisenbergAdmissibleDensities`, `heisenbergModulus4`, `IsExtremalHeisenbergDensity`,
   `heisenbergMinLength`, `heisenbergEnergy4`, `heisenbergModulus4_eq_sInf_ratio`,
   `heisenbergModulus4_eq_sInf_ratio_of_pos`, `heisenbergModulus4_eq_curvePModulus_restrict`,
   `heisenbergModulus4_Icc_eq_curvePModulus_restrict`.

## Source correspondence & errata
* `main.tex`: , operators `D'_{2,H}`, `D''_{2,H}`,
  `B_{2,H}` (lines 152–186), and  (lines 249–258). Source discrepancies: None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2012_02694

open Complex Filter Function MeasureTheory PaperLib.MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal Manifold NNReal Real

/-! ### Heisenberg trajectories, `q`-length, `q`-volume, and differential operators -/

/-- An analytic Legendrian curve `γ : ℝ → CRHeisenberg 1` on `I` is a **horizontal trajectory** of
`q : CRHeisenberg 1 → ℂ` (`[q dz²]_ω`) if `q(γ(s)) ((zCoord ∘ γ)'(s))²` is real and positive. -/
def IsHeisenbergHorizontalTrajectoryOn (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (γ : ℝ → CRHeisenberg 1) : Prop :=
  CRHeisenberg.IsAnalyticLegendrianOn I γ ∧
    ∀ s ∈ I, (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).im = 0 ∧
      0 < (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).re

/-- Definitional unfolding of `IsHeisenbergHorizontalTrajectoryOn`. -/
theorem isHeisenbergHorizontalTrajectoryOn_def (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (γ : ℝ → CRHeisenberg 1) : IsHeisenbergHorizontalTrajectoryOn q I γ ↔
      CRHeisenberg.IsAnalyticLegendrianOn I γ ∧
        ∀ s ∈ I, (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).im = 0 ∧
          0 < (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).re := Iff.rfl

/-- Restriction of `IsHeisenbergHorizontalTrajectoryOn` to a subset `J ⊆ I`. -/
theorem IsHeisenbergHorizontalTrajectoryOn.mono {q : CRHeisenberg 1 → ℂ} {I J : Set ℝ}
    {γ : ℝ → CRHeisenberg 1} (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ) (hJI : J ⊆ I) :
    IsHeisenbergHorizontalTrajectoryOn q J γ := ⟨hγ.1.mono hJI, fun s hs ↦ hγ.2 s (hJI hs)⟩

/-- Every horizontal trajectory on `I` is continuous on `I`. -/
theorem IsHeisenbergHorizontalTrajectoryOn.continuousOn {q : CRHeisenberg 1 → ℂ} {I : Set ℝ}
    {γ : ℝ → CRHeisenberg 1} (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ) :
    ContinuousOn γ I := hγ.1.continuousOn

/-- An analytic Legendrian curve `γ : ℝ → CRHeisenberg 1` on `I` is a **vertical trajectory** of
`q : CRHeisenberg 1 → ℂ` if `q(γ(s)) ((zCoord ∘ γ)'(s))²` is real and strictly negative on `I`. -/
def IsHeisenbergVerticalTrajectoryOn (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (γ : ℝ → CRHeisenberg 1) : Prop :=
  CRHeisenberg.IsAnalyticLegendrianOn I γ ∧
    ∀ s ∈ I, (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).im = 0 ∧
      (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).re < 0

/-- Definitional unfolding of `IsHeisenbergVerticalTrajectoryOn`. -/
theorem isHeisenbergVerticalTrajectoryOn_def (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (γ : ℝ → CRHeisenberg 1) : IsHeisenbergVerticalTrajectoryOn q I γ ↔
      CRHeisenberg.IsAnalyticLegendrianOn I γ ∧
        ∀ s ∈ I, (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).im = 0 ∧
          (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).re < 0 := Iff.rfl

/-- Vertical trajectories of `q` are horizontal trajectories of `-q`. -/
@[simp, grind =] theorem isHeisenbergVerticalTrajectoryOn_iff_neg {q : CRHeisenberg 1 → ℂ}
    {I : Set ℝ} {γ : ℝ → CRHeisenberg 1} :
    IsHeisenbergVerticalTrajectoryOn q I γ ↔ IsHeisenbergHorizontalTrajectoryOn (-q) I γ := by
  simp only [isHeisenbergVerticalTrajectoryOn_def, isHeisenbergHorizontalTrajectoryOn_def,
    Pi.neg_apply, neg_mul, neg_im, neg_eq_zero, neg_re, Left.neg_pos_iff]

/-- The **`q`-length** `l_q(γ) = ∫_I √|q(γ(s))| ‖(zCoord ∘ γ)'(s)‖ ds` of a curve on `I`. -/
def heisenbergQLength (q : CRHeisenberg 1 → ℂ) (I : Set ℝ) (γ : ℝ → CRHeisenberg 1) : ℝ≥0∞ :=
  ∫⁻ s in I, ENNReal.ofReal (√‖q (γ s)‖ * ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖)

/-- Definitional unfolding of `heisenbergQLength`. -/
theorem heisenbergQLength_def (q : CRHeisenberg 1 → ℂ) (I : Set ℝ) (γ : ℝ → CRHeisenberg 1) :
    heisenbergQLength q I γ =
      ∫⁻ s in I, ENNReal.ofReal (√‖q (γ s)‖ * ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖) := rfl

/-- The `0`-length of any curve vanishes. -/
@[simp, grind =] theorem heisenbergQLength_zero (I : Set ℝ) (γ : ℝ → CRHeisenberg 1) :
    heisenbergQLength 0 I γ = 0 := by simp [heisenbergQLength_def]

/-- Negating `q` preserves `heisenbergQLength`. -/
@[simp, grind =] theorem heisenbergQLength_neg (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (γ : ℝ → CRHeisenberg 1) : heisenbergQLength (-q) I γ = heisenbergQLength q I γ := by
  simp [heisenbergQLength_def]

/-- Change of variables from `HomogeneousGroup.haarMeasure (CRHeisenberg 1)` on `Ω` to Euclidean
Lebesgue `volume` on `CRHeisenberg.euclidCoords 1 '' Ω ⊆ ℝ³`. -/
theorem setLIntegral_haarMeasure_eq_euclidCoords (Ω : Set (CRHeisenberg 1))
    (g : CRHeisenberg 1 → ℝ≥0∞) :
    (∫⁻ p in Ω, g p ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
      ∫⁻ v in CRHeisenberg.euclidCoords 1 '' Ω, g ((CRHeisenberg.euclidCoords 1).symm v) := by
  let e := (CRHeisenberg.euclidCoords 1).toMeasurableEquiv
  have hpre : e.symm ⁻¹' Ω = CRHeisenberg.euclidCoords 1 '' Ω := by
    ext v; exact ⟨fun h ↦ ⟨_, h, (CRHeisenberg.euclidCoords 1).apply_symm_apply v⟩,
      by rintro ⟨p, hp, rfl⟩; simpa [e] using hp⟩
  have hmp := ((CRHeisenberg.measurePreserving_euclidCoords 1).symm.setLIntegral_comp_preimage_emb
    e.symm.measurableEmbedding g Ω).symm
  change (∫⁻ p in Ω, g p ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
    ∫⁻ v in e.symm ⁻¹' Ω, g ((CRHeisenberg.euclidCoords 1).symm v) at hmp; rwa [hpre] at hmp

/-- Change of variables from `HomogeneousGroup.haarMeasure (CRHeisenberg 1)` on `Ω` to product
Lebesgue `volume` on `(fun p ↦ (p.zCoord, p.vert)) '' Ω ⊆ ℂ × ℝ`. -/
theorem setLIntegral_haarMeasure_eq_complexProd (Ω : Set (CRHeisenberg 1))
    (g : CRHeisenberg 1 → ℝ≥0∞) :
    (∫⁻ p in Ω, g p ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
      ∫⁻ zt in (fun p : CRHeisenberg 1 ↦ (p.zCoord, p.vert)) '' Ω,
        g (CRHeisenberg.mk1 zt.1 zt.2) := by
  let e := (CRHeisenberg.complexProdDiffeomorph 1).toHomeomorph.toMeasurableEquiv
  have hmp0 : MeasurePreserving e (HomogeneousGroup.haarMeasure (CRHeisenberg 1))
      (volume : Measure (ℂ × ℝ)) := CRHeisenberg.measurePreserving_complexProd
  have hpre : e.symm ⁻¹' Ω = (fun p : CRHeisenberg 1 ↦ (p.zCoord, p.vert)) '' Ω := by
    ext zt; exact ⟨fun h ↦ ⟨_, h, e.right_inv zt⟩, by rintro ⟨p, hp, rfl⟩; simpa [e] using hp⟩
  have hmp := (hmp0.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding g Ω).symm
  change (∫⁻ p in Ω, g p ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
    ∫⁻ zt in e.symm ⁻¹' Ω, g (CRHeisenberg.mk1 zt.1 zt.2) at hmp; rwa [hpre] at hmp

/-- The **`q`-volume** `Vol_q(Ω) = ∫_Ω |q(p)|² dμ_H(p)` on `CRHeisenberg 1`. -/
def heisenbergQVolume (q : CRHeisenberg 1 → ℂ) (Ω : Set (CRHeisenberg 1)) : ℝ≥0∞ :=
  ∫⁻ p in Ω, ENNReal.ofReal (‖q p‖ ^ 2) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)

/-- Definitional unfolding of `heisenbergQVolume`. -/
theorem heisenbergQVolume_def (q : CRHeisenberg 1 → ℂ) (Ω : Set (CRHeisenberg 1)) :
    heisenbergQVolume q Ω =
      ∫⁻ p in Ω, ENNReal.ofReal (‖q p‖ ^ 2) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) := rfl

/-- The `0`-volume of any domain vanishes. -/
@[simp, grind =] theorem heisenbergQVolume_zero (Ω : Set (CRHeisenberg 1)) :
    heisenbergQVolume 0 Ω = 0 := by simp [heisenbergQVolume_def]

/-- The `q`-volume of the empty set vanishes. -/
@[simp, grind =] theorem heisenbergQVolume_empty (q : CRHeisenberg 1 → ℂ) :
    heisenbergQVolume q ∅ = 0 := by simp [heisenbergQVolume_def]

/-- Negating `q` preserves `heisenbergQVolume`. -/
@[simp, grind =] theorem heisenbergQVolume_neg (q : CRHeisenberg 1 → ℂ)
    (Ω : Set (CRHeisenberg 1)) : heisenbergQVolume (-q) Ω = heisenbergQVolume q Ω := by
  simp [heisenbergQVolume_def]

/-- Representation of `heisenbergQVolume q Ω` as an `ℝ³` Lebesgue integral via `euclidCoords 1`. -/
theorem heisenbergQVolume_eq_euclidCoords (q : CRHeisenberg 1 → ℂ) (Ω : Set (CRHeisenberg 1)) :
    heisenbergQVolume q Ω = ∫⁻ v in CRHeisenberg.euclidCoords 1 '' Ω,
      ENNReal.ofReal (‖q ((CRHeisenberg.euclidCoords 1).symm v)‖ ^ 2) :=
  setLIntegral_haarMeasure_eq_euclidCoords Ω fun p ↦ ENNReal.ofReal (‖q p‖ ^ 2)

/-- Representation of `heisenbergQVolume q Ω` as a `ℂ × ℝ` Lebesgue integral. -/
theorem heisenbergQVolume_eq_complexProd (q : CRHeisenberg 1 → ℂ) (Ω : Set (CRHeisenberg 1)) :
    heisenbergQVolume q Ω = ∫⁻ zt in (fun p : CRHeisenberg 1 ↦ (p.zCoord, p.vert)) '' Ω,
      ENNReal.ofReal (‖q (CRHeisenberg.mk1 zt.1 zt.2)‖ ^ 2) :=
  setLIntegral_haarMeasure_eq_complexProd Ω fun p ↦ ENNReal.ofReal (‖q p‖ ^ 2)

/-- Along any horizontal trajectory on `I`, both `deriv (zCoord ∘ γ) s` and `q (γ s)` are nonzero
for every `s ∈ I`. -/
theorem IsHeisenbergHorizontalTrajectoryOn.deriv_zCoord_ne_zero_and_apply_ne_zero
    {q : CRHeisenberg 1 → ℂ} {I : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ) {s : ℝ} (hs : s ∈ I) :
    deriv (CRHeisenberg.zCoord ∘ γ) s ≠ 0 ∧ q (γ s) ≠ 0 := by
  have hpos := (hγ.2 s hs).2
  have hprod : q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_re] at hpos; exact lt_irrefl 0 hpos
  exact ⟨fun hd ↦ hprod (by simp [hd]), fun hq ↦ hprod (by simp [hq])⟩

/-- Along a horizontal trajectory,
`Re(q(γ(s)) ((zCoord ∘ γ)'(s))²) = |q(γ(s))| ‖(zCoord ∘ γ)'(s)‖²`. -/
theorem IsHeisenbergHorizontalTrajectoryOn.re_mul_deriv_zCoord_sq
    {q : CRHeisenberg 1 → ℂ} {I : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ) {s : ℝ} (hs : s ∈ I) :
    (q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).re =
      ‖q (γ s)‖ * ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖ ^ 2 := by
  obtain ⟨him, hre⟩ := hγ.2 s hs; set w := q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2
  have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
  have hnorm : ‖w‖ = w.re := by
    conv_lhs => rw [hw]; rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
  simpa [w, norm_mul, norm_pow] using hnorm.symm

/-- Along a horizontal trajectory, `√(Re(q(γ(s)) ((zCoord ∘ γ)')²)) = √|q(γ(s))| ‖(zCoord ∘ γ)'‖`.
-/
theorem IsHeisenbergHorizontalTrajectoryOn.sqrt_re_mul_deriv_zCoord_sq
    {q : CRHeisenberg 1 → ℂ} {I : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ) {s : ℝ} (hs : s ∈ I) :
    √((q (γ s) * (deriv (CRHeisenberg.zCoord ∘ γ) s) ^ 2).re) =
      √‖q (γ s)‖ * ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖ := by
  rw [hγ.re_mul_deriv_zCoord_sq hs, Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- On a nonempty open `I ⊆ ℝ`, a horizontal trajectory with a.e.-measurable `q ∘ γ` has positive
`q`-length. -/
theorem IsHeisenbergHorizontalTrajectoryOn.heisenbergQLength_pos_of_aemeasurable
    {q : CRHeisenberg 1 → ℂ} {I : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hI : IsOpen I) (hne : I.Nonempty) (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ)
    (hqm : AEMeasurable (q ∘ γ) (volume.restrict I)) : 0 < heisenbergQLength q I γ := by
  rw [heisenbergQLength_def, pos_iff_ne_zero]; intro hzero
  have hae := (setLIntegral_eq_zero_iff' hI.measurableSet ((hqm.norm.sqrt.mul
    (measurable_deriv (CRHeisenberg.zCoord ∘ γ)).norm.aemeasurable).ennreal_ofReal)).mp hzero
  have hae_I : ∀ᵐ s ∂volume.restrict I, False := by
    rw [ae_restrict_iff' hI.measurableSet]; filter_upwards [hae] with s hs_zero hsI
    obtain ⟨hd, hq⟩ := hγ.deriv_zCoord_ne_zero_and_apply_ne_zero hsI
    exact (ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.mpr (norm_pos_iff.mpr hq))
      (norm_pos_iff.mpr hd))).ne' (hs_zero hsI)
  rw [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] at hae_I; exact (hI.measure_pos volume hne).ne' hae_I

/-- On a nonempty open `I ⊆ ℝ`, a horizontal trajectory with `ContinuousOn q (γ '' I)` has positive
`q`-length. -/
theorem IsHeisenbergHorizontalTrajectoryOn.heisenbergQLength_pos
    {q : CRHeisenberg 1 → ℂ} {I : Set ℝ} {γ : ℝ → CRHeisenberg 1}
    (hI : IsOpen I) (hne : I.Nonempty) (hγ : IsHeisenbergHorizontalTrajectoryOn q I γ)
    (hq : ContinuousOn q (γ '' I)) : 0 < heisenbergQLength q I γ :=
  hγ.heisenbergQLength_pos_of_aemeasurable hI hne ((hq.comp hγ.continuousOn
    (mapsTo_image γ I)).aestronglyMeasurable hI.measurableSet).aemeasurable

/-- The Heisenberg operator `D'_{2,H}(q) = 2 q Z Z̄ q - (Z q)(Z̄ q) - 4 i q T q`. -/
def heisenbergD2Prime (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ :=
  2 * q p * CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 q) p -
    CRHeisenberg.crZ1 q p * CRHeisenberg.crZBar1 q p -
    4 * Complex.I * q p * CRHeisenberg.vertTC q p

/-- Definitional unfolding of `heisenbergD2Prime`. -/
theorem heisenbergD2Prime_def (q : CRHeisenberg 1 → ℂ) :
    heisenbergD2Prime q = fun p ↦ 2 * q p * CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 q) p -
      CRHeisenberg.crZ1 q p * CRHeisenberg.crZBar1 q p -
      4 * Complex.I * q p * CRHeisenberg.vertTC q p := rfl

/-- Pointwise formula for `heisenbergD2Prime q p`. -/
@[simp] theorem heisenbergD2Prime_apply (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    heisenbergD2Prime q p = 2 * q p * CRHeisenberg.crZ1 (CRHeisenberg.crZBar1 q) p -
      CRHeisenberg.crZ1 q p * CRHeisenberg.crZBar1 q p -
      4 * Complex.I * q p * CRHeisenberg.vertTC q p := rfl

/-- `heisenbergD2Prime` vanishes on constant functions. -/
@[simp] theorem heisenbergD2Prime_const (c : ℂ) : heisenbergD2Prime (fun _ ↦ c) = 0 := by
  ext p; simp [show CRHeisenberg.crZBar1 (fun _ : CRHeisenberg 1 ↦ c) = fun _ ↦ 0 from
    funext (CRHeisenberg.crZBar1_const c)]

/-- `heisenbergD2Prime 0 = 0`. -/
@[simp, grind =] theorem heisenbergD2Prime_zero : heisenbergD2Prime 0 = 0 :=
  heisenbergD2Prime_const 0

/-- `heisenbergD2Prime` is even (`heisenbergD2Prime (-q) = heisenbergD2Prime q`). -/
@[simp, grind =] theorem heisenbergD2Prime_neg (q : CRHeisenberg 1 → ℂ) :
    heisenbergD2Prime (-q) = heisenbergD2Prime q := by
  ext p; have hzb : CRHeisenberg.crZBar1 (-q) = -CRHeisenberg.crZBar1 q :=
    funext fun x ↦ CRHeisenberg.crZBar_neg 0 q x
  have hz : ∀ f : CRHeisenberg 1 → ℂ, CRHeisenberg.crZ1 (-f) = -CRHeisenberg.crZ1 f :=
    fun f ↦ funext fun x ↦ CRHeisenberg.crZ_neg 0 f x
  have hv : CRHeisenberg.vertTC (-q) p = -CRHeisenberg.vertTC q p := CRHeisenberg.vertTC_neg q p
  rw [heisenbergD2Prime_apply, heisenbergD2Prime_apply, hzb, hz, hz, hv]
  simp only [Pi.neg_apply]; ring

/-- The Heisenberg operator `D''_{2,H}(q) = 2 q Z̄² q - (Z̄ q)²` on `CRHeisenberg 1`. -/
def heisenbergD2DoublePrime (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ :=
  2 * q p * CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 q) p - (CRHeisenberg.crZBar1 q p) ^ 2

/-- Definitional unfolding of `heisenbergD2DoublePrime`. -/
theorem heisenbergD2DoublePrime_def (q : CRHeisenberg 1 → ℂ) : heisenbergD2DoublePrime q =
    fun p ↦ 2 * q p * CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 q) p -
      (CRHeisenberg.crZBar1 q p) ^ 2 := rfl

/-- Pointwise formula for `heisenbergD2DoublePrime q p`. -/
@[simp] theorem heisenbergD2DoublePrime_apply (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    heisenbergD2DoublePrime q p = 2 * q p * CRHeisenberg.crZBar1 (CRHeisenberg.crZBar1 q) p -
      (CRHeisenberg.crZBar1 q p) ^ 2 := rfl

/-- `heisenbergD2DoublePrime` vanishes on constant functions. -/
@[simp] theorem heisenbergD2DoublePrime_const (c : ℂ) :
    heisenbergD2DoublePrime (fun _ ↦ c) = 0 := by
  ext p; simp [show CRHeisenberg.crZBar1 (fun _ : CRHeisenberg 1 ↦ c) = fun _ ↦ 0 from
    funext (CRHeisenberg.crZBar1_const c)]

/-- `heisenbergD2DoublePrime 0 = 0`. -/
@[simp, grind =] theorem heisenbergD2DoublePrime_zero : heisenbergD2DoublePrime 0 = 0 :=
  heisenbergD2DoublePrime_const 0

/-- `heisenbergD2DoublePrime` is even. -/
@[simp, grind =] theorem heisenbergD2DoublePrime_neg (q : CRHeisenberg 1 → ℂ) :
    heisenbergD2DoublePrime (-q) = heisenbergD2DoublePrime q := by
  ext p; have hzb := funext fun x ↦ CRHeisenberg.crZBar_neg 0 q x
  change CRHeisenberg.crZBar1 (-q) = fun x ↦ -CRHeisenberg.crZBar1 q x at hzb
  rw [heisenbergD2DoublePrime_apply, heisenbergD2DoublePrime_apply, Pi.neg_apply, hzb,
    CRHeisenberg.crZBar1_def, CRHeisenberg.crZBar_neg, ← CRHeisenberg.crZBar1_def]; ring

/-- The Heisenberg operator `B_{2,H}(q) = Z̄(|q|²) + q̄ Z̄ q` on `CRHeisenberg 1`. -/
def heisenbergB2 (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) : ℂ :=
  CRHeisenberg.crZBar1 (fun x ↦ (‖q x‖ ^ 2 : ℂ)) p + star (q p) * CRHeisenberg.crZBar1 q p

/-- Definitional unfolding of `heisenbergB2`. -/
theorem heisenbergB2_def (q : CRHeisenberg 1 → ℂ) : heisenbergB2 q =
    fun p ↦ CRHeisenberg.crZBar1 (fun x ↦ (‖q x‖ ^ 2 : ℂ)) p +
      star (q p) * CRHeisenberg.crZBar1 q p := rfl

/-- Pointwise formula for `heisenbergB2 q p`. -/
@[simp] theorem heisenbergB2_apply (q : CRHeisenberg 1 → ℂ) (p : CRHeisenberg 1) :
    heisenbergB2 q p = CRHeisenberg.crZBar1 (fun x ↦ (‖q x‖ ^ 2 : ℂ)) p +
      star (q p) * CRHeisenberg.crZBar1 q p := rfl

/-- `heisenbergB2` vanishes on constant functions. -/
@[simp] theorem heisenbergB2_const (c : ℂ) : heisenbergB2 (fun _ ↦ c) = 0 := by ext p; simp

/-- `heisenbergB2 0 = 0`. -/
@[simp, grind =] theorem heisenbergB2_zero : heisenbergB2 0 = 0 := heisenbergB2_const 0

/-- `heisenbergB2` is even (`heisenbergB2 (-q) = heisenbergB2 q`). -/
@[simp, grind =] theorem heisenbergB2_neg (q : CRHeisenberg 1 → ℂ) :
    heisenbergB2 (-q) = heisenbergB2 q := by
  ext p; simp only [heisenbergB2_apply, Pi.neg_apply, norm_neg, star_neg,
    show CRHeisenberg.crZBar1 (-q) p = -CRHeisenberg.crZBar1 q p from
      CRHeisenberg.crZBar_neg 0 q p]; ring

/-- Germ invariance of `heisenbergD2Prime` at `p`. -/
theorem heisenbergD2Prime_congr_nhds {q₁ q₂ : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (h : q₁ =ᶠ[𝓝 p] q₂) : heisenbergD2Prime q₁ p = heisenbergD2Prime q₂ p := by
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp h
  have hzb_ev : CRHeisenberg.crZBar1 q₁ =ᶠ[𝓝 p] CRHeisenberg.crZBar1 q₂ :=
    eventually_of_mem (hU_open.mem_nhds hpU) fun x hx ↦
      Filter.EventuallyEq.crZBar_eq (eventually_of_mem (hU_open.mem_nhds hx) hU_sub) 0
  simp only [heisenbergD2Prime_apply, h.eq_of_nhds, CRHeisenberg.crZ1_def, hzb_ev.crZ_eq 0,
    h.crZ_eq 0, CRHeisenberg.crZBar1_def, h.crZBar_eq 0, h.vertTC_eq]

/-- Germ invariance of `heisenbergD2DoublePrime` at `p`. -/
theorem heisenbergD2DoublePrime_congr_nhds {q₁ q₂ : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (h : q₁ =ᶠ[𝓝 p] q₂) : heisenbergD2DoublePrime q₁ p = heisenbergD2DoublePrime q₂ p := by
  obtain ⟨U, hU_sub, hU_open, hpU⟩ := _root_.mem_nhds_iff.mp h
  have hzb_ev : CRHeisenberg.crZBar1 q₁ =ᶠ[𝓝 p] CRHeisenberg.crZBar1 q₂ :=
    eventually_of_mem (hU_open.mem_nhds hpU) fun x hx ↦
      Filter.EventuallyEq.crZBar_eq (eventually_of_mem (hU_open.mem_nhds hx) hU_sub) 0
  simp only [heisenbergD2DoublePrime_apply, h.eq_of_nhds, CRHeisenberg.crZBar1_def,
    hzb_ev.crZBar_eq 0, h.crZBar_eq 0]

/-- Germ invariance of `heisenbergB2` at `p`. -/
theorem heisenbergB2_congr_nhds {q₁ q₂ : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (h : q₁ =ᶠ[𝓝 p] q₂) : heisenbergB2 q₁ p = heisenbergB2 q₂ p := by
  have hsq : (fun x ↦ (‖q₁ x‖ ^ 2 : ℂ)) =ᶠ[𝓝 p] fun x ↦ (‖q₂ x‖ ^ 2 : ℂ) :=
    h.mono fun _ hx ↦ by dsimp only; rw [hx]
  simp only [heisenbergB2_apply, h.eq_of_nhds, CRHeisenberg.crZBar1_def, hsq.crZBar_eq 0,
    h.crZBar_eq 0]

/-- Leibniz expansion `B_{2,H} q = q Z̄ q̄ + 2 q̄ Z̄ q` when `q` is differentiable at `p`. -/
theorem heisenbergB2_eq_of_mdifferentiableAt {q : CRHeisenberg 1 → ℂ} {p : CRHeisenberg 1}
    (hq : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) q p) :
    heisenbergB2 q p = q p * CRHeisenberg.crZBar1 ((starRingEnd ℂ) ∘ q) p +
      2 * star (q p) * CRHeisenberg.crZBar1 q p := by
  have hsq : (fun x ↦ (‖q x‖ ^ 2 : ℂ)) = fun x ↦ q x * ((starRingEnd ℂ) ∘ q) x := by
    ext x
    rw [Function.comp_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hsq_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ)
      ((starRingEnd ℂ) ∘ q) p :=
    (Complex.conjCLE.contDiff.contMDiff.mdifferentiable one_ne_zero _).comp p hq
  rw [heisenbergB2_apply, hsq, CRHeisenberg.crZBar1_mul hq hsq_diff]
  simp only [Function.comp_apply, Complex.star_def]; ring

/-! ### Heisenberg curve-family `4`-modulus, ratio characterization, and `curvePModulus` bridge -/

/-- Parametric Legendrian line integral `∫_I ρ(γ(s)) ‖(zCoord ∘ γ)'(s)‖ ds`. -/
def heisenbergLineIntegral (I : Set ℝ) (ρ : CRHeisenberg 1 → ℝ≥0∞)
    (γ : ℝ → CRHeisenberg 1) : ℝ≥0∞ :=
  ∫⁻ s in I, ρ (γ s) * ENNReal.ofReal ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖

/-- Definitional unfolding of `heisenbergLineIntegral`. -/
theorem heisenbergLineIntegral_def (I : Set ℝ) (ρ : CRHeisenberg 1 → ℝ≥0∞)
    (γ : ℝ → CRHeisenberg 1) : heisenbergLineIntegral I ρ γ =
      ∫⁻ s in I, ρ (γ s) * ENNReal.ofReal ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖ := rfl

/-- The line integral of the zero density vanishes. -/
@[simp, grind =] theorem heisenbergLineIntegral_zero (I : Set ℝ) (γ : ℝ → CRHeisenberg 1) :
    heisenbergLineIntegral I 0 γ = 0 := by simp [heisenbergLineIntegral_def]

/-- Pull out a finite constant scalar from `heisenbergLineIntegral`. -/
theorem heisenbergLineIntegral_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (I : Set ℝ)
    (ρ : CRHeisenberg 1 → ℝ≥0∞) (γ : ℝ → CRHeisenberg 1) :
    heisenbergLineIntegral I (fun p ↦ c * ρ p) γ = c * heisenbergLineIntegral I ρ γ := by
  simp only [heisenbergLineIntegral_def, mul_assoc]; exact lintegral_const_mul' c _ hc

/-- Pointwise monotonicity of `heisenbergLineIntegral` in the Borel density `ρ`. -/
theorem heisenbergLineIntegral_mono {I : Set ℝ} {ρ₁ ρ₂ : CRHeisenberg 1 → ℝ≥0∞} (h : ρ₁ ≤ ρ₂)
    (γ : ℝ → CRHeisenberg 1) :
    heisenbergLineIntegral I ρ₁ γ ≤ heisenbergLineIntegral I ρ₂ γ := by
  rw [heisenbergLineIntegral_def, heisenbergLineIntegral_def]; gcongr; exact h _

/-- Express `heisenbergQLength` as `heisenbergLineIntegral` of `p ↦ ENNReal.ofReal √‖q p‖`. -/
theorem heisenbergQLength_eq_heisenbergLineIntegral (q : CRHeisenberg 1 → ℂ) (I : Set ℝ)
    (γ : ℝ → CRHeisenberg 1) :
    heisenbergQLength q I γ = heisenbergLineIntegral I (fun p ↦ ENNReal.ofReal √‖q p‖) γ := by
  rw [heisenbergQLength_def, heisenbergLineIntegral_def]; congr 1 with s
  exact ENNReal.ofReal_mul (Real.sqrt_nonneg _)

/-- Borel densities `ρ` on `Ω ⊆ CRHeisenberg 1` with `heisenbergLineIntegral I ρ γ ≥ 1` on `Γ`. -/
def heisenbergAdmissibleDensities (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) : Set (CRHeisenberg 1 → ℝ≥0∞) :=
  {ρ | Measurable (Ω.domRestrict ρ) ∧ ∀ γ ∈ Γ, 1 ≤ heisenbergLineIntegral I ρ γ}

/-- Definitional unfolding of `heisenbergAdmissibleDensities`. -/
theorem heisenbergAdmissibleDensities_def (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) : heisenbergAdmissibleDensities Ω I Γ =
      {ρ | Measurable (Ω.domRestrict ρ) ∧ ∀ γ ∈ Γ, 1 ≤ heisenbergLineIntegral I ρ γ} := rfl

/-- Membership characterization for `heisenbergAdmissibleDensities`. -/
@[simp, grind =] theorem mem_heisenbergAdmissibleDensities_iff {Ω : Set (CRHeisenberg 1)}
    {I : Set ℝ} {Γ : Set (ℝ → CRHeisenberg 1)} {ρ : CRHeisenberg 1 → ℝ≥0∞} :
    ρ ∈ heisenbergAdmissibleDensities Ω I Γ ↔
      Measurable (Ω.domRestrict ρ) ∧ ∀ γ ∈ Γ, 1 ≤ heisenbergLineIntegral I ρ γ := Iff.rfl

/-- Admissibility of `Ω.indicator ρ` equals admissibility of `ρ` when curves map into `Ω`. -/
theorem indicator_mem_heisenbergAdmissibleDensities_iff {Ω : Set (CRHeisenberg 1)} {I : Set ℝ}
    {Γ : Set (ℝ → CRHeisenberg 1)} (hI : MeasurableSet I) (hmaps : ∀ γ ∈ Γ, MapsTo γ I Ω)
    {ρ : CRHeisenberg 1 → ℝ≥0∞} : Ω.indicator ρ ∈ heisenbergAdmissibleDensities Ω I Γ ↔
      ρ ∈ heisenbergAdmissibleDensities Ω I Γ := by
  have hres : Ω.domRestrict (Ω.indicator ρ) = Ω.domRestrict ρ := by ext ⟨p, hp⟩; simp [hp]
  have hlin : ∀ γ ∈ Γ, heisenbergLineIntegral I (Ω.indicator ρ) γ = heisenbergLineIntegral I ρ γ :=
    fun γ hγ ↦ setLIntegral_congr_fun hI fun _ hs ↦ by rw [indicator_of_mem (hmaps γ hγ hs)]
  simp only [mem_heisenbergAdmissibleDensities_iff, hres]
  exact and_congr_right fun _ ↦ forall₂_congr fun γ hγ ↦ by rw [hlin γ hγ]

/-- Every density admissible on a measurable set `Ω` has measurable indicator `Ω.indicator ρ`. -/
theorem measurable_indicator_of_mem_heisenbergAdmissibleDensities {Ω : Set (CRHeisenberg 1)}
    (hΩ : MeasurableSet Ω) {I : Set ℝ} {Γ : Set (ℝ → CRHeisenberg 1)}
    {ρ : CRHeisenberg 1 → ℝ≥0∞} (hρ : ρ ∈ heisenbergAdmissibleDensities Ω I Γ) :
    Measurable (Ω.indicator ρ) := (measurable_indicator_iff_measurable_domRestrict hΩ).mpr hρ.1

/-- The Heisenberg **`4`-modulus** `M_4(Γ) = inf_{ρ ∈ adm(Γ)} ∫_Ω ρ(p)^4 dμ_H(p)`. -/
def heisenbergModulus4 (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) : ℝ≥0∞ :=
  sInf ((fun ρ : CRHeisenberg 1 → ℝ≥0∞ ↦
      ∫⁻ p in Ω, ρ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) ''
    heisenbergAdmissibleDensities Ω I Γ)

/-- Definitional unfolding of `heisenbergModulus4`. -/
theorem heisenbergModulus4_def (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) : heisenbergModulus4 Ω I Γ =
      sInf ((fun ρ : CRHeisenberg 1 → ℝ≥0∞ ↦
        ∫⁻ p in Ω, ρ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) ''
        heisenbergAdmissibleDensities Ω I Γ) := rfl

/-- The `4`-modulus of the empty curve family vanishes. -/
@[simp, grind =] theorem heisenbergModulus4_empty (Ω : Set (CRHeisenberg 1)) (I : Set ℝ) :
    heisenbergModulus4 Ω I ∅ = 0 := by
  rw [← nonpos_iff_eq_zero, heisenbergModulus4_def]
  have h0 : (0 : CRHeisenberg 1 → ℝ≥0∞) ∈ heisenbergAdmissibleDensities Ω I ∅ :=
    ⟨measurable_const, fun _ h ↦ False.elim h⟩
  exact (sInf_le (mem_image_of_mem _ h0)).trans (by simp)

/-- Monotonicity of `heisenbergModulus4` with respect to inclusion of curve families. -/
theorem heisenbergModulus4_mono {Ω : Set (CRHeisenberg 1)} {I : Set ℝ}
    {Γ₁ Γ₂ : Set (ℝ → CRHeisenberg 1)} (h : Γ₁ ⊆ Γ₂) :
    heisenbergModulus4 Ω I Γ₁ ≤ heisenbergModulus4 Ω I Γ₂ :=
  sInf_le_sInf (image_mono fun _ hρ ↦ ⟨hρ.1, fun γ hγ ↦ hρ.2 γ (h hγ)⟩)

/-- For curves mapping a measurable set `I` into a measurable set `Ω`, `heisenbergModulus4`
coincides with the infimum over globally measurable Borel densities on `CRHeisenberg 1`. -/
theorem heisenbergModulus4_eq_sInf_measurable {Ω : Set (CRHeisenberg 1)} (hΩ : MeasurableSet Ω)
    {I : Set ℝ} (hI : MeasurableSet I) {Γ : Set (ℝ → CRHeisenberg 1)}
    (hmaps : ∀ γ ∈ Γ, MapsTo γ I Ω) :
    heisenbergModulus4 Ω I Γ = sInf ((fun ρ : CRHeisenberg 1 → ℝ≥0∞ ↦
        ∫⁻ p in Ω, ρ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) ''
      {ρ | Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ heisenbergLineIntegral I ρ γ}) := by
  rw [heisenbergModulus4_def]; refine le_antisymm ?_ ?_
  · exact sInf_le_sInf (image_mono fun ρ ⟨hm, hadm⟩ ↦ ⟨hm.comp measurable_subtype_coe, hadm⟩)
  · refine le_sInf ?_; rintro _ ⟨ρ, hρ, rfl⟩
    have hind : Ω.indicator ρ ∈ {ρ | Measurable ρ ∧ ∀ γ ∈ Γ, 1 ≤ heisenbergLineIntegral I ρ γ} :=
      ⟨measurable_indicator_of_mem_heisenbergAdmissibleDensities hΩ hρ,
        ((indicator_mem_heisenbergAdmissibleDensities_iff hI hmaps).mpr hρ).2⟩
    exact (sInf_le (mem_image_of_mem _ hind)).trans_eq
      (setLIntegral_congr_fun hΩ fun p hp ↦ by rw [indicator_of_mem hp])

/-- A density `ρ₀` is **extremal** for `Γ` on `Ω` if `ρ₀ ∈ adm(Γ)` and `∫_Ω ρ₀^4 = M_4(Γ)`. -/
def IsExtremalHeisenbergDensity (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) (ρ₀ : CRHeisenberg 1 → ℝ≥0∞) : Prop :=
  ρ₀ ∈ heisenbergAdmissibleDensities Ω I Γ ∧
    (∫⁻ p in Ω, ρ₀ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
      heisenbergModulus4 Ω I Γ

/-- Definitional unfolding of `IsExtremalHeisenbergDensity`. -/
theorem isExtremalHeisenbergDensity_def (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) (ρ₀ : CRHeisenberg 1 → ℝ≥0∞) :
    IsExtremalHeisenbergDensity Ω I Γ ρ₀ ↔ ρ₀ ∈ heisenbergAdmissibleDensities Ω I Γ ∧
      (∫⁻ p in Ω, ρ₀ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
        heisenbergModulus4 Ω I Γ := Iff.rfl

/-- Simp characterization of `IsExtremalHeisenbergDensity`. -/
@[simp, grind =] theorem isExtremalHeisenbergDensity_iff {Ω : Set (CRHeisenberg 1)} {I : Set ℝ}
    {Γ : Set (ℝ → CRHeisenberg 1)} {ρ₀ : CRHeisenberg 1 → ℝ≥0∞} :
    IsExtremalHeisenbergDensity Ω I Γ ρ₀ ↔ ρ₀ ∈ heisenbergAdmissibleDensities Ω I Γ ∧
      (∫⁻ p in Ω, ρ₀ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)) =
        heisenbergModulus4 Ω I Γ := Iff.rfl

/-- Extremality of `Ω.indicator ρ₀` equals extremality of `ρ₀` when curves stay in `Ω`. -/
theorem isExtremalHeisenbergDensity_indicator_iff {Ω : Set (CRHeisenberg 1)}
    (hΩ : MeasurableSet Ω) {I : Set ℝ} (hI : MeasurableSet I)
    {Γ : Set (ℝ → CRHeisenberg 1)} (hmaps : ∀ γ ∈ Γ, MapsTo γ I Ω) {ρ₀ : CRHeisenberg 1 → ℝ≥0∞} :
    IsExtremalHeisenbergDensity Ω I Γ (Ω.indicator ρ₀) ↔
      IsExtremalHeisenbergDensity Ω I Γ ρ₀ := by
  rw [isExtremalHeisenbergDensity_iff, isExtremalHeisenbergDensity_iff,
    indicator_mem_heisenbergAdmissibleDensities_iff hI hmaps,
    setLIntegral_congr_fun hΩ fun p hp ↦ by rw [indicator_of_mem hp]]

/-- Minimum `ρ`-length `L_ρ(Γ) = ⨅ γ ∈ Γ, ∫_γ ρ dl` on `CRHeisenberg 1`. -/
def heisenbergMinLength (I : Set ℝ) (ρ : CRHeisenberg 1 → ℝ≥0∞)
    (Γ : Set (ℝ → CRHeisenberg 1)) : ℝ≥0∞ := ⨅ γ ∈ Γ, heisenbergLineIntegral I ρ γ

/-- Definitional unfolding of `heisenbergMinLength`. -/
theorem heisenbergMinLength_def (I : Set ℝ) (ρ : CRHeisenberg 1 → ℝ≥0∞)
    (Γ : Set (ℝ → CRHeisenberg 1)) :
    heisenbergMinLength I ρ Γ = ⨅ γ ∈ Γ, heisenbergLineIntegral I ρ γ := rfl

/-- `L^4` energy `V_ρ(Ω) = ∫_Ω ρ(p)^4 dμ_H(p)` on `CRHeisenberg 1`. -/
def heisenbergEnergy4 (Ω : Set (CRHeisenberg 1)) (ρ : CRHeisenberg 1 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p in Ω, ρ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1)

/-- Definitional unfolding of `heisenbergEnergy4`. -/
theorem heisenbergEnergy4_def (Ω : Set (CRHeisenberg 1)) (ρ : CRHeisenberg 1 → ℝ≥0∞) :
    heisenbergEnergy4 Ω ρ =
      ∫⁻ p in Ω, ρ p ^ (4 : ℝ) ∂HomogeneousGroup.haarMeasure (CRHeisenberg 1) := rfl

/-- Upper bound `M_4(Γ) ≤ V_ρ(Ω) / L_ρ(Γ)^4` for any measurable density with `0 < L_ρ(Γ) < ⊤`. -/
theorem heisenbergModulus4_le_ratio {Ω : Set (CRHeisenberg 1)} {I : Set ℝ}
    {Γ : Set (ℝ → CRHeisenberg 1)} {ρ : CRHeisenberg 1 → ℝ≥0∞}
    (hρ : Measurable (Ω.domRestrict ρ)) (hpos : 0 < heisenbergMinLength I ρ Γ)
    (hfin : heisenbergMinLength I ρ Γ ≠ ⊤) :
    heisenbergModulus4 Ω I Γ ≤ heisenbergEnergy4 Ω ρ / heisenbergMinLength I ρ Γ ^ (4 : ℝ) := by
  set L := heisenbergMinLength I ρ Γ; let σ : CRHeisenberg 1 → ℝ≥0∞ := fun p ↦ L⁻¹ * ρ p
  have hσ_adm : σ ∈ heisenbergAdmissibleDensities Ω I Γ := ⟨measurable_const.mul hρ, fun γ hγ ↦ by
    rw [heisenbergLineIntegral_const_mul (ENNReal.inv_ne_top.mpr hpos.ne')]
    calc (1 : ℝ≥0∞) = L⁻¹ * L := (ENNReal.inv_mul_cancel hpos.ne' hfin).symm
      _ ≤ L⁻¹ * heisenbergLineIntegral I ρ γ := by gcongr; exact biInf_le _ hγ⟩
  refine (sInf_le (mem_image_of_mem _ hσ_adm)).trans_eq ?_
  have hpow : ∀ p, σ p ^ (4 : ℝ) = (L ^ (4 : ℝ))⁻¹ * ρ p ^ (4 : ℝ) := fun p ↦ by
    dsimp only [σ]; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow]
  simp_rw [hpow]; rw [lintegral_const_mul' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hpos hfin).ne'), heisenbergEnergy4_def,
    div_eq_mul_inv, mul_comm]

private theorem heisenbergModulus4_eq_zero_of_minLength_eq_top {Ω : Set (CRHeisenberg 1)}
    {I : Set ℝ} {Γ : Set (ℝ → CRHeisenberg 1)} {ρ : CRHeisenberg 1 → ℝ≥0∞}
    (hρ : Measurable (Ω.domRestrict ρ)) (hL : heisenbergMinLength I ρ Γ = ⊤)
    (hA : heisenbergEnergy4 Ω ρ ≠ ⊤) : heisenbergModulus4 Ω I Γ = 0 := by
  rw [← nonpos_iff_eq_zero]; refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; rw [zero_add]
  have hstep : ∀ k : ℕ, heisenbergModulus4 Ω I Γ ≤
      (((k + 1 : ℕ) : ℝ≥0∞) ^ (4 : ℝ))⁻¹ * heisenbergEnergy4 Ω ρ := fun k ↦ by
    let c : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞); have hct : c ≠ ⊤ := ENNReal.natCast_ne_top (k + 1)
    have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hσ : (fun p ↦ c⁻¹ * ρ p) ∈ heisenbergAdmissibleDensities Ω I Γ :=
      ⟨measurable_const.mul hρ, fun γ hγ ↦ by
        have htop : heisenbergLineIntegral I ρ γ = ⊤ := eq_top_iff.mpr (hL ▸ biInf_le _ hγ)
        rw [heisenbergLineIntegral_const_mul (ENNReal.inv_ne_top.mpr hc0), htop,
          ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hct)]; exact le_top⟩
    refine (sInf_le (mem_image_of_mem _ hσ)).trans_eq ?_
    simp_rw [show ∀ p, (c⁻¹ * ρ p) ^ (4 : ℝ) = (c ^ (4 : ℝ))⁻¹ * ρ p ^ (4 : ℝ) from fun _ ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow]]
    exact lintegral_const_mul' _ _
      (ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hct).ne')
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := (by positivity); set B := (heisenbergEnergy4 Ω ρ / ε) ^ (4⁻¹ : ℝ)
  have hB_fin : B ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.div_lt_top hA hε0).ne).ne
  obtain ⟨k, hk⟩ := exists_nat_gt B.toReal; let c : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)
  have hBc : B ≤ c := by
    dsimp [c]; rw [← ENNReal.ofReal_toReal hB_fin, ← ENNReal.ofReal_natCast (k + 1)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  have hdiv_le : heisenbergEnergy4 Ω ρ / ε ≤ c ^ (4 : ℝ) := by
    have h1 := ENNReal.rpow_le_rpow hBc (by norm_num : (0 : ℝ) ≤ 4)
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one] at h1
  have hint_le := (ENNReal.div_le_iff_le_mul (.inl hε0) (.inl ENNReal.coe_ne_top)).mp hdiv_le
  exact (hstep k).trans ((mul_le_mul_right hint_le _).trans_eq (by
    rw [← mul_assoc, ENNReal.inv_mul_cancel
      (ENNReal.rpow_pos (by positivity) (ENNReal.natCast_ne_top _)).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top _)).ne, one_mul]))

/-- **Guarded ratio characterization of `heisenbergModulus4`**. -/
theorem heisenbergModulus4_eq_sInf_ratio (Ω : Set (CRHeisenberg 1)) (I : Set ℝ)
    (Γ : Set (ℝ → CRHeisenberg 1)) :
    heisenbergModulus4 Ω I Γ = sInf ((fun ρ : CRHeisenberg 1 → ℝ≥0∞ ↦
        heisenbergEnergy4 Ω ρ / heisenbergMinLength I ρ Γ ^ (4 : ℝ)) ''
      {ρ | Measurable (Ω.domRestrict ρ) ∧ 0 < heisenbergMinLength I ρ Γ ∧
        (heisenbergMinLength I ρ Γ ≠ ⊤ ∨ heisenbergEnergy4 Ω ρ ≠ ⊤)}) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ, hpos, hguard⟩, rfl⟩
    rcases eq_or_ne (heisenbergMinLength I ρ Γ) ⊤ with htop | hfin
    · rw [heisenbergModulus4_eq_zero_of_minLength_eq_top hρ htop
        (hguard.resolve_left (not_not.mpr htop))]; exact bot_le
    · exact heisenbergModulus4_le_ratio hρ hpos hfin
  · rw [heisenbergModulus4_def]; refine le_sInf ?_; rintro _ ⟨ρ, ⟨hρ, hadm⟩, rfl⟩
    rcases eq_or_ne (heisenbergEnergy4 Ω ρ) ⊤ with hA_top | hA_fin
    · change _ ≤ heisenbergEnergy4 Ω ρ; rw [hA_top]; exact le_top
    · have h1le : 1 ≤ heisenbergMinLength I ρ Γ := le_iInf₂ hadm
      have hmem : ρ ∈ {ρ | Measurable (Ω.domRestrict ρ) ∧ 0 < heisenbergMinLength I ρ Γ ∧
          (heisenbergMinLength I ρ Γ ≠ ⊤ ∨ heisenbergEnergy4 Ω ρ ≠ ⊤)} :=
        ⟨hρ, zero_lt_one.trans_le h1le, Or.inr hA_fin⟩
      exact (sInf_le (mem_image_of_mem _ hmem)).trans (ENNReal.div_le_of_le_mul
        (le_mul_of_one_le_right'
          (ENNReal.one_rpow (4 : ℝ) ▸ ENNReal.rpow_le_rpow h1le (by norm_num : (0 : ℝ) ≤ 4))))

/-- **Finite-minimum-length ratio characterization of `heisenbergModulus4`**. -/
theorem heisenbergModulus4_eq_sInf_ratio_of_pos {Ω : Set (CRHeisenberg 1)} {I : Set ℝ}
    {Γ : Set (ℝ → CRHeisenberg 1)} (hM : 0 < heisenbergModulus4 Ω I Γ) :
    heisenbergModulus4 Ω I Γ = sInf ((fun ρ : CRHeisenberg 1 → ℝ≥0∞ ↦
        heisenbergEnergy4 Ω ρ / heisenbergMinLength I ρ Γ ^ (4 : ℝ)) ''
      {ρ | Measurable (Ω.domRestrict ρ) ∧ 0 < heisenbergMinLength I ρ Γ ∧
        heisenbergMinLength I ρ Γ ≠ ⊤}) := by
  refine le_antisymm (le_sInf fun _ ⟨_, ⟨hρ, hpos, hfin⟩, h⟩ ↦
    h ▸ heisenbergModulus4_le_ratio hρ hpos hfin) ?_
  rw [heisenbergModulus4_eq_sInf_ratio]; refine sInf_le_sInf ?_
  rintro _ ⟨ρ, ⟨hρ, hpos, hfin | hA_fin⟩, rfl⟩
  · exact ⟨ρ, ⟨hρ, hpos, hfin⟩, rfl⟩
  · rcases eq_or_ne (heisenbergMinLength I ρ Γ) ⊤ with htop | hfin
    · exact False.elim (hM.ne' (heisenbergModulus4_eq_zero_of_minLength_eq_top hρ htop hA_fin))
    · exact ⟨ρ, ⟨hρ, hpos, hfin⟩, rfl⟩

/-- **Bridge between `heisenbergModulus4` on `Ioo 0 1` and `MeasureTheory.curvePModulus`**. -/
theorem heisenbergModulus4_eq_curvePModulus_restrict {Ω : Set (CRHeisenberg 1)}
    (hΩ : MeasurableSet Ω) {Γ : Set (ℝ → CRHeisenberg 1)}
    (hcont : ∀ γ ∈ Γ, ContinuousOn γ (Icc 0 1))
    (hleg : ∀ γ ∈ Γ, CRHeisenberg.IsAnalyticLegendrianOn (Ioo 0 1) γ)
    (hlen : ∀ γ ∈ Γ,
      (∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖deriv (CRHeisenberg.zCoord ∘ γ) s‖) < ⊤)
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) Ω) : heisenbergModulus4 Ω (Ioo 0 1) Γ =
      curvePModulus ((HomogeneousGroup.haarMeasure (CRHeisenberg 1)).restrict Ω) 4 Γ := by
  rw [heisenbergModulus4_eq_sInf_measurable hΩ measurableSet_Ioo
    (fun γ hγ ↦ (hmaps γ hγ).mono_left Ioo_subset_Icc_self), curvePModulus_def]
  congr 1; ext y; simp only [mem_image, mem_ofPred_eq, mem_admissibleDensities_iff]
  exact ⟨fun ⟨ρ, ⟨hm, hadm⟩, hy⟩ ↦ ⟨ρ, ⟨hm, fun γ hγ _ ↦ by
      have heq := CRHeisenberg.curveELIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo
        zero_lt_one (hcont γ hγ) (hleg γ hγ) (hlen γ hγ) ρ
      rw [Metric.affineSubcurve_zero_one] at heq; rw [heq, ← heisenbergLineIntegral_def]
      exact hadm γ hγ⟩, hy⟩,
    fun ⟨ρ, ⟨hm, hadm⟩, hy⟩ ↦ ⟨ρ, ⟨hm, fun γ hγ ↦ by
      have hrect := CRHeisenberg.isRectifiableCurve_affineSubcurve_of_isAnalyticLegendrianOn_Ioo
        zero_lt_one (hcont γ hγ) (hleg γ hγ) (hlen γ hγ)
      have heq := CRHeisenberg.curveELIntegral_affineSubcurve_eq_of_isAnalyticLegendrianOn_Ioo
        zero_lt_one (hcont γ hγ) (hleg γ hγ) (hlen γ hγ) ρ
      rw [Metric.affineSubcurve_zero_one] at hrect heq; rw [heisenbergLineIntegral_def, ← heq]
      exact hadm γ hγ hrect⟩, hy⟩⟩

/-- **Bridge between `heisenbergModulus4` on `Icc 0 1` and `MeasureTheory.curvePModulus`**. -/
theorem heisenbergModulus4_Icc_eq_curvePModulus_restrict {Ω : Set (CRHeisenberg 1)}
    (hΩ : MeasurableSet Ω) {Γ : Set (ℝ → CRHeisenberg 1)}
    (hleg : ∀ γ ∈ Γ, CRHeisenberg.IsAnalyticLegendrianOn (Icc 0 1) γ)
    (hmaps : ∀ γ ∈ Γ, MapsTo γ (Icc 0 1) Ω) :
    heisenbergModulus4 Ω (Icc 0 1) Γ =
      curvePModulus ((HomogeneousGroup.haarMeasure (CRHeisenberg 1)).restrict Ω) 4 Γ ∧
    heisenbergModulus4 Ω (Ioo 0 1) Γ =
      curvePModulus ((HomogeneousGroup.haarMeasure (CRHeisenberg 1)).restrict Ω) 4 Γ := by
  have heq_Icc_Ioo : heisenbergModulus4 Ω (Icc 0 1) Γ = heisenbergModulus4 Ω (Ioo 0 1) Γ := by
    simp only [heisenbergModulus4_def, heisenbergAdmissibleDensities_def,
      heisenbergLineIntegral_def, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hM : heisenbergModulus4 Ω (Icc 0 1) Γ =
      curvePModulus ((HomogeneousGroup.haarMeasure (CRHeisenberg 1)).restrict Ω) 4 Γ := by
    rw [heisenbergModulus4_eq_sInf_measurable hΩ measurableSet_Icc hmaps, curvePModulus_def]
    congr 1; ext y; simp only [mem_image, mem_ofPred_eq, mem_admissibleDensities_iff]
    exact ⟨fun ⟨ρ, ⟨hm, hadm⟩, hy⟩ ↦ ⟨ρ, ⟨hm, fun γ hγ _ ↦ by
        rw [(hleg γ hγ).curveELIntegral_eq, ← heisenbergLineIntegral_def]; exact hadm γ hγ⟩, hy⟩,
      fun ⟨ρ, ⟨hm, hadm⟩, hy⟩ ↦ ⟨ρ, ⟨hm, fun γ hγ ↦ by
        rw [heisenbergLineIntegral_def, ← (hleg γ hγ).curveELIntegral_eq]
        exact hadm γ hγ (hleg γ hγ).isRectifiableCurve⟩, hy⟩⟩
  exact ⟨hM, heq_Icc_Ioo ▸ hM⟩

end Papers.arxiv_2012_02694
