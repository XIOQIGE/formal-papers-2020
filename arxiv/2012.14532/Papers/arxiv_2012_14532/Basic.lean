module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyang Lu, Dejan Slepcev,
   "Average-distance problem with curvature penalization for data parameterization: regularity
   of minimizers", arXiv:2012.14532v1, https://arxiv.org/abs/2012.14532. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.MedialAxis
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2012_14532.Defs
import PaperLib.Geometry.Sphere.Covering
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Orientation-Invariant Metric on `𝒞`, Unpenalized Curve Energy, and Geometric Inequalities

Section 2 metric structure `m` on `𝒞` (`ArcLengthCurve`), preferred-orientation uniform convergence,
restriction length convergence, Problem 1.2 functional `E_μ^{λ,p}` (`avgDistCurveEnergy`), Hausdorff
continuity of the average-distance integral, regularity constants `D` and `Y`, preliminary power
and chord-angle bounds, and projected mass.

## Main declarations

- `Papers.«arxiv-2012.14532».instPseudoMetricSpaceArcLengthCurve`: orientation-invariant
  pseudometric `m` on `𝒞` (`\eqref{def:metC}`).
- `Papers.«arxiv-2012.14532».preferredOrientation`: preferred-orientation constant-speed map `ζ_n`
  (lines 568–573).
- `Papers.«arxiv-2012.14532».tendsto_arcLengthCurve_iff`: characterization of `φ_n → φ` in `𝒞`
  via length convergence and uniform convergence of `ζ_n` (lines 576–584).
- `Papers.«arxiv-2012.14532».tendsto_eVariationOn_preferredOrientation_Icc`: convergence of
  subinterval lengths along `φ_n → φ` (lines 612–615).
- `Papers.«arxiv-2012.14532».avgDistCurveEnergy`: unpenalized parameterized curve energy `E_μ^{λ,p}`
  from Problem 1.2 (`\label{main1}`).
- `Papers.«arxiv-2012.14532».tendsto_integral_infDist_rpow_of_hausdorffDist`: continuity of
  `Σ ↦ ∫ d(x, Σ)^p dμ(x)` with respect to Hausdorff distance for compactly supported finite `μ`.
- `Papers.«arxiv-2012.14532».derivLipschitzBound` / `paperDerivLipschitzBound`: Theorem 1.4
  derivative Lipschitz bounds (`\label{Y}`, `\label{cal2}`).
- `Papers.«arxiv-2012.14532».abs_rpow_sub_rpow_le`: the power mean-value estimate `\eqref{p lem}`.
- `Papers.«arxiv-2012.14532».half_angle_le_norm_sub_and_le_angle`: the unit-sphere chord-angle
  bounds `\eqref{1-1 2 lem}`.
- `Papers.«arxiv-2012.14532».projectedMass`: mass projecting onto `B ⊆ Σ` via `nearestPointProj`
  (Definition 3.2, eq. `\eqref{proj}`).

## Source correspondence

- `curve-pen-arXiv.tex`, Problem 1.2 (`\label{main1}`, lines 239–245)
- `curve-pen-arXiv.tex`, Theorem 1.4 constants (`\label{Y}`, `\label{cal2}`, lines 521–527)
- `curve-pen-arXiv.tex`, Section 2 metric `m`, `ζ_n`, restriction lengths, and `\eqref{EE finite}`
  (lines 558–635)
- `curve-pen-arXiv.tex`, inequalities `\eqref{p lem}` (lines 1577–1580), `\eqref{1-1 2 lem}`
  (lines 1609–1613), and Definition 3.2 (lines 2023–2047)

## Formalization notes

- For general finite measures `μ`, the singleton upper bound `\eqref{EE finite}` and the constant
  `ϑ` in `\eqref{cal2}` carry the total-mass factor `μ.real Set.univ` (`derivLipschitzBound`),
  reducing to `paperDerivLipschitzBound` on probability measures (`[IsProbabilityMeasure μ]`).
  See `Papers/arxiv-2012.14532/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Orientation-invariant pseudometric `m` on `𝒞` (`\eqref{def:metC}`) -/

/-- View `Φ(φ)` as a continuous map `C(Icc 0 1, ℝ^d)` for `L^∞(0, 1)` norm computations. -/
noncomputable def ArcLengthCurve.toConstSpeedMap {d : ℕ} (φ : ArcLengthCurve d) :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) :=
  φ.toConstSpeed.toContinuousMap

@[simp]
theorem ArcLengthCurve.toConstSpeedMap_apply {d : ℕ} (φ : ArcLengthCurve d)
    (t : Icc (0 : ℝ) 1) :
    φ.toConstSpeedMap t = φ (t.1 * φ.length) := by
  simp [ArcLengthCurve.toConstSpeedMap, t.2]

private def unitFlipMap : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) where
  toFun t := ⟨1 - t.1, sub_nonneg.2 t.2.2, sub_le_self 1 t.2.1⟩
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

private theorem unitFlipMap_involutive : Function.Involutive unitFlipMap := fun t ↦ by
  ext
  change 1 - (1 - t.1) = t.1
  ring

private theorem toConstSpeedMap_reverse {d : ℕ} (φ : ArcLengthCurve d) :
    φ.reverse.toConstSpeedMap = φ.toConstSpeedMap.comp unitFlipMap := by
  apply ContinuousMap.ext
  intro t
  rw [ArcLengthCurve.toConstSpeedMap_apply, ArcLengthCurve.reverse_apply,
    ArcLengthCurve.reverse_length, ContinuousMap.comp_apply, ArcLengthCurve.toConstSpeedMap_apply]
  congr 1
  change φ.length - t.1 * φ.length = (1 - t.1) * φ.length
  ring

private theorem norm_comp_unitFlipMap_sub {d : ℕ}
    (f g : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))) :
    ‖f.comp unitFlipMap - g‖ = ‖f - g.comp unitFlipMap‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    have ht : (f.comp unitFlipMap - g) t = (f - g.comp unitFlipMap) (unitFlipMap t) := by
      simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, unitFlipMap_involutive t]
    rw [ht]
    exact ContinuousMap.norm_coe_le_norm (f - g.comp unitFlipMap) (unitFlipMap t)
  · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    have ht : (f - g.comp unitFlipMap) t = (f.comp unitFlipMap - g) (unitFlipMap t) := by
      simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, unitFlipMap_involutive t]
    rw [ht]
    exact ContinuousMap.norm_coe_le_norm (f.comp unitFlipMap - g) (unitFlipMap t)

private theorem norm_comp_unitFlipMap_sub_comp_unitFlipMap {d : ℕ}
    (f g : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))) :
    ‖f.comp unitFlipMap - g.comp unitFlipMap‖ = ‖f - g‖ := by
  rw [norm_comp_unitFlipMap_sub]
  have hcomp : (g.comp unitFlipMap).comp unitFlipMap = g := by
    apply ContinuousMap.ext
    intro t
    exact congrArg g (unitFlipMap_involutive t)
  rw [hcomp]

/-- Orientation-invariant pseudometric `m(φ, ψ)` on `𝒞` (`\eqref{def:metC}`, line 560):
`min { ‖Φ(φ) - Φ(ψ)‖_{L^∞}, ‖Φ(φ(L(φ) - ·)) - Φ(ψ)‖_{L^∞} } + |L(φ) - L(ψ)|`. -/
noncomputable instance instPseudoMetricSpaceArcLengthCurve {d : ℕ} :
    PseudoMetricSpace (ArcLengthCurve d) where
  dist φ ψ :=
    min ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
      ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ + |φ.length - ψ.length|
  dist_self φ := by
    simp
  dist_comm φ ψ := by
    have h1 : ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖ =
        ‖ψ.toConstSpeedMap - φ.toConstSpeedMap‖ := norm_sub_rev _ _
    have h2 : ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ =
        ‖ψ.reverse.toConstSpeedMap - φ.toConstSpeedMap‖ := by
      rw [toConstSpeedMap_reverse φ, toConstSpeedMap_reverse ψ,
        norm_comp_unitFlipMap_sub, norm_sub_rev]
    rw [h1, h2, abs_sub_comm]
  dist_triangle φ ψ χ := by
    have hlen : |φ.length - χ.length| ≤ |φ.length - ψ.length| + |ψ.length - χ.length| :=
      abs_sub_le φ.length ψ.length χ.length
    have htri : ∀ (a b c : C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d))),
        ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := fun a b c ↦ by
      simpa [dist_eq_norm] using dist_triangle a b c
    have hmin :
        min ‖φ.toConstSpeedMap - χ.toConstSpeedMap‖
          ‖φ.reverse.toConstSpeedMap - χ.toConstSpeedMap‖ ≤
        min ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
          ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ +
        min ‖ψ.toConstSpeedMap - χ.toConstSpeedMap‖
          ‖ψ.reverse.toConstSpeedMap - χ.toConstSpeedMap‖ := by
      rcases le_total ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
          ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ with h₁ | h₁ <;>
        rcases le_total ‖ψ.toConstSpeedMap - χ.toConstSpeedMap‖
          ‖ψ.reverse.toConstSpeedMap - χ.toConstSpeedMap‖ with h₂ | h₂
      · rw [min_eq_left h₁, min_eq_left h₂]
        exact (min_le_left _ _).trans (htri _ _ _)
      · rw [min_eq_left h₁, min_eq_right h₂]
        refine (min_le_right _ _).trans ?_
        rw [toConstSpeedMap_reverse φ, toConstSpeedMap_reverse ψ,
          ← norm_comp_unitFlipMap_sub_comp_unitFlipMap φ.toConstSpeedMap ψ.toConstSpeedMap]
        exact htri _ _ _
      · rw [min_eq_right h₁, min_eq_left h₂]
        exact (min_le_right _ _).trans (htri _ _ _)
      · rw [min_eq_right h₁, min_eq_right h₂]
        refine (min_le_left _ _).trans ?_
        have heq : ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ =
            ‖φ.toConstSpeedMap - ψ.reverse.toConstSpeedMap‖ := by
          rw [toConstSpeedMap_reverse φ, toConstSpeedMap_reverse ψ, norm_comp_unitFlipMap_sub]
        rw [heq]
        exact htri _ _ _
    linarith

/-- Explicit formula for `dist φ ψ = m(φ, ψ)` on `𝒞` (`\eqref{def:metC}`). -/
theorem ArcLengthCurve.dist_eq {d : ℕ} (φ ψ : ArcLengthCurve d) :
    dist φ ψ =
      min ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
        ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ + |φ.length - ψ.length| := by
  rfl

/-- `dist φ φ.reverse = 0`: the metric `m` identifies `φ` with its time-reversal `φ.reverse`. -/
@[simp]
theorem ArcLengthCurve.dist_reverse_self {d : ℕ} (φ : ArcLengthCurve d) :
    dist φ φ.reverse = 0 := by
  simp [ArcLengthCurve.dist_eq]

/-- Zero distance in `𝒞` means equal lengths and equality up to orientation reversal. -/
theorem ArcLengthCurve.dist_eq_zero_iff {d : ℕ} {φ ψ : ArcLengthCurve d} :
    dist φ ψ = 0 ↔ φ = ψ ∨ φ.reverse = ψ := by
  constructor
  · intro h
    rw [ArcLengthCurve.dist_eq] at h
    have hmin_nn : 0 ≤ min ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
        ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ :=
      le_min (norm_nonneg _) (norm_nonneg _)
    have habs_nn : 0 ≤ |φ.length - ψ.length| := abs_nonneg _
    have hlen0 : φ.length = ψ.length := sub_eq_zero.1 (abs_eq_zero.1 (by linarith))
    have hmin0 : min ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
        ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ = 0 := by linarith
    have hdom : φ.domainLen = ψ.domainLen := by
      simpa [← ArcLengthCurve.length_eq_domainLen] using hlen0
    rcases min_cases ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
        ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ with ⟨h0, _⟩ | ⟨h0, _⟩
    · left
      rw [h0] at hmin0
      have hmap : φ.toConstSpeedMap = ψ.toConstSpeedMap := sub_eq_zero.1 (norm_eq_zero.1 hmin0)
      refine ArcLengthCurve.ext_on hdom fun t ht ↦ ?_
      by_cases hL : φ.domainLen = 0
      · have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hL) ht.1
        subst ht0
        have hval := congrArg (fun f ↦ f ⟨0, le_refl 0, zero_le_one⟩) hmap
        simpa using hval
      · have hLpos : 0 < φ.domainLen := lt_of_le_of_ne φ.domainLen_nonneg (Ne.symm hL)
        have hs : t / φ.domainLen ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ht.1 φ.domainLen_nonneg, (div_le_one hLpos).2 ht.2⟩
        have hval := congrArg (fun f ↦ f ⟨t / φ.domainLen, hs⟩) hmap
        simpa only [ArcLengthCurve.toConstSpeedMap_apply, ArcLengthCurve.length_eq_domainLen,
          ← hdom, div_mul_cancel₀ _ hL] using hval
    · right
      rw [h0] at hmin0
      have hmap : φ.reverse.toConstSpeedMap = ψ.toConstSpeedMap :=
        sub_eq_zero.1 (norm_eq_zero.1 hmin0)
      have hdom_rev : φ.reverse.domainLen = ψ.domainLen := by simp [hdom]
      refine ArcLengthCurve.ext_on hdom_rev fun t ht ↦ ?_
      rw [φ.reverse_domainLen] at ht
      by_cases hL : φ.domainLen = 0
      · have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hL) ht.1
        subst ht0
        have hval := congrArg (fun f ↦ f ⟨0, le_refl 0, zero_le_one⟩) hmap
        simpa [ArcLengthCurve.length_eq_domainLen, hL] using hval
      · have hLpos : 0 < φ.domainLen := lt_of_le_of_ne φ.domainLen_nonneg (Ne.symm hL)
        have hs : t / φ.domainLen ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg ht.1 φ.domainLen_nonneg, (div_le_one hLpos).2 ht.2⟩
        have hval := congrArg (fun f ↦ f ⟨t / φ.domainLen, hs⟩) hmap
        have h1 : φ.reverse.toConstSpeedMap ⟨t / φ.domainLen, hs⟩ = φ.reverse t := by
          rw [ArcLengthCurve.toConstSpeedMap_apply, φ.reverse_length, φ.length_eq_domainLen]
          simp [div_mul_cancel₀ _ hL]
        have h2 : ψ.toConstSpeedMap ⟨t / φ.domainLen, hs⟩ = ψ t := by
          rw [ArcLengthCurve.toConstSpeedMap_apply, ψ.length_eq_domainLen, ← hdom]
          simp [div_mul_cancel₀ _ hL]
        exact h1.symm.trans (hval.trans h2)
  · rintro (rfl | rfl)
    · exact dist_self _
    · exact ArcLengthCurve.dist_reverse_self _

/-- Preferred-orientation constant-speed curve `ζ(φ_n, φ) ∈ 𝒞*` (lines 568–573). -/
noncomputable def preferredOrientationCurve {d : ℕ} (φn φ : ArcLengthCurve d) :
    ConstSpeedCurve d :=
  if ‖φn.toConstSpeedMap - φ.toConstSpeedMap‖ ≤
      ‖φn.reverse.toConstSpeedMap - φ.toConstSpeedMap‖ then
    φn.toConstSpeed
  else
    φn.reverse.toConstSpeed

/-- Preferred-orientation continuous map `ζ(φ_n, φ)` on `[0, 1]` (lines 568–573). -/
noncomputable def preferredOrientation {d : ℕ} (φn φ : ArcLengthCurve d) :
    C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin d)) :=
  (preferredOrientationCurve φn φ).toContinuousMap

theorem preferredOrientation_def {d : ℕ} (φn φ : ArcLengthCurve d) :
    preferredOrientation φn φ =
      if ‖φn.toConstSpeedMap - φ.toConstSpeedMap‖ ≤
          ‖φn.reverse.toConstSpeedMap - φ.toConstSpeedMap‖ then
        φn.toConstSpeedMap
      else
        φn.reverse.toConstSpeedMap := by
  unfold preferredOrientation preferredOrientationCurve ArcLengthCurve.toConstSpeedMap
  split_ifs <;> rfl

/-- `L(ζ(φ_n, φ)) = L(φ_n)`. -/
@[simp]
theorem length_preferredOrientationCurve {d : ℕ} (φn φ : ArcLengthCurve d) :
    (preferredOrientationCurve φn φ).length = φn.length := by
  unfold preferredOrientationCurve
  split_ifs <;> simp

/-- `‖ζ(φ_n, φ) - Φ(φ)‖_{L^∞}` realizes the minimum in `m(φ_n, φ)`. -/
@[simp]
theorem norm_preferredOrientation_sub_eq_min {d : ℕ} (φn φ : ArcLengthCurve d) :
    ‖preferredOrientation φn φ - φ.toConstSpeedMap‖ =
      min ‖φn.toConstSpeedMap - φ.toConstSpeedMap‖
        ‖φn.reverse.toConstSpeedMap - φ.toConstSpeedMap‖ := by
  rw [preferredOrientation_def]
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- Convergence `φ_n → φ` in `𝒞` is equivalent to `(i)` `L(φ_n) → L(φ)` and `(ii)` uniform
convergence `ζ_n → Φ(φ)` on `[0, 1]` (lines 576–584). -/
theorem tendsto_arcLengthCurve_iff {d : ℕ} {φs : ℕ → ArcLengthCurve d} {φ : ArcLengthCurve d} :
    Tendsto φs atTop (𝓝 φ) ↔
      Tendsto (fun n ↦ (φs n).length) atTop (𝓝 φ.length) ∧
      Tendsto (fun n ↦ preferredOrientation (φs n) φ) atTop (𝓝 φ.toConstSpeedMap) := by
  simp only [Metric.tendsto_nhds, ArcLengthCurve.dist_eq, dist_eq_norm, Real.norm_eq_abs,
    ← norm_preferredOrientation_sub_eq_min]
  constructor
  · intro h
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · filter_upwards [h ε hε] with n hn
      have hnn : 0 ≤ ‖preferredOrientation (φs n) φ - φ.toConstSpeedMap‖ := norm_nonneg _
      linarith
    · filter_upwards [h ε hε] with n hn
      have hnn : 0 ≤ |(φs n).length - φ.length| := abs_nonneg _
      linarith
  · rintro ⟨hlen, hunif⟩ ε hε
    filter_upwards [hlen (ε / 2) (half_pos hε), hunif (ε / 2) (half_pos hε)] with n h1 h2
    linarith

/-- Total variation of `γ ∈ 𝒞*` on `[s₁, s₂] ⊆ [0, 1]` equals `(s₂ - s₁) L(γ)`. -/
theorem ConstSpeedCurve.eVariationOn_subinterval {d : ℕ} (γ : ConstSpeedCurve d)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    eVariationOn γ (Icc s₁ s₂) = ENNReal.ofReal ((s₂ - s₁) * γ.length) := by
  rcases γ.lipschitzOn with ⟨K, hK⟩
  have hsub : uIcc s₁ s₂ ⊆ Icc 0 1 := by
    rw [uIcc_of_le hs₁₂]
    exact Icc_subset_Icc hs₁ hs₂
  have hac : AbsolutelyContinuousOnInterval γ s₁ s₂ := (hK.mono hsub).absolutelyContinuousOnInterval
  have hvar := hac.eVariationOn_eq_lintegral_enorm_deriv
  rw [uIcc_of_le hs₁₂, uIoc_of_le hs₁₂] at hvar
  rw [hvar, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  have hae : ∀ᵐ u ∂(volume.restrict (Ioo s₁ s₂)), ‖deriv γ u‖ₑ = ENNReal.ofReal γ.length := by
    have hae0 := (ae_restrict_iff' measurableSet_Ioo).1 γ.ae_norm_deriv_eq_length
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae0] with u hu hu_mem
    rw [← ofReal_norm, hu (Ioo_subset_Ioo hs₁ hs₂ hu_mem)]
  rw [lintegral_congr_ae hae, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
    mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.2 hs₁₂)]

/-- Convergence of restricted lengths along `φ_n → φ` in `𝒞` (lines 612–615). -/
theorem tendsto_eVariationOn_preferredOrientation_Icc {d : ℕ}
    {φs : ℕ → ArcLengthCurve d} {φ : ArcLengthCurve d}
    (h : Tendsto φs atTop (𝓝 φ))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    Tendsto (fun n ↦ (eVariationOn (preferredOrientationCurve (φs n) φ) (Icc s₁ s₂)).toReal)
      atTop (𝓝 (eVariationOn φ.toConstSpeed (Icc s₁ s₂)).toReal) := by
  have hlen := (tendsto_arcLengthCurve_iff.1 h).1
  have h1 : ∀ n, (eVariationOn (preferredOrientationCurve (φs n) φ) (Icc s₁ s₂)).toReal =
      (s₂ - s₁) * (φs n).length := fun n ↦ by
    rw [(preferredOrientationCurve (φs n) φ).eVariationOn_subinterval hs₁ hs₁₂ hs₂,
      length_preferredOrientationCurve,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hs₁₂) (φs n).length_nonneg)]
  have h2 : (eVariationOn φ.toConstSpeed (Icc s₁ s₂)).toReal = (s₂ - s₁) * φ.length := by
    rw [φ.toConstSpeed.eVariationOn_subinterval hs₁ hs₁₂ hs₂, φ.length_toConstSpeed,
      ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hs₁₂) φ.length_nonneg)]
  simp only [h1, h2]
  exact hlen.const_mul (s₂ - s₁)

/-- Hausdorff distance between images is bounded by `dist φ ψ`. -/
theorem hausdorffDist_curveImage_le_dist {d : ℕ} (φ ψ : ArcLengthCurve d) :
    hausdorffDist φ.curveImage ψ.curveImage ≤ dist φ ψ := by
  have hbound : ∀ (α β : ArcLengthCurve d),
      hausdorffDist α.curveImage β.curveImage ≤ ‖α.toConstSpeedMap - β.toConstSpeedMap‖ := by
    intro α β
    rw [← α.curveImage_toConstSpeed, ← β.curveImage_toConstSpeed,
      ConstSpeedCurve.curveImage_def, ConstSpeedCurve.curveImage_def]
    refine hausdorffDist_le_of_mem_dist (norm_nonneg _) ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨β.toConstSpeed t, ⟨t, ht, rfl⟩, ?_⟩
      simpa [dist_eq_norm, ArcLengthCurve.toConstSpeedMap, ht] using
        ContinuousMap.norm_coe_le_norm (α.toConstSpeedMap - β.toConstSpeedMap) ⟨t, ht⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨α.toConstSpeed t, ⟨t, ht, rfl⟩, ?_⟩
      rw [dist_comm]
      simpa [dist_eq_norm, ArcLengthCurve.toConstSpeedMap, ht] using
        ContinuousMap.norm_coe_le_norm (α.toConstSpeedMap - β.toConstSpeedMap) ⟨t, ht⟩
  rw [ArcLengthCurve.dist_eq]
  have hmin : hausdorffDist φ.curveImage ψ.curveImage ≤
      min ‖φ.toConstSpeedMap - ψ.toConstSpeedMap‖
        ‖φ.reverse.toConstSpeedMap - ψ.toConstSpeedMap‖ := by
    refine le_min (hbound φ ψ) ?_
    simpa [ArcLengthCurve.curveImage_reverse] using hbound φ.reverse ψ
  linarith [abs_nonneg (φ.length - ψ.length)]

/-! ### Unpenalized curve functional `E_μ^{λ,p}` (Problem 1.2) and Hausdorff continuity -/

/-- Unpenalized average-distance curve functional
`E_μ^{λ,p}(φ) := ∫ d(x, Γ_φ)^p dμ(x) + λ L(φ)` (Problem 1.2 `\label{main1}`, line 243). -/
noncomputable def avgDistCurveEnergy {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam p : ℝ) (φ : ArcLengthCurve d) : ℝ :=
  (∫ x, infDist x φ.curveImage ^ p ∂μ) + lam * φ.length

theorem avgDistCurveEnergy_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam p : ℝ) (φ : ArcLengthCurve d) :
    avgDistCurveEnergy μ lam p φ =
      (∫ x, infDist x φ.curveImage ^ p ∂μ) + lam * φ.length := by
  rfl

@[simp]
theorem avgDistCurveEnergy_reverse {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam p : ℝ) (φ : ArcLengthCurve d) :
    avgDistCurveEnergy μ lam p φ.reverse = avgDistCurveEnergy μ lam p φ := by
  simp [avgDistCurveEnergy_def]

@[simp]
theorem avgDistCurveEnergy_singleton {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam p : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    avgDistCurveEnergy μ lam p (ArcLengthCurve.singleton z) = ∫ x, dist x z ^ p ∂μ := by
  simp [avgDistCurveEnergy_def, infDist_singleton]

/-- Integrability of `x ↦ d(x, S)^p` with respect to any compactly supported finite measure `μ`
when `0 ≤ p`. -/
theorem integrable_infDist_rpow {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) {p : ℝ} (hp : 0 ≤ p)
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    Integrable (fun x ↦ infDist x S ^ p) μ := by
  have hcont : Continuous (fun x ↦ infDist x S ^ p) :=
    (continuous_infDist_pt S).rpow_const fun _ ↦ Or.inr hp
  obtain ⟨C, hC⟩ := hsupp.bddAbove_image hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable (max C 0) ?_
  filter_upwards [μ.support_mem_ae] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg infDist_nonneg p)]
  exact (hC (mem_image_of_mem _ hx)).trans (le_max_left C 0)

/-- Singleton upper bound `\eqref{EE finite}` (line 626) for general finite measures:
for any `z ∈ supp μ` and `p ≥ 0`, `E_μ^{λ,p}(singleton z) ≤ (diam supp μ)^p μ(ℝ^d)`. -/
theorem avgDistCurveEnergy_singleton_le {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ μ.support) :
    avgDistCurveEnergy μ lam p (ArcLengthCurve.singleton z) ≤
      diam μ.support ^ p * μ.real univ := by
  rw [avgDistCurveEnergy_singleton]
  have hint : Integrable (fun x ↦ dist x z ^ p) μ := by
    simpa only [infDist_singleton] using integrable_infDist_rpow hsupp hp {z}
  have hae : ∀ᵐ x ∂μ, dist x z ^ p ≤ diam μ.support ^ p := by
    filter_upwards [μ.support_mem_ae] with x hx
    exact Real.rpow_le_rpow dist_nonneg (dist_le_diam_of_mem hsupp.isBounded hx hz) hp
  calc
    (∫ x, dist x z ^ p ∂μ) ≤ ∫ _, diam μ.support ^ p ∂μ :=
      integral_mono_ae hint (integrable_const _) hae
    _ = diam μ.support ^ p * μ.real univ := by
      rw [integral_const, smul_eq_mul, mul_comm]

/-- Specialization of `\eqref{EE finite}` to probability measures (`μ(ℝ^d) = 1`). -/
theorem avgDistCurveEnergy_singleton_le_of_isProbabilityMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ μ.support) :
    avgDistCurveEnergy μ lam p (ArcLengthCurve.singleton z) ≤ diam μ.support ^ p := by
  simpa using avgDistCurveEnergy_singleton_le hsupp lam hp hz

/-- For nonempty bounded sets `S, T`, `|d(x, S) - d(x, T)| ≤ d_H(S, T)`. -/
theorem abs_infDist_sub_infDist_le_hausdorffDist {X : Type*} [PseudoMetricSpace X]
    {S T : Set X} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    (hT_ne : T.Nonempty) (hT_bdd : Bornology.IsBounded T) (x : X) :
    |infDist x S - infDist x T| ≤ hausdorffDist S T := by
  have hfin₁ : hausdorffEDist T S ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hT_ne hS_ne hT_bdd hS_bdd
  have hfin₂ : hausdorffEDist S T ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hS_ne hT_ne hS_bdd hT_bdd
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := infDist_le_infDist_add_hausdorffDist (x := x) hfin₁
    rw [hausdorffDist_comm] at h
    linarith
  · linarith [infDist_le_infDist_add_hausdorffDist (x := x) hfin₂]

/-- Continuity of `Σ ↦ ∫ d(x, Σ)^p dμ(x)` with respect to Hausdorff distance for compactly
supported finite measures `μ` and `p ≥ 0` (used in Theorem 2.4, Lemma 2.6, and Lemma 2.8). -/
theorem tendsto_integral_infDist_rpow_of_hausdorffDist {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) {p : ℝ} (hp : 0 ≤ p)
    {Ss : ℕ → Set (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSs_ne : ∀ n, (Ss n).Nonempty) (hSs_bdd : ∀ n, Bornology.IsBounded (Ss n))
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S)
    (hH : Tendsto (fun n ↦ hausdorffDist (Ss n) S) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, infDist x (Ss n) ^ p ∂μ) atTop
      (𝓝 (∫ x, infDist x S ^ p ∂μ)) := by
  obtain ⟨M, hM⟩ := hsupp.bddAbove_image (continuous_infDist_pt S).continuousOn
  have hev : ∀ᶠ n in atTop, hausdorffDist (Ss n) S < 1 :=
    (tendsto_order.1 hH).2 1 zero_lt_one
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (max M 0 + 1) ^ p) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n ↦
      (integrable_infDist_rpow hsupp hp (Ss n)).aestronglyMeasurable
  · filter_upwards [hev] with n hn
    filter_upwards [μ.support_mem_ae] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg infDist_nonneg p)]
    have hdiff := abs_infDist_sub_infDist_le_hausdorffDist
      (hSs_ne n) (hSs_bdd n) hS_ne hS_bdd x
    have hxS : infDist x S ≤ max M 0 :=
      (hM (mem_image_of_mem _ hx)).trans (le_max_left M 0)
    have hxSn : infDist x (Ss n) ≤ max M 0 + 1 := by
      linarith [(abs_sub_le_iff.1 hdiff).1]
    exact Real.rpow_le_rpow infDist_nonneg hxSn hp
  · filter_upwards with x
    have hdist : Tendsto (fun n ↦ infDist x (Ss n)) atTop (𝓝 (infDist x S)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(tendsto_order.1 hH).2 ε hε] with n hn
      rw [Real.dist_eq]
      exact (abs_infDist_sub_infDist_le_hausdorffDist
        (hSs_ne n) (hSs_bdd n) hS_ne hS_bdd x).trans_lt hn
    exact hdist.rpow_const (Or.inr hp)

/-- Continuity of `E_μ^{λ,p}` on `𝒞` for compactly supported finite measures `μ` and `p ≥ 0`. -/
theorem continuous_avgDistCurveEnergy {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support) (lam : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    Continuous (avgDistCurveEnergy μ lam p) := by
  rw [continuous_iff_seqContinuous]
  intro φs φ hφ
  have hlen := (tendsto_arcLengthCurve_iff.1 hφ).1
  have hH : Tendsto (fun n ↦ hausdorffDist (φs n).curveImage φ.curveImage) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ hausdorffDist_nonneg)
      (fun n ↦ hausdorffDist_curveImage_le_dist (φs n) φ)
      (tendsto_iff_dist_tendsto_zero.1 hφ)
  have hint := tendsto_integral_infDist_rpow_of_hausdorffDist hsupp hp
    (fun n ↦ (φs n).curveImage_nonempty) (fun n ↦ (φs n).isCompact_curveImage.isBounded)
    φ.curveImage_nonempty φ.isCompact_curveImage.isBounded hH
  exact hint.add (hlen.const_mul lam)

/-! ### Support neighborhood and regularity constants (`\eqref{Y}`, `\eqref{cal2}`) -/

/-- Thickened closed neighborhood `(supp μ)_r := {x ∈ ℝ^d : d(x, supp μ) ≤ r}`
(lines 1228, 1328). -/
def thickenedSupport {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | infDist x μ.support ≤ r}

theorem thickenedSupport_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    thickenedSupport μ r = {x | infDist x μ.support ≤ r} := by
  rfl

@[simp]
theorem mem_thickenedSupport_iff {d : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ thickenedSupport μ r ↔ infDist x μ.support ≤ r := by
  rfl

/-- Paper constant `D := 2 diam(supp μ)` (`\eqref{cal2}`, line 526). -/
noncomputable def supportDoubleDiam {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  2 * diam μ.support

theorem supportDoubleDiam_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    supportDoubleDiam μ = 2 * diam μ.support := by
  rfl

/-- Repaired derivative Lipschitz constant `Y(diam supp μ, μ(ℝ^d), λ, p, ε)` for general finite
measures `μ`, incorporating the total mass factor `μ.real Set.univ` in `ϑ := p D^{p-1} μ(ℝ^d)`. -/
noncomputable def derivLipschitzBound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) : ℝ :=
  Real.sqrt (2 * (2 * (p * supportDoubleDiam μ ^ (p - 1) * μ.real univ) + lam) / eps)

theorem derivLipschitzBound_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) :
    derivLipschitzBound μ lam eps p =
      Real.sqrt (2 * (2 * (p * supportDoubleDiam μ ^ (p - 1) * μ.real univ) + lam) / eps) := by
  rfl

/-- Paper's unadjusted formula `Y(diam supp μ, λ, p, ε) := √(2(2 p D^{p-1} + λ) / ε)` from
equations `\eqref{Y}`–`\eqref{cal2}` (lines 522–526), which coincides with `derivLipschitzBound`
when `μ` is a probability measure (`μ.real univ = 1`). -/
noncomputable def paperDerivLipschitzBound {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) : ℝ :=
  Real.sqrt (2 * (2 * (p * supportDoubleDiam μ ^ (p - 1)) + lam) / eps)

theorem paperDerivLipschitzBound_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (lam eps p : ℝ) :
    paperDerivLipschitzBound μ lam eps p =
      Real.sqrt (2 * (2 * (p * supportDoubleDiam μ ^ (p - 1)) + lam) / eps) := by
  rfl

/-- On probability measures, `derivLipschitzBound` equals `paperDerivLipschitzBound`. -/
theorem derivLipschitzBound_eq_paper_of_isProbabilityMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (lam eps p : ℝ) :
    derivLipschitzBound μ lam eps p = paperDerivLipschitzBound μ lam eps p := by
  simp [derivLipschitzBound_def, paperDerivLipschitzBound_def]

/-! ### Preliminary geometric inequalities and projected mass -/

/-- **Mean-value power inequality `\eqref{p lem}`** (lines 1577–1580):
For `p ≥ 1`, `C ≥ 0`, and `0 ≤ a, b ≤ C`, `|a^p - b^p| ≤ p |a - b| C^{p - 1}`. -/
theorem abs_rpow_sub_rpow_le {p C a b : ℝ}
    (hp : 1 ≤ p) (ha0 : 0 ≤ a) (haC : a ≤ C) (hb0 : 0 ≤ b) (hbC : b ≤ C) :
    |a ^ p - b ^ p| ≤ p * |a - b| * C ^ (p - 1) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb0 hbC ha0 haC (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hderiv : ∀ x ∈ Ioo b a,
        HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_le_of_lt hb0 hx.1
      exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc b a) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (zero_le_one.trans hp)
    obtain ⟨ξ, hξ, hEq⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hlt hcont
      fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
    rw [(hderiv ξ hξ).deriv] at hEq
    have hsub_nn : 0 ≤ a ^ p - b ^ p :=
      sub_nonneg.2 (Real.rpow_le_rpow hb0 hab (zero_le_one.trans hp))
    rw [abs_of_nonneg hsub_nn, abs_of_pos (sub_pos.2 hlt)]
    have hslope : a ^ p - b ^ p = p * ξ ^ (p - 1) * (a - b) :=
      ((eq_div_iff (sub_ne_zero.2 hlt.ne')).1 hEq).symm
    rw [hslope]
    have hpow : ξ ^ (p - 1) ≤ C ^ (p - 1) :=
      Real.rpow_le_rpow (hb0.trans hξ.1.le) (hξ.2.le.trans haC) (sub_nonneg.2 hp)
    have hp0 : 0 ≤ p := zero_le_one.trans hp
    have hab0 : 0 ≤ a - b := sub_nonneg.2 hab
    rw [mul_right_comm p (a - b)]
    gcongr

/-- **Unit-sphere chord-angle inequalities `\eqref{1-1 2 lem}`** (lines 1609–1613):
For unit vectors `v₁, v₂ ∈ S^{d-1}`, `‖v₁ - v₂‖ = 2 sin(∠(v₁, v₂) / 2)` and
`(1 / 2) ∠(v₁, v₂) ≤ ‖v₁ - v₂‖ ≤ ∠(v₁, v₂)`. -/
theorem half_angle_le_norm_sub_and_le_angle {d : ℕ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin d)} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1) :
    ‖v₁ - v₂‖ = 2 * Real.sin (InnerProductGeometry.angle v₁ v₂ / 2) ∧
      (1 / 2 : ℝ) * InnerProductGeometry.angle v₁ v₂ ≤ ‖v₁ - v₂‖ ∧
      ‖v₁ - v₂‖ ≤ InnerProductGeometry.angle v₁ v₂ := by
  have hchord := InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hv₁ hv₂
  have h0 : 0 ≤ InnerProductGeometry.angle v₁ v₂ / 2 :=
    div_nonneg (InnerProductGeometry.angle_nonneg v₁ v₂) (by norm_num)
  have hpi : InnerProductGeometry.angle v₁ v₂ / 2 ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi v₁ v₂) (by norm_num)
  refine ⟨hchord, ?_, ?_⟩
  · rw [hchord]
    have hmul : (2 / Real.pi) * (InnerProductGeometry.angle v₁ v₂ / 2) ≤
        Real.sin (InnerProductGeometry.angle v₁ v₂ / 2) :=
      Real.mul_le_sin h0 hpi
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hdiv : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]
      linarith
    have h1 : (1 / 2 : ℝ) * (InnerProductGeometry.angle v₁ v₂ / 2) ≤
        (2 / Real.pi) * (InnerProductGeometry.angle v₁ v₂ / 2) :=
      mul_le_mul_of_nonneg_right hdiv h0
    linarith
  · rw [hchord]
    have hsin : Real.sin (InnerProductGeometry.angle v₁ v₂ / 2) ≤
        InnerProductGeometry.angle v₁ v₂ / 2 :=
      Real.sin_le h0
    linarith

/-- Mass projecting onto `B` in `Σ`: `μ(π_Σ⁻¹(B))`, where `π_Σ := Metric.nearestPointProj Σ` is
the canonical nearest-point map from `PaperLib.Geometry.Euclidean.MedialAxis` (eq. `\eqref{proj}`
and Definition 3.2, lines 2038–2047). -/
noncomputable def projectedMass {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (S B : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  μ (Metric.nearestPointProj S ⁻¹' B)

theorem projectedMass_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (S B : Set (EuclideanSpace ℝ (Fin d))) :
    projectedMass μ S B = μ (Metric.nearestPointProj S ⁻¹' B) := by
  rfl

end Papers.arxiv_2012_14532
