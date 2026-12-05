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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2012_14532.RidgeProjection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Normal-Strip Volume Bound and Corollary 3.4 (`\label{mass proj}`)

Projected-mass regularity bound from Section 3.3 of `arXiv:2012.14532v1`:

1. **Unit-ball volume (`unitBallVolume`)**: `ω_m := √π^m / Γ(m/2 + 1)`, matching
   `InnerProductSpace.volume_ball` for every `m`-dimensional real inner product space.
2. **Tubular normal-strip volume bound (`volume_normalStrip_le`)**: For `d ≥ 2`, any positive-length
   `H²` arc-length curve `φ` with `Y`-Lipschitz tangent map `φ'`, `[t₀, t₁] ⊆ [0, L(φ)]`, and
   `D ≥ 0`, the `d`-dimensional Lebesgue measure of `normalStrip φ hL hH2 t₀ t₁ D` is bounded by
   `(t₁ - t₀) ω_{d-1} (D^{d-1} + ((d - 1) / d) D^d Y)`. The proof avoids global moving-frame
   injectivity by subdividing `[t₀, t₁]` into uniform intervals, decomposing each piece in the
   tangent-normal coordinates `TauCeti.orthogonalLineEquiv`, integrating via
   `TauCeti.volume_eq_lintegral_volume_lineSection` and `TauCeti.integral_norm_rpow_ball`, and
   passing to the mesh limit.
3. **Corollary 3.4 (`\label{mass proj}`)**: For `d ≥ 2`, `q ∈ [1, ∞]`, `μ ≪ volume` compactly
   supported and finite, `λ, ε > 0`, `p ≥ 1`, any minimizer `φ` of `ℰ_μ^{λ,ε,p}`, and
   `[t₀, t₁] ⊆ (0, L(φ))`, `corollary_3_4_projectedMass_Icc_le` bounds `projectedMass μ Γ_φ
   (φ '' [t₀, t₁])` by `‖dμ/dℒ^d‖_{L^q} ((t₁ - t₀) ω_{d-1} (D^{d-1} + ((d - 1)/d) D^d Y))^{1 -
   q⁻¹}` (with `[IsProbabilityMeasure μ]` specialization
   `corollary_3_4_projectedMass_Icc_le_of_isProbabilityMeasure`) under standard Lean axioms.
   (See `MassProjectionCounterexample.lean` for `thinRectangle_refutes_paper_mass_proj`, which
   refutes the paper's unadjusted `O(D^d)` exponent in `\eqref{est mass proj}`.)

## Main declarations

- `Papers.«arxiv-2012.14532».unitBallVolume`: `m`-dimensional Euclidean unit ball volume `ω_m`.
- `Papers.«arxiv-2012.14532».normalStrip`: normal-segment tubular region along `φ([t₀, t₁])`.
- `Papers.«arxiv-2012.14532».volume_normalStrip_le`: sharp Lebesgue measure bound on `normalStrip`.
- `Papers.«arxiv-2012.14532».corollary_3_4_projectedMass_Icc_le` and
  `corollary_3_4_projectedMass_Icc_le_of_isProbabilityMeasure`: repaired Corollary 3.4
  (`\label{mass proj}`, `\eqref{est mass proj}`).

## Source correspondence

- `curve-pen-arXiv.tex`, Corollary 3.4 (`\label{mass proj}`, `\eqref{est mass proj}`,
  lines 2074–2206)

## Formalization notes

- Corollary 3.4 (`\eqref{est mass proj}`, lines 2084, 2189) writes `D^d / d + D^{d+1} Y / (d + 1)`
  with `ω_{d-1}` defined as the `(d-1)`-ball volume (`\mathcal{L}^{d-1}(B_1^{d-1})`), omitting a
  factor `(d - 1)` from differentiation of `ω_{d-1} r^{d-1}` (`d ≥ 2`), so the true radial
  integral is `ω_{d-1} (D^{d-1} + ((d - 1)/d) D^d Y)` (`thinRectangle_refutes_paper_mass_proj` in
  `MassProjectionCounterexample.lean`).
- Line 2149 writes `sup_{x ∈ supp μ, y ∈ Γ_φ} |x - y| ≤ 2 D_supp + D_supp^p / λ = D`, whereas
  line 2091 defines `D := 2 diam(supp μ)`; only the point-to-curve distance bound
  `d(x, Γ_φ) ≤ 2 diam(supp μ)` (`infDist_le_supportDoubleDiam_of_mem_support`) is needed.
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Unit-ball volume and normal strip -/

/-- Volume `ω_m := √π^m / Γ(m / 2 + 1)` of the `m`-dimensional Euclidean unit ball
(`InnerProductSpace.volume_ball`). -/
noncomputable def unitBallVolume (m : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)

theorem unitBallVolume_def (m : ℕ) :
    unitBallVolume m = Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) := by
  rfl

theorem unitBallVolume_pos (m : ℕ) : 0 < unitBallVolume m := by
  rw [unitBallVolume_def]
  exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) m)
    (Real.Gamma_pos_of_pos (by positivity))

@[simp]
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume_def, pow_one, Nat.cast_one]
  have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgamma]
  have hne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hne]

/-- Tubular normal strip of radius `D` along `φ([t₀, t₁])`: points `x ∈ ℝ^d` admitting
`t ∈ [t₀, t₁]` with `‖x - φ(t)‖ ≤ D` and `⟪x - φ(t), φ'(t)⟫ = 0`. -/
noncomputable def normalStrip {d : ℕ} (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    (t₀ t₁ D : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ t ∈ Icc t₀ t₁, ∃ ht : t ∈ Icc 0 φ.length,
    ‖x - φ t‖ ≤ D ∧ ⟪x - φ t, φ.tangentMap hL hH2 ⟨t, ht⟩⟫_ℝ = 0}

theorem normalStrip_def {d : ℕ} (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    (t₀ t₁ D : ℝ) :
    normalStrip φ hL hH2 t₀ t₁ D =
      {x | ∃ t ∈ Icc t₀ t₁, ∃ ht : t ∈ Icc 0 φ.length,
        ‖x - φ t‖ ≤ D ∧ ⟪x - φ t, φ.tangentMap hL hH2 ⟨t, ht⟩⟫_ℝ = 0} := by
  rfl

private theorem isClosed_normalStrip {d : ℕ} (φ : ArcLengthCurve d) (hL : 0 < φ.length)
    (hH2 : φ.MemH2) (t₀ t₁ D : ℝ) :
    IsClosed (normalStrip φ hL hH2 t₀ t₁ D) := by
  rw [← isSeqClosed_iff_isClosed]
  intro xs x hxs hlim
  choose ts hts_mem hts_Icc hts_norm hts_inn using hxs
  let K : Set ℝ := Icc t₀ t₁ ∩ Icc 0 φ.length
  have hK : IsCompact K := isCompact_Icc.inter isCompact_Icc
  obtain ⟨t, htK, a, ha_strict, ha_lim⟩ :=
    hK.tendsto_subseq (fun n ↦ ⟨hts_mem n, hts_Icc n⟩)
  have ht_cl : Continuous (fun s : ℝ ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le s)) :=
    (φ.tangentMap hL hH2).continuous.comp continuous_projIcc
  have hx_sub : Tendsto (xs ∘ a) atTop (𝓝 x) := hlim.comp ha_strict.tendsto_atTop
  have hφ_sub : Tendsto (fun k ↦ φ (ts (a k))) atTop (𝓝 (φ t)) :=
    (φ.continuous.tendsto t).comp ha_lim
  have hT_sub : Tendsto (fun k ↦ φ.tangentMap hL hH2 ⟨ts (a k), hts_Icc (a k)⟩)
      atTop (𝓝 (φ.tangentMap hL hH2 ⟨t, htK.2⟩)) := by
    have hproj : (fun k ↦ φ.tangentMap hL hH2 ⟨ts (a k), hts_Icc (a k)⟩) =
        fun k ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (ts (a k))) := by
      funext k
      congr 1
      exact Subtype.ext (by simp [projIcc_of_mem hL.le (hts_Icc (a k))])
    rw [hproj]
    have hpt : Tendsto ((fun s : ℝ ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le s)) ∘
        (ts ∘ a)) atTop (𝓝 (φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le t))) :=
      (ht_cl.tendsto t).comp ha_lim
    have heq_t : projIcc 0 φ.length hL.le t = ⟨t, htK.2⟩ :=
      projIcc_of_mem hL.le htK.2
    rw [heq_t] at hpt
    exact hpt
  have hnorm_sub : Tendsto (fun k ↦ ‖xs (a k) - φ (ts (a k))‖) atTop (𝓝 ‖x - φ t‖) :=
    (hx_sub.sub hφ_sub).norm
  have hinn_sub : Tendsto (fun k ↦
      ⟪xs (a k) - φ (ts (a k)), φ.tangentMap hL hH2 ⟨ts (a k), hts_Icc (a k)⟩⟫_ℝ) atTop
      (𝓝 ⟪x - φ t, φ.tangentMap hL hH2 ⟨t, htK.2⟩⟫_ℝ) :=
    (hx_sub.sub hφ_sub).inner hT_sub
  refine ⟨t, htK.1, htK.2,
    le_of_tendsto hnorm_sub (Eventually.of_forall fun k ↦ hts_norm (a k)),
    tendsto_nhds_unique hinn_sub (by simp_rw [hts_inn]; exact tendsto_const_nhds)⟩

/-! ### Single-cell Lebesgue bound via orthogonal-line decomposition -/

private theorem volume_ball_orthogonal_span_singleton {d : ℕ} (hd : 2 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (ball (0 : (ℝ ∙ v)ᗮ) R) = R ^ (d - 1) * unitBallVolume (d - 1) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one (𝕜 := ℝ) hv_ne
  have hfin_pos : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by rw [hfin]; omega
  have : Nontrivial (ℝ ∙ v)ᗮ := Module.nontrivial_of_finrank_pos hfin_pos
  rw [measureReal_def, InnerProductSpace.volume_ball, hfin, unitBallVolume_def,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (by positivity)).le)]

private theorem volume_orthogonal_slice_le {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {R : ℝ} (_hR : 0 ≤ R) {len : (ℝ ∙ v)ᗮ → ℝ}
    (hw : ∀ y : (ℝ ∙ v)ᗮ, ∀ t : ℝ, (y : EuclideanSpace ℝ (Fin d)) + t • v ∈ S →
      y ∈ ball (0 : (ℝ ∙ v)ᗮ) R)
    (hs : ∀ y : (ℝ ∙ v)ᗮ, ∀ t₁ t₂ : ℝ,
      (y : EuclideanSpace ℝ (Fin d)) + t₁ • v ∈ S →
      (y : EuclideanSpace ℝ (Fin d)) + t₂ • v ∈ S →
      |t₁ - t₂| ≤ len y) :
    volume S ≤ ∫⁻ y in ball (0 : (ℝ ∙ v)ᗮ) R, ENNReal.ofReal (len y) := by
  rw [TauCeti.volume_eq_lintegral_volume_lineSection v hv hS.nullMeasurableSet]
  have hzero : ∀ y : (ℝ ∙ v)ᗮ, y ∉ ball (0 : (ℝ ∙ v)ᗮ) R →
      volume {t : ℝ | (y : EuclideanSpace ℝ (Fin d)) + t • v ∈ S} = 0 := by
    intro y hy
    have hemp : {t : ℝ | (y : EuclideanSpace ℝ (Fin d)) + t • v ∈ S} = ∅ := by
      ext t; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ht; exact hy (hw y t ht)
    rw [hemp, measure_empty]
  have hle : ∀ y : (ℝ ∙ v)ᗮ, y ∈ ball (0 : (ℝ ∙ v)ᗮ) R →
      volume {t : ℝ | (y : EuclideanSpace ℝ (Fin d)) + t • v ∈ S} ≤ ENNReal.ofReal (len y) := by
    intro y _
    refine (Real.volume_le_diam _).trans ?_
    refine Metric.ediam_le_iff.2 fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hs y t₁ t₂ ht₁ ht₂)
  calc ∫⁻ y : (ℝ ∙ v)ᗮ, volume {t : ℝ | (y : EuclideanSpace ℝ (Fin d)) + t • v ∈ S}
    _ = ∫⁻ y in ball (0 : (ℝ ∙ v)ᗮ) R,
          volume {t : ℝ | (y : EuclideanSpace ℝ (Fin d)) + t • v ∈ S} :=
        (setLIntegral_eq_of_support_subset fun y hy ↦ by
          by_contra hyB; exact hy (hzero y hyB)).symm
    _ ≤ ∫⁻ y in ball (0 : (ℝ ∙ v)ᗮ) R, ENNReal.ofReal (len y) :=
        setLIntegral_mono' measurableSet_ball fun y hy ↦ hle y hy

private theorem lintegral_radial_weight_ball_eq {d : ℕ} (hd : 2 ≤ d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) {R Y α : ℝ} (hR : 0 ≤ R)
    (hY : 0 ≤ Y) (hα : 0 ≤ α) :
    ∫⁻ w in ball (0 : (ℝ ∙ v)ᗮ) R, ENNReal.ofReal (α + ‖w‖ * Y) =
      ENNReal.ofReal (unitBallVolume (d - 1) *
        (α * R ^ (d - 1) + ((d - 1 : ℝ) / d) * R ^ d * Y)) := by
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = d - 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one (𝕜 := ℝ) hv_ne
  have hfin_pos : (0 : ℝ) < (Module.finrank ℝ (ℝ ∙ v)ᗮ : ℝ) := by
    rw [hfin]; exact_mod_cast (by omega : 0 < d - 1)
  have hint1 : IntegrableOn (fun _ : (ℝ ∙ v)ᗮ ↦ α) (ball 0 R) volume :=
    (integrableOn_const_iff).2 (Or.inr measure_ball_lt_top)
  have hint2 : IntegrableOn (fun w : (ℝ ∙ v)ᗮ ↦ ‖w‖ ^ (1 : ℝ)) (ball 0 R) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by linarith)
  have hint2' : IntegrableOn (fun w : (ℝ ∙ v)ᗮ ↦ ‖w‖) (ball 0 R) volume := by
    simpa [Real.rpow_one] using hint2
  have hint_sum : IntegrableOn (fun w : (ℝ ∙ v)ᗮ ↦ α + ‖w‖ * Y) (ball 0 R) volume :=
    hint1.add (hint2'.mul_const Y)
  have hnonneg : ∀ᵐ w ∂(volume.restrict (ball (0 : (ℝ ∙ v)ᗮ) R)), 0 ≤ α + ‖w‖ * Y :=
    Eventually.of_forall fun w ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_sum hnonneg]
  congr 1
  rw [integral_add hint1 (hint2'.mul_const Y),
    setIntegral_const, smul_eq_mul, volume_ball_orthogonal_span_singleton hd hv hR,
    integral_mul_const]
  have hrpow : ∫ w in ball (0 : (ℝ ∙ v)ᗮ) R, ‖w‖ ^ (1 : ℝ) =
      unitBallVolume (d - 1) * (((d - 1 : ℝ) / d) * R ^ d) := by
    rw [TauCeti.integral_norm_rpow_ball (by linarith) hR,
      volume_ball_orthogonal_span_singleton hd hv zero_le_one, one_pow, one_mul, hfin]
    have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      have : 1 ≤ d := by omega
      simp [Nat.cast_sub this]
    rw [hd_sub, show (d : ℝ) - 1 + 1 = (d : ℝ) by ring, Real.rpow_natCast]
    ring
  have hrpow' : ∫ w in ball (0 : (ℝ ∙ v)ᗮ) R, ‖w‖ =
      unitBallVolume (d - 1) * (((d - 1 : ℝ) / d) * R ^ d) := by
    simpa [Real.rpow_one] using hrpow
  rw [hrpow']
  ring

private theorem cell_osc_step1 {h Y wnorm D1 D2 N1 N2 s1 s2 : ℝ}
    (h_nn : 0 ≤ h) (hY_nn : 0 ≤ Y) (hw_nn : 0 ≤ wnorm)
    (hD1_78 : (7 / 8 : ℝ) ≤ D1) (hD2_78 : (7 / 8 : ℝ) ≤ D2) (hD2_le : D2 ≤ 1)
    (hD_diff : |D2 - D1| ≤ (1 / 2 : ℝ) * (Y * h) ^ 2)
    (h1_sub : 1 - D1 * D2 ≤ (Y * h) ^ 2)
    (hs_diff : (s1 - s2) * (D1 * D2) = (N1 - N2) * D2 + N2 * (D2 - D1))
    (hN12 : |N1 - N2| ≤ (1 + wnorm * Y) * h + Y * h ^ 2)
    (hN2 : |N2| ≤ (1 + wnorm * Y) * h) :
    |s1 - s2| ≤ (1 + wnorm * Y + Y * h + (1 / 2) * (1 + wnorm * Y) * (Y * h) ^ 2) *
      (1 + (64 / 49 : ℝ) * (Y * h) ^ 2) * h := by
  let M : ℝ := 1 + wnorm * Y + Y * h + (1 / 2) * (1 + wnorm * Y) * (Y * h) ^ 2
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hprod_ge : (49 / 64 : ℝ) ≤ D1 * D2 := by nlinarith
  have hprod_pos : 0 < D1 * D2 := by linarith
  have hM_eq : (1 + wnorm * Y) * h + Y * h ^ 2 +
      (1 + wnorm * Y) * h * ((1 / 2 : ℝ) * (Y * h) ^ 2) = M * h := by dsimp only [M]; ring
  have hnum_tot : |N1 - N2| * D2 + |N2| * |D2 - D1| ≤ M * h := by
    have hp1 : |N1 - N2| * D2 ≤ ((1 + wnorm * Y) * h + Y * h ^ 2) * 1 :=
      mul_le_mul hN12 hD2_le (by linarith) (by positivity)
    have hp2 : |N2| * |D2 - D1| ≤ ((1 + wnorm * Y) * h) * ((1 / 2 : ℝ) * (Y * h) ^ 2) :=
      mul_le_mul hN2 hD_diff (abs_nonneg _) (by positivity)
    linarith [hM_eq]
  have hprod_diff : |s1 - s2| * (D1 * D2) ≤ |N1 - N2| * D2 + |N2| * |D2 - D1| := by
    calc |s1 - s2| * (D1 * D2) = |(s1 - s2) * (D1 * D2)| := by
          rw [abs_mul, abs_of_pos hprod_pos]
      _ = |(N1 - N2) * D2 + N2 * (D2 - D1)| := by rw [hs_diff]
      _ ≤ |(N1 - N2) * D2| + |N2 * (D2 - D1)| := abs_add_le _ _
      _ = |N1 - N2| * D2 + |N2| * |D2 - D1| := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < D2)]
  have hdiv_le : |s1 - s2| ≤ (M * h) / (D1 * D2) := by
    rw [le_div_iff₀ hprod_pos]; exact hprod_diff.trans hnum_tot
  have hinv_le : (1 : ℝ) / (D1 * D2) ≤ 1 + (64 / 49 : ℝ) * (Y * h) ^ 2 := by
    have hdiv : (1 : ℝ) / (D1 * D2) - 1 = (1 - D1 * D2) / (D1 * D2) := div_sub_one hprod_pos.ne'
    have hquo : (1 - D1 * D2) / (D1 * D2) ≤ (Y * h) ^ 2 / (49 / 64 : ℝ) :=
      div_le_div₀ (sq_nonneg _) h1_sub (by norm_num) hprod_ge
    linarith
  refine hdiv_le.trans ?_
  rw [div_eq_mul_inv, ← one_div]
  exact (mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hM_nn h_nn)).trans_eq (by ring)

private theorem cell_osc_step2 {D h Y wnorm : ℝ}
    (hD : 0 ≤ D) (h_nn : 0 ≤ h) (hh_le : h ≤ 1) (hY_nn : 0 ≤ Y) (hsmall : Y * h ≤ 1 / 2)
    (hw_norm_le : wnorm ≤ D + 2 * h) :
    (1 + wnorm * Y + Y * h + (1 / 2) * (1 + wnorm * Y) * (Y * h) ^ 2) *
      (1 + (64 / 49 : ℝ) * (Y * h) ^ 2) ≤
      1 + wnorm * Y + 8 * (Y + Y ^ 2 * (D + 2 + 1) + Y ^ 3 * (D + 2 + 1) ^ 2) * h := by
  let K : ℝ := D + 2 + 1
  let C : ℝ := 8 * (Y + Y ^ 2 * K + Y ^ 3 * K ^ 2)
  let M : ℝ := 1 + wnorm * Y + Y * h + (1 / 2) * (1 + wnorm * Y) * (Y * h) ^ 2
  have hK_ge : 1 ≤ K := by dsimp only [K]; linarith
  have hwK : wnorm ≤ K := hw_norm_le.trans (by dsimp only [K]; linarith)
  have hw1 : 1 + wnorm * Y ≤ 1 + K * Y := by gcongr
  have hM_split : M ≤ (1 + wnorm * Y) + (Y + (1 / 4) * (1 + K * Y) * Y) * h := by
    have h2 : (1 / 2 : ℝ) * (1 + wnorm * Y) * (Y * h) * Y ≤ (1 / 4) * (1 + K * Y) * Y := by
      have ha : (1 / 2 : ℝ) * (1 + wnorm * Y) * (Y * h) ≤ (1 / 2) * (1 + K * Y) * (1 / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw1 (by norm_num)) hsmall
          (mul_nonneg hY_nn h_nn) (by positivity)
      exact (mul_le_mul_of_nonneg_right ha hY_nn).trans_eq (by ring)
    have h4 : ((1 / 2 : ℝ) * (1 + wnorm * Y) * (Y * h) * Y) * h ≤
        ((1 / 4) * (1 + K * Y) * Y) * h := mul_le_mul_of_nonneg_right h2 h_nn
    have h5 : (1 / 2 : ℝ) * (1 + wnorm * Y) * (Y * h) ^ 2 =
        ((1 / 2 : ℝ) * (1 + wnorm * Y) * (Y * h) * Y) * h := by ring
    dsimp only [M]; linarith
  have hM_const : M ≤ 3 / 2 + K * Y + (1 / 4) * Y + (1 / 4) * K * Y ^ 2 := by
    have ha : (Y * h) ^ 2 ≤ (1 / 2 : ℝ) * Y := by
      calc (Y * h) ^ 2 = (Y * h) * (Y * h) := sq _
        _ ≤ (1 / 2) * (Y * 1) :=
            mul_le_mul hsmall (mul_le_mul_of_nonneg_left hh_le hY_nn)
              (mul_nonneg hY_nn h_nn) (by norm_num)
        _ = (1 / 2 : ℝ) * Y := by ring
    have hc : (1 / 2 : ℝ) * (1 + wnorm * Y) * (Y * h) ^ 2 ≤
        (1 / 2 : ℝ) * (1 + K * Y) * ((1 / 2) * Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hw1 (by norm_num)) ha (sq_nonneg _) (by positivity)
    dsimp only [M]; linarith
  have hYh2 : (64 / 49 : ℝ) * (Y * h) ^ 2 ≤ (32 / 49 : ℝ) * Y * h := by
    have h2 : (Y * h) ^ 2 ≤ (1 / 2 : ℝ) * (Y * h) :=
      (sq (Y * h)).symm ▸ mul_le_mul_of_nonneg_right hsmall (mul_nonneg hY_nn h_nn)
    linarith
  have hrem2 : M * ((64 / 49 : ℝ) * (Y * h) ^ 2) ≤
      ((32 / 49 : ℝ) * ((3 / 2 : ℝ) * Y + K * Y ^ 2 + (1 / 4 : ℝ) * Y ^ 2 +
        (1 / 4 : ℝ) * K * Y ^ 3)) * h := by
    have ha : M * ((64 / 49 : ℝ) * (Y * h) ^ 2) ≤
        (3 / 2 + K * Y + (1 / 4) * Y + (1 / 4) * K * Y ^ 2) * ((32 / 49 : ℝ) * Y * h) :=
      mul_le_mul hM_const hYh2 (by positivity) (by positivity)
    exact ha.trans_eq (by ring)
  have hsum_coeff : (Y + (1 / 4) * (1 + K * Y) * Y) +
      (32 / 49 : ℝ) * ((3 / 2 : ℝ) * Y + K * Y ^ 2 + (1 / 4 : ℝ) * Y ^ 2 +
        (1 / 4 : ℝ) * K * Y ^ 3) ≤ C := by
    have hK2 : 1 ≤ K ^ 2 := by nlinarith
    have hKY : Y ≤ K * Y := le_mul_of_one_le_left hY_nn hK_ge
    have hK2Y : K * Y ≤ K ^ 2 * Y :=
      mul_le_mul_of_nonneg_right (by nlinarith) hY_nn
    have hY2 : Y ^ 2 ≤ Y ^ 2 * K := le_mul_of_one_le_right (sq_nonneg Y) hK_ge
    have hY2_K2 : Y ^ 2 * K ≤ Y ^ 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Y)
    have hKY3 : K * Y ^ 3 ≤ Y ^ 3 * K ^ 2 := by nlinarith [pow_nonneg hY_nn 3]
    dsimp only [C]
    nlinarith
  have hcomb : M * (1 + (64 / 49 : ℝ) * (Y * h) ^ 2) =
      M + M * ((64 / 49 : ℝ) * (Y * h) ^ 2) := by ring
  have hsh : ((Y + (1 / 4) * (1 + K * Y) * Y) +
      (32 / 49 : ℝ) * ((3 / 2 : ℝ) * Y + K * Y ^ 2 + (1 / 4 : ℝ) * Y ^ 2 +
        (1 / 4 : ℝ) * K * Y ^ 3)) * h ≤ C * h := mul_le_mul_of_nonneg_right hsum_coeff h_nn
  change M * (1 + (64 / 49 : ℝ) * (Y * h) ^ 2) ≤ 1 + wnorm * Y + C * h
  linarith

private theorem cell_osc_algebra_bound {D h Y wnorm D1 D2 N1 N2 s1 s2 : ℝ}
    (hD : 0 ≤ D) (h_nn : 0 ≤ h) (hh_le : h ≤ 1) (hY_nn : 0 ≤ Y) (hsmall : Y * h ≤ 1 / 2)
    (hw_norm_le : wnorm ≤ D + 2 * h) (hw_nn : 0 ≤ wnorm)
    (hD1_lb : 1 - (1 / 2 : ℝ) * (Y * h) ^ 2 ≤ D1) (hD1_78 : (7 / 8 : ℝ) ≤ D1) (hD1_le : D1 ≤ 1)
    (hD2_lb : 1 - (1 / 2 : ℝ) * (Y * h) ^ 2 ≤ D2) (hD2_78 : (7 / 8 : ℝ) ≤ D2) (hD2_le : D2 ≤ 1)
    (hs_diff : (s1 - s2) * (D1 * D2) = (N1 - N2) * D2 + N2 * (D2 - D1))
    (hN12 : |N1 - N2| ≤ (1 + wnorm * Y) * h + Y * h ^ 2)
    (hN2 : |N2| ≤ (1 + wnorm * Y) * h) :
    |s1 - s2| ≤ (1 + wnorm * Y +
      8 * (Y + Y ^ 2 * (D + 2 + 1) + Y ^ 3 * (D + 2 + 1) ^ 2) * h) * h := by
  have hD_diff : |D2 - D1| ≤ (1 / 2 : ℝ) * (Y * h) ^ 2 := by rw [abs_le]; constructor <;> linarith
  have h1_sub : 1 - D1 * D2 ≤ (Y * h) ^ 2 := by nlinarith
  have h1 := cell_osc_step1 h_nn hY_nn hw_nn hD1_78 hD2_78 hD2_le hD_diff h1_sub hs_diff hN12 hN2
  have h2 := cell_osc_step2 hD h_nn hh_le hY_nn hsmall hw_norm_le
  exact h1.trans (mul_le_mul_of_nonneg_right h2 h_nn)

private theorem normalStrip_hw_ball {d : ℕ} (φ : ArcLengthCurve d) (hL : 0 < φ.length)
    (hH2 : φ.MemH2) {D u₀ u₁ : ℝ} (_hD : 0 ≤ D) (hu : u₀ < u₁) :
    let v : EuclideanSpace ℝ (Fin d) :=
      φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le u₀)
    let S' : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun y ↦ φ u₀ + y) ⁻¹' normalStrip φ hL hH2 u₀ u₁ D
    ∀ w : (ℝ ∙ v)ᗮ, ∀ s : ℝ, (w : EuclideanSpace ℝ (Fin d)) + s • v ∈ S' →
      w ∈ ball (0 : (ℝ ∙ v)ᗮ) (D + 2 * (u₁ - u₀)) := by
  intro v S' w s hwS
  rw [mem_ball_zero_iff]
  rcases hwS with ⟨t, ht, -, hnorm, -⟩
  have h_pos : 0 < u₁ - u₀ := sub_pos.2 hu
  have hv_norm : ‖v‖ = 1 := φ.norm_tangentMap hL hH2 _
  have hx_norm : ‖(w : EuclideanSpace ℝ (Fin d)) + s • v‖ ≤ D + (u₁ - u₀) := by
    have heq : (w : EuclideanSpace ℝ (Fin d)) + s • v =
        ((φ u₀ + ((w : EuclideanSpace ℝ (Fin d)) + s • v)) - φ t) + (φ t - φ u₀) := by module
    have htri : ‖(w : EuclideanSpace ℝ (Fin d)) + s • v‖ ≤
        ‖(φ u₀ + ((w : EuclideanSpace ℝ (Fin d)) + s • v)) - φ t‖ + ‖φ t - φ u₀‖ :=
      (congrArg norm heq).le.trans (norm_add_le _ _)
    have hφt : ‖φ t - φ u₀‖ ≤ u₁ - u₀ := by
      refine (φ.norm_apply_sub_le u₀ t).trans ?_
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
    have hstep : ‖(φ u₀ + ((w : EuclideanSpace ℝ (Fin d)) + s • v)) - φ t‖ ≤ D := hnorm
    linarith
  have hsq : ‖w‖ ^ 2 ≤ (D + (u₁ - u₀)) ^ 2 := by
    have hpy := TauCeti.norm_add_smul_sq v hv_norm w s
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hpow : ‖(w : EuclideanSpace ℝ (Fin d)) + s • v‖ ^ 2 ≤ (D + (u₁ - u₀)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx_norm 2
    have hww : ‖(w : EuclideanSpace ℝ (Fin d))‖ = ‖w‖ := rfl
    linarith
  have hw_le : ‖w‖ ≤ D + (u₁ - u₀) := by nlinarith [norm_nonneg w, h_pos]
  linarith

private theorem normalStrip_slice_osc_le {d : ℕ}
    (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    {Y : ℝ} (hY_nn : 0 ≤ Y)
    (hY_lip : LipschitzWith (Real.toNNReal Y) (φ.tangentMap hL hH2))
    {D u₀ u₁ : ℝ} (hD : 0 ≤ D) (hu : u₀ < u₁) (hh_le : u₁ - u₀ ≤ 1)
    (hsmall : Y * (u₁ - u₀) ≤ 1 / 2) :
    let v : EuclideanSpace ℝ (Fin d) :=
      φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le u₀)
    let S' : Set (EuclideanSpace ℝ (Fin d)) :=
      (fun y ↦ φ u₀ + y) ⁻¹' normalStrip φ hL hH2 u₀ u₁ D
    let h : ℝ := u₁ - u₀
    let R : ℝ := D + 2 * h
    let C : ℝ := 8 * (Y + Y ^ 2 * (D + 2 + 1) + Y ^ 3 * (D + 2 + 1) ^ 2)
    (∀ w : (ℝ ∙ v)ᗮ, ∀ s : ℝ, (w : EuclideanSpace ℝ (Fin d)) + s • v ∈ S' →
      w ∈ ball (0 : (ℝ ∙ v)ᗮ) R) ∧
    (∀ w : (ℝ ∙ v)ᗮ, ∀ s₁ s₂ : ℝ,
      (w : EuclideanSpace ℝ (Fin d)) + s₁ • v ∈ S' →
      (w : EuclideanSpace ℝ (Fin d)) + s₂ • v ∈ S' →
      |s₁ - s₂| ≤ (1 + ‖w‖ * Y + C * h) * h) := by
  intro v S' h R C
  have hw_ball := normalStrip_hw_ball φ hL hH2 hD hu
  refine ⟨hw_ball, fun w s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  let T : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le t)
  have hT_norm : ∀ t, ‖T t‖ = 1 := fun t ↦ φ.norm_tangentMap hL hH2 _
  have hv_norm : ‖v‖ = 1 := hT_norm u₀
  have h_nn : 0 ≤ h := (sub_pos.2 hu).le
  have hT_lip : ∀ s t, ‖T s - T t‖ ≤ Y * |s - t| := fun s t ↦ by
    have h1 := hY_lip.dist_le_mul (projIcc 0 φ.length hL.le s) (projIcc 0 φ.length hL.le t)
    rw [Real.coe_toNNReal Y hY_nn, dist_eq_norm, Subtype.dist_eq, Real.dist_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hY_nn)
    rw [← Real.dist_eq, ← Real.dist_eq, ← ENNReal.ofReal_le_ofReal_iff dist_nonneg,
      ← edist_dist, ← edist_dist]
    have hproj := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := φ.length) hL.le).edist_le_mul s t
    simpa [Subtype.edist_eq] using hproj
  have hw_norm_le : ‖w‖ ≤ R := (mem_ball_zero_iff.1 (hw_ball w s₁ hs₁)).le
  rcases hs₁ with ⟨t₁, ht₁, ht₁_Icc, -, hinn₁⟩
  rcases hs₂ with ⟨t₂, ht₂, ht₂_Icc, -, hinn₂⟩
  have hT_eq : ∀ {t : ℝ} (ht : t ∈ Icc 0 φ.length),
      φ.tangentMap hL hH2 ⟨t, ht⟩ = T t := fun ht ↦ by simp [T, projIcc_of_mem hL.le ht]
  rw [hT_eq ht₁_Icc] at hinn₁; rw [hT_eq ht₂_Icc] at hinn₂
  have hsub_u : ∀ t ∈ Icc u₀ u₁, |t - u₀| ≤ h := fun t ht ↦ by
    rw [abs_of_nonneg (sub_nonneg.2 ht.1)]; linarith [ht.2]
  have hdiff_t : |t₁ - t₂| ≤ h :=
    abs_sub_le_iff.2 ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
  have hTv : ∀ t ∈ Icc u₀ u₁, ‖T t - v‖ ≤ Y * h := fun t ht ↦
    (hT_lip t u₀).trans (mul_le_mul_of_nonneg_left (hsub_u t ht) hY_nn)
  have hden_ge : ∀ t ∈ Icc u₀ u₁, 1 - (1 / 2 : ℝ) * (Y * h) ^ 2 ≤ ⟪v, T t⟫_ℝ ∧
      (7 / 8 : ℝ) ≤ ⟪v, T t⟫_ℝ ∧ ⟪v, T t⟫_ℝ ≤ 1 := fun t ht ↦ by
    have hsq : ‖T t - v‖ ^ 2 = 2 - 2 * ⟪v, T t⟫_ℝ := by
      rw [norm_sub_sq_real, hT_norm t, hv_norm, real_inner_comm (T t) v]; ring
    have hsq_le : ‖T t - v‖ ^ 2 ≤ (Y * h) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hTv t ht) 2
    have hsmall_sq : (Y * h) ^ 2 ≤ 1 / 4 := by nlinarith [mul_nonneg hY_nn h_nn]
    have hup : ⟪v, T t⟫_ℝ ≤ 1 := by
      have := abs_real_inner_le_norm v (T t)
      rw [hv_norm, hT_norm t, mul_one] at this; exact (le_abs_self _).trans this
    exact ⟨by linarith, by linarith, hup⟩
  have hnum_eq : ∀ {t s : ℝ}, ⟪φ u₀ + ((w : EuclideanSpace ℝ (Fin d)) + s • v) - φ t, T t⟫_ℝ = 0 →
      s * ⟪v, T t⟫_ℝ = ⟪φ t - φ u₀, T t⟫_ℝ - ⟪(w : EuclideanSpace ℝ (Fin d)), T t - v⟫_ℝ := by
    intro t s heq
    have hwv : ⟪(w : EuclideanSpace ℝ (Fin d)), v⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
    have hsplit : φ u₀ + ((w : EuclideanSpace ℝ (Fin d)) + s • v) - φ t =
        (w : EuclideanSpace ℝ (Fin d)) + s • v - (φ t - φ u₀) := by module
    rw [hsplit, inner_sub_left, inner_add_left, real_inner_smul_left] at heq
    have hsub : ⟪(w : EuclideanSpace ℝ (Fin d)), T t - v⟫_ℝ =
        ⟪(w : EuclideanSpace ℝ (Fin d)), T t⟫_ℝ := by rw [inner_sub_right, hwv, sub_zero]
    rw [hsub]
    linarith
  set D₁ := ⟪v, T t₁⟫_ℝ; set D₂ := ⟪v, T t₂⟫_ℝ
  set N₁ := ⟪φ t₁ - φ u₀, T t₁⟫_ℝ - ⟪(w : EuclideanSpace ℝ (Fin d)), T t₁ - v⟫_ℝ
  set N₂ := ⟪φ t₂ - φ u₀, T t₂⟫_ℝ - ⟪(w : EuclideanSpace ℝ (Fin d)), T t₂ - v⟫_ℝ
  have hs₁_eq : s₁ * D₁ = N₁ := hnum_eq hinn₁
  have hs₂_eq : s₂ * D₂ = N₂ := hnum_eq hinn₂
  obtain ⟨hD₁_lb, hD₁_78, hD₁_le⟩ := hden_ge t₁ ht₁
  obtain ⟨hD₂_lb, hD₂_78, hD₂_le⟩ := hden_ge t₂ ht₂
  have hs_diff : (s₁ - s₂) * (D₁ * D₂) = (N₁ - N₂) * D₂ + N₂ * (D₂ - D₁) := by
    calc (s₁ - s₂) * (D₁ * D₂) = (s₁ * D₁) * D₂ - (s₂ * D₂) * D₁ := by ring
      _ = N₁ * D₂ - N₂ * D₁ := by rw [hs₁_eq, hs₂_eq]
      _ = (N₁ - N₂) * D₂ + N₂ * (D₂ - D₁) := by ring
  have hN₁₂ : |N₁ - N₂| ≤ (1 + ‖w‖ * Y) * h + Y * h ^ 2 := by
    have hterm1 : |⟪φ t₁ - φ u₀, T t₁⟫_ℝ - ⟪φ t₂ - φ u₀, T t₂⟫_ℝ| ≤ h + Y * h ^ 2 := by
      have hid : ⟪φ t₁ - φ u₀, T t₁⟫_ℝ - ⟪φ t₂ - φ u₀, T t₂⟫_ℝ =
          ⟪φ t₁ - φ t₂, T t₁⟫_ℝ + ⟪φ t₂ - φ u₀, T t₁ - T t₂⟫_ℝ := by
        calc ⟪φ t₁ - φ u₀, T t₁⟫_ℝ - ⟪φ t₂ - φ u₀, T t₂⟫_ℝ
          _ = ⟪(φ t₁ - φ t₂) + (φ t₂ - φ u₀), T t₁⟫_ℝ - ⟪φ t₂ - φ u₀, T t₂⟫_ℝ := by
              congr 2; module
          _ = ⟪φ t₁ - φ t₂, T t₁⟫_ℝ + (⟪φ t₂ - φ u₀, T t₁⟫_ℝ - ⟪φ t₂ - φ u₀, T t₂⟫_ℝ) := by
              rw [inner_add_left]; ring
          _ = ⟪φ t₁ - φ t₂, T t₁⟫_ℝ + ⟪φ t₂ - φ u₀, T t₁ - T t₂⟫_ℝ := by
              rw [← inner_sub_right]
      rw [hid]
      have ha : |⟪φ t₁ - φ t₂, T t₁⟫_ℝ| ≤ h :=
        (abs_real_inner_le_norm _ _).trans (by
          rw [hT_norm t₁, mul_one]; exact (φ.norm_apply_sub_le t₂ t₁).trans hdiff_t)
      have hb : |⟪φ t₂ - φ u₀, T t₁ - T t₂⟫_ℝ| ≤ Y * h ^ 2 :=
        (abs_real_inner_le_norm _ _).trans (by
          have hφ2 : ‖φ t₂ - φ u₀‖ ≤ h := (φ.norm_apply_sub_le u₀ t₂).trans (hsub_u t₂ ht₂)
          have hT12 : ‖T t₁ - T t₂‖ ≤ Y * h :=
            (hT_lip t₁ t₂).trans (mul_le_mul_of_nonneg_left hdiff_t hY_nn)
          calc ‖φ t₂ - φ u₀‖ * ‖T t₁ - T t₂‖ ≤ h * (Y * h) :=
                mul_le_mul hφ2 hT12 (norm_nonneg _) h_nn
            _ = Y * h ^ 2 := by ring)
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    have hterm2 : |⟪(w : EuclideanSpace ℝ (Fin d)), T t₁ - v⟫_ℝ -
        ⟪(w : EuclideanSpace ℝ (Fin d)), T t₂ - v⟫_ℝ| ≤ ‖w‖ * Y * h := by
      rw [← inner_sub_right, show (T t₁ - v) - (T t₂ - v) = T t₁ - T t₂ by module]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hT12 : ‖T t₁ - T t₂‖ ≤ Y * h :=
        (hT_lip t₁ t₂).trans (mul_le_mul_of_nonneg_left hdiff_t hY_nn)
      have hw_norm_eq : ‖(w : EuclideanSpace ℝ (Fin d))‖ = ‖w‖ := rfl
      rw [hw_norm_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hT12 (norm_nonneg _)
    have hsplitN : N₁ - N₂ =
        (⟪φ t₁ - φ u₀, T t₁⟫_ℝ - ⟪φ t₂ - φ u₀, T t₂⟫_ℝ) -
          (⟪(w : EuclideanSpace ℝ (Fin d)), T t₁ - v⟫_ℝ -
            ⟪(w : EuclideanSpace ℝ (Fin d)), T t₂ - v⟫_ℝ) := by
      dsimp only [N₁, N₂]; ring
    rw [hsplitN]; refine (abs_sub _ _).trans ?_; linarith
  have hN₂_le : |N₂| ≤ (1 + ‖w‖ * Y) * h := by
    have ha : |⟪φ t₂ - φ u₀, T t₂⟫_ℝ| ≤ h :=
      (abs_real_inner_le_norm _ _).trans (by
        rw [hT_norm t₂, mul_one]; exact (φ.norm_apply_sub_le u₀ t₂).trans (hsub_u t₂ ht₂))
    have hb : |⟪(w : EuclideanSpace ℝ (Fin d)), T t₂ - v⟫_ℝ| ≤ ‖w‖ * (Y * h) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hTv t₂ ht₂) (norm_nonneg _))
    dsimp only [N₂]; exact (abs_sub _ _).trans (by linarith)
  exact cell_osc_algebra_bound hD h_nn hh_le hY_nn hsmall hw_norm_le (norm_nonneg w)
    hD₁_lb hD₁_78 hD₁_le hD₂_lb hD₂_78 hD₂_le hs_diff hN₁₂ hN₂_le

private theorem normalStrip_cell_volume_le {d : ℕ} (hd : 2 ≤ d)
    (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    {Y : ℝ} (hY_nn : 0 ≤ Y)
    (hY_lip : LipschitzWith (Real.toNNReal Y) (φ.tangentMap hL hH2))
    {D u₀ u₁ : ℝ} (hD : 0 ≤ D)
    (hu : u₀ ≤ u₁) (hh_le : u₁ - u₀ ≤ 1) (hsmall : Y * (u₁ - u₀) ≤ 1 / 2) :
    let h := u₁ - u₀
    let C := 8 * (Y + Y ^ 2 * (D + 2 + 1) + Y ^ 3 * (D + 2 + 1) ^ 2)
    volume (normalStrip φ hL hH2 u₀ u₁ D) ≤
      ENNReal.ofReal (h * unitBallVolume (d - 1) *
        ((D + 2 * h) ^ (d - 1) +
          ((d - 1 : ℝ) / d) * (D + 2 * h) ^ d * Y +
          C * h * (D + 2 * h) ^ (d - 1))) := by
  intro h C
  let v : EuclideanSpace ℝ (Fin d) :=
    φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le u₀)
  have hv_norm : ‖v‖ = 1 := φ.norm_tangentMap hL hH2 _
  have h_nn : 0 ≤ h := sub_nonneg.2 hu
  rcases eq_or_lt_of_le h_nn with hh0 | hh_pos
  · have hsub0 : u₀ = u₁ := by linarith
    subst hsub0
    have hD_sub : normalStrip φ hL hH2 u₀ u₀ D ⊆ {x | ⟪x - φ u₀, v⟫_ℝ = 0} := by
      rintro x ⟨t, ⟨ht1, ht2⟩, htIcc, -, hinn⟩
      have htu : t = u₀ := le_antisymm ht2 ht1
      subst htu
      simpa [v, projIcc_of_mem hL.le htIcc] using hinn
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    have hvol0 : volume (normalStrip φ hL hH2 u₀ u₀ D) = 0 :=
      measure_mono_null hD_sub (volume_hyperplane_eq_zero (φ u₀) hv_ne)
    rw [hvol0]; simp [h]
  · have hu_lt : u₀ < u₁ := sub_pos.1 hh_pos
    let Tadd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ φ u₀ + y
    have hmp_add : MeasurePreserving Tadd volume volume := by
      simpa [Tadd, add_comm] using measurePreserving_add_right volume (φ u₀)
    let S' : Set (EuclideanSpace ℝ (Fin d)) := Tadd ⁻¹' normalStrip φ hL hH2 u₀ u₁ D
    have hS_closed : IsClosed (normalStrip φ hL hH2 u₀ u₁ D) :=
      isClosed_normalStrip φ hL hH2 u₀ u₁ D
    have hS'_meas : MeasurableSet S' :=
      hS_closed.measurableSet.preimage (continuous_const.add continuous_id).measurable
    have hvol_eq : volume (normalStrip φ hL hH2 u₀ u₁ D) = volume S' := by
      rw [← hmp_add.measure_preimage hS_closed.measurableSet.nullMeasurableSet]
    rw [hvol_eq]
    let R : ℝ := D + 2 * h
    have hR_pos : 0 < R := by linarith
    let len : (ℝ ∙ v)ᗮ → ℝ := fun w ↦ (1 + ‖w‖ * Y + C * h) * h
    have hC_nn : 0 ≤ C := by positivity
    obtain ⟨hw_ball, hs_osc⟩ :=
      normalStrip_slice_osc_le φ hL hH2 hY_nn hY_lip hD hu_lt hh_le hsmall
    calc volume S'
      _ ≤ ∫⁻ w in ball (0 : (ℝ ∙ v)ᗮ) R, ENNReal.ofReal (len w) :=
          volume_orthogonal_slice_le v hv_norm hS'_meas hR_pos.le hw_ball hs_osc
      _ = ∫⁻ w in ball (0 : (ℝ ∙ v)ᗮ) R, ENNReal.ofReal ((1 + C * h) * h + ‖w‖ * (Y * h)) := by
          refine setLIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
          dsimp only [len]; ring_nf
      _ = ENNReal.ofReal (unitBallVolume (d - 1) *
            ((1 + C * h) * h * R ^ (d - 1) + ((d - 1 : ℝ) / d) * R ^ d * (Y * h))) :=
          lintegral_radial_weight_ball_eq hd hv_norm hR_pos.le (by positivity) (by positivity)
      _ = ENNReal.ofReal (h * unitBallVolume (d - 1) *
            ((D + 2 * h) ^ (d - 1) +
              ((d - 1 : ℝ) / d) * (D + 2 * h) ^ d * Y +
              C * h * (D + 2 * h) ^ (d - 1))) := by
          congr 1; simp only [R]; ring

/-! ### Global normal-strip volume bound via uniform subdivision -/

private theorem normalStrip_iUnion_uniform_partition {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (t₀ t₁ D : ℝ) (ht : t₀ ≤ t₁) {M : ℕ} (hM : 0 < M) :
    let h := (t₁ - t₀) / M
    let u : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
    normalStrip φ hL hH2 t₀ t₁ D ⊆
      ⋃ k ∈ Finset.range M, normalStrip φ hL hH2 (u k) (u (k + 1)) D := by
  intro h u x hx
  rcases hx with ⟨t, ht_mem, ht_Icc, hnorm, hinn⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.2 ht) hM_pos.le
  rw [mem_iUnion₂]
  rcases eq_or_lt_of_le ht with ht_eq | ht_lt
  · have ht0 : t = t₀ := le_antisymm (ht_eq ▸ ht_mem.2) ht_mem.1
    subst ht0
    refine ⟨0, Finset.mem_range.2 hM, t, ⟨?_, ?_⟩, ht_Icc, hnorm, hinn⟩ <;> simp [u, h, ht_eq]
  · have hh_pos : 0 < h := div_pos (sub_pos.2 ht_lt) hM_pos
    rcases lt_or_eq_of_le ht_mem.2 with ht_strict | ht_end
    · have hk_lt : Nat.floor ((t - t₀) / h) < M := by
        rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 ht_mem.1) hh_pos.le), div_lt_iff₀ hh_pos]
        calc t - t₀ < t₁ - t₀ := sub_lt_sub_right ht_strict t₀
          _ = M * h := by dsimp [h]; field_simp [hM_pos.ne']
      refine ⟨Nat.floor ((t - t₀) / h), Finset.mem_range.2 hk_lt, t, ⟨?_, ?_⟩, ht_Icc, hnorm, hinn⟩
      · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.2 ht_mem.1) hh_pos.le)
        rw [le_div_iff₀ hh_pos] at hfl
        dsimp only [u]; linarith
      · have hlt := Nat.lt_floor_add_one ((t - t₀) / h)
        rw [div_lt_iff₀ hh_pos] at hlt
        dsimp only [u]; push_cast; linarith
    · have huM : u M = t₁ := by dsimp [u, h]; field_simp [hM_pos.ne']; ring
      have huM1 : u (M - 1) ≤ t₁ := by
        dsimp only [u]
        have hM1 : ((M - 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.sub_le M 1
        nlinarith [show (M : ℝ) * h = t₁ - t₀ by dsimp [h]; field_simp [hM_pos.ne']]
      have hsucc : M - 1 + 1 = M := Nat.sub_add_cancel hM
      refine ⟨M - 1, Finset.mem_range.2 (Nat.sub_lt hM zero_lt_one), t,
        ⟨ht_end ▸ huM1, ht_end ▸ by rw [hsucc, huM]⟩, ht_Icc, hnorm, hinn⟩

/-- **Normal-strip Lebesgue volume bound** (repaired Lemma in Corollary 3.4 proof):
For `d ≥ 2`, `φ ∈ H² ∩ 𝒞` with `L(φ) > 0` and `Y`-Lipschitz tangent map `φ'`,
`[t₀, t₁] ⊆ [0, L(φ)]`, and `D ≥ 0`, `volume (normalStrip φ hL hH2 t₀ t₁ D) ≤
ENNReal.ofReal ((t₁ - t₀) * ω_{d-1} * (D^{d-1} + ((d-1)/d) D^d Y))`. -/
theorem volume_normalStrip_le {d : ℕ} (hd : 2 ≤ d)
    (φ : ArcLengthCurve d) (hL : 0 < φ.length) (hH2 : φ.MemH2)
    {Y : ℝ} (hY_nn : 0 ≤ Y)
    (hY_lip : LipschitzWith (Real.toNNReal Y) (φ.tangentMap hL hH2))
    {t₀ t₁ D : ℝ} (_ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t₁) (_ht₁ : t₁ ≤ φ.length) (hD : 0 ≤ D) :
    volume (normalStrip φ hL hH2 t₀ t₁ D) ≤
      ENNReal.ofReal ((t₁ - t₀) * unitBallVolume (d - 1) *
        (D ^ (d - 1) + ((d - 1 : ℝ) / d) * D ^ d * Y)) := by
  let C : ℝ := 8 * (Y + Y ^ 2 * (D + 2 + 1) + Y ^ 3 * (D + 2 + 1) ^ 2)
  let F : ℝ → ℝ := fun h ↦ (t₁ - t₀) * unitBallVolume (d - 1) *
    ((D + 2 * h) ^ (d - 1) + ((d - 1 : ℝ) / d) * (D + 2 * h) ^ d * Y +
      C * h * (D + 2 * h) ^ (d - 1))
  have hF_lim : Tendsto (fun M : ℕ ↦ ENNReal.ofReal (F ((t₁ - t₀) / (M + 1 : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal ((t₁ - t₀) * unitBallVolume (d - 1) *
        (D ^ (d - 1) + ((d - 1 : ℝ) / d) * D ^ d * Y)))) := by
    have hdiv : Tendsto (fun M : ℕ ↦ (t₁ - t₀) / (M + 1 : ℝ)) atTop (𝓝 0) := by
      rw [show (fun M : ℕ ↦ (t₁ - t₀) / (M + 1 : ℝ)) =
          fun M : ℕ ↦ (t₁ - t₀) * ((1 : ℝ) / (M + 1 : ℝ)) from funext fun _ ↦ by ring]
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M + 1 : ℝ)) atTop (𝓝 0))
    have hF_cont : Continuous F := by fun_prop
    have hF0 : F 0 = (t₁ - t₀) * unitBallVolume (d - 1) *
        (D ^ (d - 1) + ((d - 1 : ℝ) / d) * D ^ d * Y) := by
      simp [F]
    rw [← hF0]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hF_cont.tendsto 0).comp hdiv)
  have hbound : ∀ᶠ M : ℕ in atTop,
      volume (normalStrip φ hL hH2 t₀ t₁ D) ≤ ENNReal.ofReal (F ((t₁ - t₀) / (M + 1 : ℝ))) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((t₁ - t₀) * max (2 * Y) 1)
    refine Filter.eventually_atTop.2 ⟨M₀, fun M hM ↦ ?_⟩
    set N : ℕ := M + 1
    have hN_pos : 0 < N := Nat.succ_pos M
    have hN_real : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    have hN_gt : (t₁ - t₀) * max (2 * Y) 1 < N := by
      refine hM₀.trans_le ?_
      exact_mod_cast hM.trans (Nat.le_succ M)
    let h : ℝ := (t₁ - t₀) / N
    have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.2 ht) hN_real.le
    have hh_le : h ≤ 1 := by
      rw [div_le_one hN_real]
      have h1 : (t₁ - t₀) * 1 ≤ (t₁ - t₀) * max (2 * Y) 1 :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.2 ht)
      linarith
    have hsmall : Y * h ≤ 1 / 2 := by
      have h2Y : (t₁ - t₀) * (2 * Y) ≤ (t₁ - t₀) * max (2 * Y) 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 ht)
      have h2 : 2 * Y * (t₁ - t₀) ≤ N := by linarith
      rw [show Y * h = (2 * Y * (t₁ - t₀)) / (2 * N) by dsimp [h]; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    let u : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
    have hcov := normalStrip_iUnion_uniform_partition φ hL hH2 t₀ t₁ D ht hN_pos
    have hcell : ∀ k ∈ Finset.range N, volume (normalStrip φ hL hH2 (u k) (u (k + 1)) D) ≤
        ENNReal.ofReal (h * unitBallVolume (d - 1) *
          ((D + 2 * h) ^ (d - 1) + ((d - 1 : ℝ) / d) * (D + 2 * h) ^ d * Y +
            C * h * (D + 2 * h) ^ (d - 1))) := fun k _ ↦ by
      have hdiff : u (k + 1) - u k = h := by dsimp [u]; push_cast; ring
      have hle_k : u k ≤ u (k + 1) := by linarith
      simpa only [hdiff] using normalStrip_cell_volume_le hd φ hL hH2 hY_nn hY_lip hD hle_k
        (hdiff ▸ hh_le) (hdiff ▸ hsmall)
    calc volume (normalStrip φ hL hH2 t₀ t₁ D)
      _ ≤ volume (⋃ k ∈ Finset.range N, normalStrip φ hL hH2 (u k) (u (k + 1)) D) :=
          measure_mono hcov
      _ ≤ ∑ k ∈ Finset.range N, volume (normalStrip φ hL hH2 (u k) (u (k + 1)) D) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ENNReal.ofReal (h * unitBallVolume (d - 1) *
            ((D + 2 * h) ^ (d - 1) + ((d - 1 : ℝ) / d) * (D + 2 * h) ^ d * Y +
              C * h * (D + 2 * h) ^ (d - 1))) := Finset.sum_le_sum hcell
      _ = ENNReal.ofReal (F ((t₁ - t₀) / (M + 1 : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1
          have hNh : (N : ℝ) * h = t₁ - t₀ := by dsimp [h]; field_simp [hN_real.ne']
          have hMN : ((M : ℝ) + 1) = (N : ℝ) := by dsimp [N]; push_cast; ring
          rw [hMN]
          dsimp only [F, h, C]
          calc (N : ℝ) * (((t₁ - t₀) / N) * unitBallVolume (d - 1) *
                ((D + 2 * ((t₁ - t₀) / N)) ^ (d - 1) +
                  ((d - 1 : ℝ) / d) * (D + 2 * ((t₁ - t₀) / N)) ^ d * Y +
                  C * ((t₁ - t₀) / N) * (D + 2 * ((t₁ - t₀) / N)) ^ (d - 1)))
            _ = ((N : ℝ) * ((t₁ - t₀) / N)) * unitBallVolume (d - 1) *
                ((D + 2 * ((t₁ - t₀) / N)) ^ (d - 1) +
                  ((d - 1 : ℝ) / d) * (D + 2 * ((t₁ - t₀) / N)) ^ d * Y +
                  C * ((t₁ - t₀) / N) * (D + 2 * ((t₁ - t₀) / N)) ^ (d - 1)) := by ring
            _ = (t₁ - t₀) * unitBallVolume (d - 1) *
                ((D + 2 * ((t₁ - t₀) / N)) ^ (d - 1) +
                  ((d - 1 : ℝ) / d) * (D + 2 * ((t₁ - t₀) / N)) ^ d * Y +
                  C * ((t₁ - t₀) / N) * (D + 2 * ((t₁ - t₀) / N)) ^ (d - 1)) := by
                rw [show (N : ℝ) * ((t₁ - t₀) / N) = t₁ - t₀ by exact hNh]
  exact ge_of_tendsto hF_lim hbound

/-! ### Corollary 3.4 (`\label{mass proj}`, `\eqref{est mass proj}`) -/

private theorem measure_le_eLpNorm_rnDeriv_mul_rpow {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : MeasurableSet E) :
    μ E ≤ eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) q volume *
      (volume E) ^ (1 - q⁻¹.toReal) := by
  set f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := μ.rnDeriv volume
  have hf_meas : Measurable f := Measure.measurable_rnDeriv μ volume
  have hf_lt : ∀ᵐ x ∂volume, f x < ⊤ := Measure.rnDeriv_lt_top μ volume
  have hf_real_meas : Measurable (fun x ↦ (f x).toReal) := hf_meas.ennreal_toReal
  have hwith : volume.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ volume hμ
  have hμE : μ E = ∫⁻ x in E, f x ∂volume := by
    rw [← hwith, withDensity_apply f hE]
  have hμE_ind :
      μ E = ∫⁻ x, (f * E.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞))) x ∂volume := by
    rw [hμE, ← lintegral_indicator hE f]
    congr 1; ext x; by_cases hx : x ∈ E <;> simp [hx]
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · have hq0 : (1 - (⊤ : ℝ≥0∞)⁻¹.toReal) = 1 := by simp
    rw [hq0, ENNReal.rpow_one, eLpNorm_exponent_top hf_real_meas.aestronglyMeasurable]
    have hae_le : ∀ᵐ x ∂volume, f x ≤ eLpNormEssSup (fun y ↦ (f y).toReal) volume := by
      have hae1 := ae_le_eLpNormEssSup (μ := volume) (f := fun y ↦ (f y).toReal)
      filter_upwards [hf_lt, hae1] with x hx hle
      have hreal : ‖(f x).toReal‖ₑ = f x := by
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
      rwa [hreal] at hle
    calc μ E = ∫⁻ x in E, f x ∂volume := hμE
      _ ≤ ∫⁻ _ in E, eLpNormEssSup (fun y ↦ (f y).toReal) volume ∂volume :=
          setLIntegral_mono_ae measurable_const.aemeasurable
            (hae_le.mono fun x hx _ ↦ hx)
      _ = eLpNormEssSup (fun y ↦ (f y).toReal) volume * volume E := setLIntegral_const E _
  · rcases eq_or_lt_of_le hq with rfl | hq_gt
    · have h1 : (1 - (1 : ℝ≥0∞)⁻¹.toReal) = 0 := by simp
      rw [h1, ENNReal.rpow_zero, mul_one,
        eLpNorm_one_eq_lintegral_eNorm hf_real_meas.aestronglyMeasurable]
      have hae_eq : (fun x ↦ ‖(f x).toReal‖ₑ) =ᵐ[volume] f :=
        hf_lt.mono fun x hx ↦ by
          dsimp only
          rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
      calc μ E = ∫⁻ x in E, f x ∂volume := hμE
        _ ≤ ∫⁻ x, f x ∂volume := setLIntegral_le_lintegral E f
        _ = ∫⁻ x, ‖(f x).toReal‖ₑ ∂volume := lintegral_congr_ae hae_eq.symm
    · have hq_real_gt : (1 : ℝ) < q.toReal := by
        have h1 : (1 : ℝ≥0∞).toReal < q.toReal :=
          ENNReal.toReal_strict_mono hq_top hq_gt
        simpa using h1
      have hq_ne_zero : q ≠ 0 := (zero_lt_one.trans hq_gt).ne'
      have hconj := Real.HolderConjugate.conjExponent hq_real_gt
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf_meas.aemeasurable
        (Measurable.indicator (measurable_const :
          Measurable fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) hE).aemeasurable
      rw [← hμE_ind] at hhol
      have hLq : (∫⁻ x, f x ^ q.toReal ∂volume) ^ (1 / q.toReal) =
          eLpNorm (fun x ↦ (f x).toReal) q volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne_zero hq_top
          hf_real_meas.aestronglyMeasurable]
        congr 1
        refine lintegral_congr_ae (hf_lt.mono fun x hx ↦ ?_)
        dsimp only
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
      have hconj_pos : 0 < q.toReal.conjExponent :=
        zero_lt_one.trans (Real.HolderConjugate.conjExponent hq_real_gt).symm.lt
      have hLp : (∫⁻ x, (E.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) x) ^
            q.toReal.conjExponent ∂volume) ^ (1 / q.toReal.conjExponent) =
          (volume E) ^ (1 - q⁻¹.toReal) := by
        have hpow_ind : (fun x ↦
              (E.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) x) ^
                q.toReal.conjExponent) =
              E.indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) := by
          ext x; by_cases hx : x ∈ E
          · simp [hx]
          · simp [hx, ENNReal.zero_rpow_of_pos hconj_pos]
        rw [hpow_ind, lintegral_indicator hE, setLIntegral_const, one_mul,
          show (1 : ℝ) / q.toReal.conjExponent = 1 - q⁻¹.toReal by
            have hinv := hconj.inv_add_inv_eq_one
            rw [ENNReal.toReal_inv, one_div]
            linarith]
      rwa [hLq, hLp] at hhol

/-- **Corollary 3.4 (`\label{mass proj}`, `\eqref{est mass proj}`, repaired for general finite
measures and sharp radial exponent)**: Let `d ≥ 2`, `q ∈ [1, ∞]`, `μ ≪ ℒ^d` be a compactly
supported finite measure, `λ, ε > 0`, `p ≥ 1`, `φ` a minimizer of `ℰ_μ^{λ,ε,p}`, and
`[t₀, t₁] ⊆ (0, L(φ))` (`t₀ ≤ t₁`). Then the mass projecting onto `φ([t₀, t₁])` satisfies
`projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) ≤ ‖dμ/dℒ^d‖_{L^q} ((t₁ - t₀) ω_{d-1} (D^{d-1} +
((d-1)/d) D^d Y))^{1 - q⁻¹}`, where `D := 2 diam(supp μ)` and `Y := derivLipschitzBound μ λ ε p`.
(See `Papers/arxiv-2012.14532/README.md` `## Formalization Notes` for the missing factor
`(d - 1)` in the paper's radial integral.) -/
theorem corollary_3_4_projectedMass_Icc_le {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ ≪ volume) (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ < φ.length)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) ≤
      eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) q volume *
        (ENNReal.ofReal ((t₁ - t₀) * unitBallVolume (d - 1) *
          (supportDoubleDiam μ ^ (d - 1) +
            ((d - 1 : ℝ) / d) * supportDoubleDiam μ ^ d * derivLipschitzBound μ lam eps p))) ^
          (1 - q⁻¹.toReal) := by
  have hL : 0 < φ.length := ht₀.trans (ht.trans_lt ht₁)
  obtain ⟨hH2, -, -, -⟩ :=
    minimizer_length_curvature_confinement_bounds hsupp hlam heps hp hmin
  have hY_lip := minimizer_lipschitzWith_tangentMap hsupp hlam heps hp hmin hL hH2
  have hY_nn : 0 ≤ derivLipschitzBound μ lam eps p := by
    rw [derivLipschitzBound_def]; exact Real.sqrt_nonneg _
  have hD_nn : 0 ≤ supportDoubleDiam μ := by
    rw [supportDoubleDiam_def]; positivity
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    normalStrip φ hL hH2 t₀ t₁ (supportDoubleDiam μ)
  have hS_meas : MeasurableSet S := (isClosed_normalStrip φ hL hH2 t₀ t₁ _).measurableSet
  have hproj_sub : ∀ x ∈ μ.support, Metric.nearestPointProj φ.curveImage x ∈ φ '' Icc t₀ t₁ →
      x ∈ S := by
    intro x hxs hx_img
    rcases hx_img with ⟨t, ht_mem, hφt⟩
    have ht_open : t ∈ Ioo 0 φ.length := ⟨ht₀.trans_le ht_mem.1, ht_mem.2.trans_lt ht₁⟩
    have ht_Icc : t ∈ Icc 0 φ.length := Ioo_subset_Icc_self ht_open
    have hinn := nearestPointProj_curveImage_eq_imp_inner_eq_zero φ hL hH2 ht_open hφt.symm
    have hnorm : ‖x - φ t‖ ≤ supportDoubleDiam μ := by
      have hne : (Metric.metricProjSet φ.curveImage x).Nonempty :=
        Metric.metricProjSet_nonempty φ.curveImage_nonempty φ.isCompact_curveImage.isClosed x
      have hmem := Metric.nearestPointProj_mem_metricProjSet hne
      rw [hφt.symm] at hmem
      have hd_eq : dist x (φ t) = infDist x φ.curveImage :=
        (Metric.mem_metricProjSet_iff_dist_eq_infDist.1 hmem).2
      rw [← dist_eq_norm, hd_eq]
      exact infDist_le_supportDoubleDiam_of_mem_support hsupp hlam heps hp hmin hxs
    exact ⟨t, ht_mem, ht_Icc, hnorm, hinn⟩
  have hμ_le : projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) ≤ μ S :=
    projectedMass_le_of_support_subset μ φ.curveImage (φ '' Icc t₀ t₁) S hproj_sub
  have hvol_le : volume S ≤ ENNReal.ofReal ((t₁ - t₀) * unitBallVolume (d - 1) *
      (supportDoubleDiam μ ^ (d - 1) +
        ((d - 1 : ℝ) / d) * supportDoubleDiam μ ^ d * derivLipschitzBound μ lam eps p)) :=
    volume_normalStrip_le hd φ hL hH2 hY_nn hY_lip ht₀.le ht ht₁.le hD_nn
  have hexp_nn : 0 ≤ 1 - q⁻¹.toReal := by
    have hinv_le : q⁻¹.toReal ≤ 1 := by
      have hq_inv : q⁻¹ ≤ 1 := by
        rw [ENNReal.inv_le_one]
        exact hq
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hq_inv)
    linarith
  calc projectedMass μ φ.curveImage (φ '' Icc t₀ t₁)
    _ ≤ μ S := hμ_le
    _ ≤ eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) q volume * (volume S) ^ (1 - q⁻¹.toReal) :=
        measure_le_eLpNorm_rnDeriv_mul_rpow hμ hq hS_meas
    _ ≤ _ := mul_le_mul_right (ENNReal.rpow_le_rpow hvol_le hexp_nn) _

/-- Probability-measure specialization of `corollary_3_4_projectedMass_Icc_le` using
`paperDerivLipschitzBound` (`μ.real univ = 1`). -/
theorem corollary_3_4_projectedMass_Icc_le_of_isProbabilityMeasure {d : ℕ} (hd : 2 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hμ : μ ≪ volume) (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t₀ ≤ t₁) (ht₁ : t₁ < φ.length)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) ≤
      eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) q volume *
        (ENNReal.ofReal ((t₁ - t₀) * unitBallVolume (d - 1) *
          (supportDoubleDiam μ ^ (d - 1) +
            ((d - 1 : ℝ) / d) * supportDoubleDiam μ ^ d *
              paperDerivLipschitzBound μ lam eps p))) ^
          (1 - q⁻¹.toReal) := by
  rw [← derivLipschitzBound_eq_paper_of_isProbabilityMeasure μ lam eps p]
  exact corollary_3_4_projectedMass_Icc_le hd hμ hsupp hlam heps hp hmin ht₀ ht ht₁ hq

end Papers.arxiv_2012_14532


