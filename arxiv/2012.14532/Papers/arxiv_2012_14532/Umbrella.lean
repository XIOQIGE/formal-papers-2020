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

public import Papers.arxiv_2012_14532.Basic
public import Papers.arxiv_2012_14532.CurvatureEnergy
public import Papers.arxiv_2012_14532.CurvatureODE
public import Papers.arxiv_2012_14532.CurvatureSemicontinuity
public import Papers.arxiv_2012_14532.CurveReparam
public import Papers.arxiv_2012_14532.Defs
public import Papers.arxiv_2012_14532.ExistenceMinimizers
public import Papers.arxiv_2012_14532.GammaStability
public import Papers.arxiv_2012_14532.HalfHolderRegularity
public import Papers.arxiv_2012_14532.HomothetyScaling
public import Papers.arxiv_2012_14532.LipschitzCounterexample
public import Papers.arxiv_2012_14532.LipschitzRegularity
public import Papers.arxiv_2012_14532.MassProjection
public import Papers.arxiv_2012_14532.MassProjectionCounterexample
public import Papers.arxiv_2012_14532.RidgeProjection
public import Papers.arxiv_2012_14532.SmoothDensity
public import Papers.arxiv_2012_14532.VelocityCompactness
public import Papers.arxiv_2012_14532.WeakCurvatureConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Formalization of `arXiv:2012.14532v1`

Formalization in Lean 4 of Xinyang Lu and Dejan Slepčev,
*Average-distance problem with curvature penalization for data parameterization: regularity of
minimizers* (`arXiv:2012.14532v1`, `curve-pen-arXiv.tex`,
lines 1–2899), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module structure

- `Defs.lean`: Problem 1.1 (`IsAdmissibleContinuum`, `setAvgDistEnergy`), `ConstSpeedCurve` (`𝒞*`),
  `ArcLengthCurve` (`𝒞`), constant-speed reparameterization `toConstSpeed` (`Φ`), `reverse`, and
  `restrictSubinterval`.
- `Basic.lean`: Orientation-invariant pseudometric `m` on `𝒞`, `preferredOrientation`, Problem 1.2
  (`avgDistCurveEnergy`), Hausdorff distance continuity, Theorem 1.4 constants, power and
  chord-angle inequalities, and `projectedMass` (Definition 3.2).
- `CurvatureEnergy.lean`: `MemH2`, `curvatureVec`, `curvatureSqIntegral`, Problem 1.3
  (`curvPenalizedEnergy`), `C¹` Sobolev embedding, Cauchy–Schwarz tangent inequality, and
  `\eqref{note}`.
- `CurveReparam.lean`: Orientation-reversal invariance, inverse arc-length map `toArcLength`, and
  continuous velocity map `constSpeedVelMap`.
- `SmoothDensity.lean`: `H²` density in `𝒞` (`d ≥ 2`), Lemma 2.6 (`\label{gamma}`), and corner /
  1D sharpness witnesses.
- `VelocityCompactness.lean`: Velocity BV compactness (Lemma 2.1 / `\label{conv}`) and the
  shrinking-arc counterexample (`L(γ_n) → 0`).
- `CurvatureSemicontinuity.lean`: Length continuity (Lemma 2.2 / `\label{length C0}`) and lower
  semicontinuity of squared curvature and `ℰ_μ^{λ,ε,p}`.
- `WeakCurvatureConvergence.lean`: Weak-* / weak `L²` curvature convergence when `L(γ) > 0`.
- `ExistenceMinimizers.lean`: Sublevel compactness (Lemma 2.3 / `\label{C closed}`) with `μ = 0`
  counterexample, existence of minimizers (Theorem 2.4 / `\label{ext}`), and a priori bounds
  (Lemma 2.5 / `\label{comp}`) with finite-measure counterexample.
- `GammaStability.lean`: Slepčev non-`C¹` minimizer (Lemma 2.7 / `\label{non reg}`), measure
  stability `Γ`-convergence (Lemma 2.8), and escaping-mass counterexample.
- `CurvatureODE.lean`: Appendix §4 first variations, vector Euler–Lagrange equation, planar
  Frenet–Serret / Euler elastica ODE, and sign counterexamples.
- `HalfHolderRegularity.lean`: `C^{1,1/2}` regularity (Lemma 3.1 / `\label{half}`) and
  finite-measure counterexample.
- `LipschitzRegularity.lean`: Piecewise homothety competitor and `C^{1,1}` regularity
  (Theorem 1.4 / `\label{1-1}`).
- `HomothetyScaling.lean`: Homothety scaling covariance `\eqref{scale}` and Dirac counterexample.
- `RidgeProjection.lean`: Ridge Lebesgue-nullity via Rademacher and Corollary 3.3
  (`\label{points 0}`).
- `MassProjection.lean`: Tubular normal-strip volume bound and Corollary 3.4 (`\label{mass proj}`).
- `MassProjectionCounterexample.lean`: Thin-rectangle counterexample refuting the unadjusted
  `O(D^d)` exponent in Corollary 3.4.

## Standing-hypothesis non-vacuity

- `Papers.«arxiv-2012.14532».nonvacuity_standing_hypotheses`: instantiates the full standing
  hypotheses of the paper (`d = 2`, `μ` the uniform probability measure on the rectangle
  `[-1/2, 1/2] × [-1/16, 1/16]`, `λ = 1/128`, `ε = 1`, `p = 2`, `q = ∞`) and jointly obtains an
  `H²` minimizer `φ` of positive length satisfying Theorem 2.4, Lemma 2.5, Lemma 3.1, Theorem 1.4,
  Corollary 3.3, and Corollary 3.4.
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Real InnerProductSpace Topology

private noncomputable def horizSegUnit : ArcLengthCurve 2 where
  domainLen := 1
  domainLen_nonneg := zero_le_one
  toFun t := WithLp.toLp 2 ![-(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one t : ℝ), 0]
  eq_projIcc t := by
    ext i; fin_cases i
    · have hidem : (projIcc 0 1 zero_le_one (projIcc 0 1 zero_le_one t : ℝ) : ℝ) =
          (projIcc 0 1 zero_le_one t : ℝ) :=
        congrArg Subtype.val (projIcc_of_mem zero_le_one (projIcc 0 1 zero_le_one t).2)
      change -(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one t : ℝ) =
        -(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one (projIcc 0 1 zero_le_one t : ℝ) : ℝ)
      rw [hidem]
    · simp
  lipschitzOn := ⟨1, fun s _ t _ ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub :
        WithLp.toLp 2 ![-(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one s : ℝ), (0 : ℝ)] -
          WithLp.toLp 2 ![-(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one t : ℝ), (0 : ℝ)] =
          WithLp.toLp 2 ![(projIcc 0 1 zero_le_one s : ℝ) -
            (projIcc 0 1 zero_le_one t : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    rw [hsub]
    have hnorm :
        ‖WithLp.toLp 2 ![(projIcc 0 1 zero_le_one s : ℝ) -
            (projIcc 0 1 zero_le_one t : ℝ), (0 : ℝ)]‖ =
          |(projIcc 0 1 zero_le_one s : ℝ) - (projIcc 0 1 zero_le_one t : ℝ)| := by
      have hsq :
          ‖WithLp.toLp 2 ![(projIcc 0 1 zero_le_one s : ℝ) -
              (projIcc 0 1 zero_le_one t : ℝ), (0 : ℝ)]‖ ^ 2 =
            |(projIcc 0 1 zero_le_one s : ℝ) - (projIcc 0 1 zero_le_one t : ℝ)| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(projIcc 0 1 zero_le_one s : ℝ) -
        (projIcc 0 1 zero_le_one t : ℝ), (0 : ℝ)]),
        abs_nonneg ((projIcc 0 1 zero_le_one s : ℝ) - (projIcc 0 1 zero_le_one t : ℝ))]
    rw [hnorm]
    have hproj := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul s t
    simpa [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using hproj⟩
  unit_speed := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hev :
        (fun s : ℝ ↦
          WithLp.toLp 2 ![-(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one s : ℝ), (0 : ℝ)]) =ᶠ[𝓝 t]
          fun s : ℝ ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) + s, (0 : ℝ)] := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      simp [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
    have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) + s, (0 : ℝ)])
        (WithLp.toLp 2 ![1, (0 : ℝ)]) t := by
      have hid : HasDerivAt (fun s ↦ -(1 / 2 : ℝ) + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (-(1 / 2 : ℝ))
      have hvec : (fun s : ℝ ↦ (-(1 / 2 : ℝ) + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
          fun s ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) + s, (0 : ℝ)] := by
        funext s; ext i; fin_cases i <;> simp
      have h1 : (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
          WithLp.toLp 2 ![1, (0 : ℝ)] := by ext i; fin_cases i <;> simp
      rw [← hvec, ← h1]; exact hid.smul_const _
    rw [(hline.congr_of_eventuallyEq hev).deriv]
    have hsq : ‖WithLp.toLp 2 ![1, (0 : ℝ)]‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, (0 : ℝ)])]

private theorem horizSegUnit_length : horizSegUnit.length = 1 := by
  rw [ArcLengthCurve.length_eq_domainLen]; rfl

private theorem horizSegUnit_apply_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    horizSegUnit t = WithLp.toLp 2 ![-(1 / 2 : ℝ) + t, 0] := by
  change WithLp.toLp 2 ![-(1 / 2 : ℝ) + (projIcc 0 1 zero_le_one t : ℝ), 0] = _
  simp [projIcc_of_mem zero_le_one ht]

private theorem horizSegUnit_memH2 : horizSegUnit.MemH2 := by
  rw [ArcLengthCurve.memH2_def, horizSegUnit_length]
  intro _ i
  let f : ℝ → ℝ := fun t ↦ if i = 0 then -(1 / 2 : ℝ) + t else 0
  have hcont : ContDiff ℝ 2 f := by
    fin_cases i
    · have hfeq : f = fun t ↦ -(1 / 2 : ℝ) + t := funext fun _ ↦ by simp [f]
      rw [hfeq]; exact contDiff_const.add contDiff_id
    · have hfeq : f = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [f]
      rw [hfeq]; exact contDiff_const
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  obtain ⟨w, hw, -, -⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcont.contDiffOn
    (memLp_of_continuousOn_Icc hcont.continuous.continuousOn 2)
    (memLp_of_continuousOn_Icc (hcont.continuous_deriv (by norm_num)).continuousOn 2)
    (memLp_of_continuousOn_Icc (hcont.continuous_iteratedDeriv 2 le_rfl).continuousOn 2)
  refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun t ht ↦ ?_))⟩
  change f t = (horizSegUnit t) i
  rw [horizSegUnit_apply_of_mem (Ioo_subset_Icc_self ht)]
  fin_cases i <;> simp [f]

private theorem horizSegUnit_curvatureSqIntegral : horizSegUnit.curvatureSqIntegral = 0 := by
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 horizSegUnit.length)),
      horizSegUnit.curvatureVec t = 0 := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    rw [horizSegUnit_length] at ht
    have hderiv_ev : (fun s ↦ ‖deriv horizSegUnit s‖⁻¹ • deriv horizSegUnit s) =ᶠ[𝓝 t]
        fun _ ↦ WithLp.toLp 2 ![1, (0 : ℝ)] := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hev_s : (fun r : ℝ ↦ horizSegUnit r) =ᶠ[𝓝 s]
          fun r ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) + r, 0] := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact horizSegUnit_apply_of_mem (Ioo_subset_Icc_self hr)
      have hd : deriv horizSegUnit s = WithLp.toLp 2 ![1, (0 : ℝ)] := by
        rw [hev_s.deriv_eq]
        have hid : HasDerivAt (fun r ↦ -(1 / 2 : ℝ) + r) 1 s := by
          simpa using (hasDerivAt_id' s).const_add (-(1 / 2 : ℝ))
        have hvec : (fun r : ℝ ↦ (-(1 / 2 : ℝ) + r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
            fun r ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) + r, (0 : ℝ)] := by
          funext r; ext j; fin_cases j <;> simp
        have h1 : (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
            WithLp.toLp 2 ![1, (0 : ℝ)] := by ext j; fin_cases j <;> simp
        rw [← hvec, ← h1] at *; exact (hid.smul_const _).deriv
      have hnorm1 : ‖WithLp.toLp 2 ![1, (0 : ℝ)]‖ = 1 := by
        have hsq : ‖WithLp.toLp 2 ![1, (0 : ℝ)]‖ ^ 2 = 1 ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![1, (0 : ℝ)])]
      rw [hd, hnorm1, inv_one, one_smul]
    rw [ArcLengthCurve.curvatureVec_def, hderiv_ev.deriv_eq, deriv_const']
  rw [ArcLengthCurve.curvatureSqIntegral_def]
  have hae0 : (fun t ↦ ‖horizSegUnit.curvatureVec t‖ ^ 2)
      =ᵐ[volume.restrict (Ioo 0 horizSegUnit.length)] fun _ ↦ (0 : ℝ) :=
    hae.mono fun t ht ↦ by simp [ht]
  rw [integral_congr_ae hae0, integral_zero]

/-- **Standing-hypothesis non-vacuity theorem**: The uniform probability measure `μ` on
`[-1/2, 1/2] × [-1/16, 1/16] ⊂ ℝ²` with parameters `λ = 1 / 128`, `ε = 1`, `p = 2`, `q = ∞`
satisfies every standing hypothesis of the paper (`IsProbabilityMeasure μ`, `μ ≪ volume`, compact
support) and admits an `H²` minimizer `φ` of `ℰ_μ^{λ,ε,p}` of positive length `0 < φ.length`
simultaneously fulfilling Theorem 2.4, Lemma 2.5, Lemma 3.1, Theorem 1.4, Corollary 3.3, and
Corollary 3.4 (for any nontrivial interior subinterval `[t₀, t₁] ⊂ (0, L(φ))`). -/
theorem nonvacuity_standing_hypotheses :
    let R : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ x 1 ∈ Icc (-(1 / 16 : ℝ)) (1 / 16)}
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal 8 • volume.restrict R
    IsProbabilityMeasure μ ∧ μ ≪ volume ∧ IsCompact μ.support ∧
      ∃ φ : ArcLengthCurve 2, 0 < φ.length ∧ φ.MemH2 ∧
        IsMinOn (curvPenalizedEnergy μ (1 / 128) 1 2) univ φ ∧
        φ.length ≤ diam μ.support ^ (2 : ℝ) / (1 / 128) ∧
        φ.curvatureSqIntegral ≤ diam μ.support ^ (2 : ℝ) / 1 ∧
        (∀ t₀ ∈ Icc 0 φ.length, ∀ t₁ ∈ Icc 0 φ.length,
          ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
            paperDerivLipschitzBound μ (1 / 128) 1 2 * |t₁ - t₀|) ∧
        (∀ t ∈ Ioo 0 φ.length, projectedMass μ φ.curveImage {φ t} = 0) ∧
        (∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ ≤ t₁ → t₁ < φ.length →
          projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) ≤
            eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume *
              (ENNReal.ofReal ((t₁ - t₀) * unitBallVolume 1 *
                (supportDoubleDiam μ ^ 1 +
                  ((1 : ℝ) / 2) * supportDoubleDiam μ ^ 2 *
                    paperDerivLipschitzBound μ (1 / 128) 1 2))) ^
                (1 - (⊤ : ℝ≥0∞)⁻¹.toReal)) := by
  dsimp only
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ x 1 ∈ Icc (-(1 / 16 : ℝ)) (1 / 16)}
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal 8 • volume.restrict R
  have hR_eq : R = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun i : Fin 2 ↦
        if i = 0 then Icc (-(1 / 2 : ℝ)) (1 / 2) else Icc (-(1 / 16 : ℝ)) (1 / 16)) := by
    ext x; simp only [R, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    constructor
    · intro ⟨h0, h1⟩ i
      fin_cases i
      · simpa using h0
      · simpa using h1
    · intro hx; exact ⟨by simpa using hx 0, by simpa using hx 1⟩
  have hR_meas : MeasurableSet R := by
    rw [hR_eq]
    exact (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).preimage
      (PiLp.continuous_ofLp 2 _).measurable
  have hR_cpt : IsCompact R := by
    have himg : R = (WithLp.toLp 2) ''
        (Set.univ.pi fun i : Fin 2 ↦
          if i = 0 then Icc (-(1 / 2 : ℝ)) (1 / 2) else Icc (-(1 / 16 : ℝ)) (1 / 16)) := by
      ext x; simp only [R, mem_ofPred_eq, mem_image, mem_univ_pi]
      constructor
      · intro ⟨h0, h1⟩
        refine ⟨x.ofLp, fun i ↦ ?_, rfl⟩
        fin_cases i
        · simpa using h0
        · simpa using h1
      · rintro ⟨y, hy, rfl⟩; exact ⟨by simpa using hy 0, by simpa using hy 1⟩
    rw [himg]
    exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).image
      (PiLp.continuous_toLp 2 _)
  have hvol_R : volume R = ENNReal.ofReal (1 / 8) := by
    let S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
      if i = 0 then Icc (-(1 / 2 : ℝ)) (1 / 2) else Icc (-(1 / 16 : ℝ)) (1 / 16)
    have hS : MeasurableSet S :=
      MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
    rw [hR_eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) S = ENNReal.ofReal (1 / 8)
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc]
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1; norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by
    change ENNReal.ofReal 8 * (volume.restrict R) univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol_R,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num⟩
  have hμ_ac : μ ≪ volume := (Measure.absolutelyContinuous_restrict (s := R)).smul_left _
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ R := by
    rw [ae_iff]
    have h0 : (volume.restrict R) Rᶜ = 0 := by
      rw [Measure.restrict_apply hR_meas.compl, compl_inter_self, measure_empty]
    change ENNReal.ofReal 8 * (volume.restrict R) Rᶜ = 0
    rw [h0, mul_zero]
  have hsupp_sub : μ.support ⊆ R := Measure.support_subset_of_isClosed hR_cpt.isClosed hμ_ae
  have hsupp_cpt : IsCompact μ.support :=
    hR_cpt.of_isClosed_subset Measure.isClosed_support hsupp_sub
  obtain ⟨φ, hφ_H2, hmin⟩ :=
    exists_isMinOn_curvPenalizedEnergy (μ := μ) hsupp_cpt (by norm_num : (0 : ℝ) < 1 / 128)
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  have hlen_pos : 0 < φ.length := by
    by_contra hle
    have hlen0 : φ.length = 0 := le_antisymm (not_lt.1 hle) φ.length_nonneg
    have himg : φ.curveImage = {φ 0} := by
      rw [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen, hlen0, Icc_self, image_singleton]
    have hlow_pt : ∀ c : EuclideanSpace ℝ (Fin 2),
        (1 / 64 : ℝ) ≤ ∫ x, infDist x ({c} : Set _) ^ (2 : ℝ) ∂μ := fun c ↦ by
      let Q : Set (EuclideanSpace ℝ (Fin 2)) := if 0 ≤ c 0 then
        {x | x 0 ∈ Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)) ∧ x 1 ∈ Icc (-(1 / 16 : ℝ)) (1 / 16)} else
        {x | x 0 ∈ Icc (1 / 4 : ℝ) (1 / 2 : ℝ) ∧ x 1 ∈ Icc (-(1 / 16 : ℝ)) (1 / 16)}
      have hQ_sub : Q ⊆ R := fun x hx ↦ by
        by_cases hc : 0 ≤ c 0 <;> simp only [Q, hc, ↓reduceIte] at hx
        · exact ⟨⟨hx.1.1, hx.1.2.trans (by norm_num)⟩, hx.2⟩
        · exact ⟨⟨(by norm_num : -(1 / 2 : ℝ) ≤ 1 / 4).trans hx.1.1, hx.1.2⟩, hx.2⟩
      have hQ_meas : MeasurableSet Q := by
        let S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
          if i = 0 then (if 0 ≤ c 0 then Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)) else Icc (1 / 4) (1 / 2))
          else Icc (-(1 / 16 : ℝ)) (1 / 16)
        have hQ_pre : Q = WithLp.ofLp ⁻¹' S := by
          ext x; by_cases hc : 0 ≤ c 0 <;> simp only [Q, S, hc, ↓reduceIte, mem_ofPred_eq,
            mem_preimage, mem_univ_pi]
          · constructor
            · intro ⟨h0, h1⟩ i
              fin_cases i
              · simpa using h0
              · simpa using h1
            · intro hx; exact ⟨by simpa using hx 0, by simpa using hx 1⟩
          · constructor
            · intro ⟨h0, h1⟩ i
              fin_cases i
              · simpa using h0
              · simpa using h1
            · intro hx; exact ⟨by simpa using hx 0, by simpa using hx 1⟩
        rw [hQ_pre]
        exact (MeasurableSet.univ_pi fun i ↦
          by fin_cases i <;> split_ifs <;> exact measurableSet_Icc).preimage
          (PiLp.continuous_ofLp 2 _).measurable
      have hvol_Q : volume Q = ENNReal.ofReal (1 / 32) := by
        let S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
          if i = 0 then (if 0 ≤ c 0 then Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)) else Icc (1 / 4) (1 / 2))
          else Icc (-(1 / 16 : ℝ)) (1 / 16)
        have hQ_pre : Q = WithLp.ofLp ⁻¹' S := by
          ext x; by_cases hc : 0 ≤ c 0 <;> simp only [Q, S, hc, ↓reduceIte, mem_ofPred_eq,
            mem_preimage, mem_univ_pi]
          · constructor
            · intro ⟨h0, h1⟩ i
              fin_cases i
              · simpa using h0
              · simpa using h1
            · intro hx; exact ⟨by simpa using hx 0, by simpa using hx 1⟩
          · constructor
            · intro ⟨h0, h1⟩ i
              fin_cases i
              · simpa using h0
              · simpa using h1
            · intro hx; exact ⟨by simpa using hx 0, by simpa using hx 1⟩
        have hS_meas : MeasurableSet S :=
          MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> split_ifs <;> exact measurableSet_Icc
        rw [hQ_pre,
          (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS_meas.nullMeasurableSet]
        change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) S = ENNReal.ofReal (1 / 32)
        rw [Measure.pi_pi, Fin.prod_univ_two]
        by_cases hc : 0 ≤ c 0
        · simp only [hc, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc]
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; norm_num
        · simp only [hc, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc]
          rw [← ENNReal.ofReal_mul (by norm_num)]
          congr 1; norm_num
      have hμQ : μ.real Q = 1 / 4 := by
        rw [measureReal_def, show μ Q = ENNReal.ofReal 8 * (volume.restrict R) Q from rfl,
          Measure.restrict_apply hQ_meas, inter_eq_self_of_subset_left hQ_sub, hvol_Q,
          ← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
        norm_num
      have hint : Integrable (fun x ↦ infDist x ({c} : Set _) ^ (2 : ℝ)) μ :=
        integrable_infDist_rpow hsupp_cpt (by norm_num) {c}
      have hset : ∫ _ in Q, ((1 / 4 : ℝ) ^ 2) ∂μ ≤
          ∫ x in Q, infDist x ({c} : Set _) ^ (2 : ℝ) ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Q)) hint.integrableOn
          hQ_meas fun x hx ↦ by
            have hdist : (1 / 4 : ℝ) ≤ infDist x ({c} : Set _) := by
              rw [infDist_singleton, dist_eq_norm]
              have h0 : (1 / 4 : ℝ) ≤ |x 0 - c 0| := by
                by_cases hc : 0 ≤ c 0 <;> simp only [Q, hc, ↓reduceIte] at hx
                · exact (by linarith [hx.1.2] : (1 / 4 : ℝ) ≤ -(x 0 - c 0)).trans (neg_le_abs _)
                · exact (by linarith [hx.1.1, not_le.1 hc] : (1 / 4 : ℝ) ≤ x 0 - c 0).trans
                    (le_abs_self _)
              exact h0.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 0)
            have hrp : (1 / 4 : ℝ) ^ (2 : ℝ) ≤ infDist x ({c} : Set _) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) hdist (by norm_num)
            simpa using hrp
      have htot : ∫ x in Q, infDist x ({c} : Set _) ^ (2 : ℝ) ∂μ ≤
          ∫ x, infDist x ({c} : Set _) ^ (2 : ℝ) ∂μ :=
        setIntegral_le_integral hint
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg infDist_nonneg _)
      rw [setIntegral_const, smul_eq_mul, hμQ] at hset
      linarith
    let ψ : ArcLengthCurve 2 := horizSegUnit
    have hψ_len : ψ.length = 1 := horizSegUnit_length
    have hψ_memH2 : ψ.MemH2 := horizSegUnit_memH2
    have hψ_curv : ψ.curvatureSqIntegral = 0 := horizSegUnit_curvatureSqIntegral
    have hψ_dist : ∀ x ∈ R, infDist x ψ.curveImage ≤ 1 / 16 := fun x ⟨hx0, hx1⟩ ↦ by
      let t : ℝ := x 0 + 1 / 2
      have hx0a : -(1 / 2 : ℝ) ≤ x 0 := hx0.1
      have hx0b : x 0 ≤ 1 / 2 := hx0.2
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
      have hy_mem : ψ t ∈ ψ.curveImage := by
        rw [ArcLengthCurve.curveImage_def, ← ψ.length_eq_domainLen, hψ_len]
        exact ⟨t, ht_mem, rfl⟩
      have hψt : ψ t = WithLp.toLp 2 ![x 0, 0] := by
        rw [horizSegUnit_apply_of_mem ht_mem]
        ext i; fin_cases i <;> simp [t]
      have hnorm : ‖x - ψ t‖ = |x 1| := by
        rw [hψt, show x - WithLp.toLp 2 ![x 0, (0 : ℝ)] = WithLp.toLp 2 ![0, x 1] by
          ext i; fin_cases i <;> simp]
        have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), x 1]‖ ^ 2 = |x 1| ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), x 1]), abs_nonneg (x 1)]
      calc infDist x ψ.curveImage
        _ ≤ dist x (ψ t) := infDist_le_dist_of_mem hy_mem
        _ = |x 1| := by rw [dist_eq_norm, hnorm]
        _ ≤ 1 / 16 := abs_le.2 ⟨hx1.1, hx1.2⟩
    have hint_ψ : ∫ x, infDist x ψ.curveImage ^ (2 : ℝ) ∂μ ≤ (1 / 256 : ℝ) := by
      have hint1 : Integrable (fun x ↦ infDist x ψ.curveImage ^ (2 : ℝ)) μ :=
        integrable_infDist_rpow hsupp_cpt (by norm_num) ψ.curveImage
      have hae : ∀ᵐ x ∂μ, infDist x ψ.curveImage ^ (2 : ℝ) ≤ (1 / 256 : ℝ) := by
        filter_upwards [hμ_ae] with x hx
        have h1 : infDist x ψ.curveImage ^ (2 : ℝ) ≤ (1 / 16 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow infDist_nonneg (hψ_dist x hx) (by norm_num)
        simpa using h1.trans_eq (by norm_num)
      calc ∫ x, infDist x ψ.curveImage ^ (2 : ℝ) ∂μ
        _ ≤ ∫ _, (1 / 256 : ℝ) ∂μ := integral_mono_ae hint1 (integrable_const _) hae
        _ = 1 / 256 := by simp
    have hcomp : curvPenalizedEnergy μ (1 / 128) 1 2 φ ≤
        curvPenalizedEnergy μ (1 / 128) 1 2 ψ := hmin (mem_univ ψ)
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2,
      curvPenalizedEnergy_of_memH2 _ _ _ _ hψ_memH2, avgDistCurveEnergy_def,
      avgDistCurveEnergy_def, himg, hψ_len, hψ_curv, EReal.coe_le_coe_iff] at hcomp
    have hlow := hlow_pt (φ 0)
    have hlen_nn : 0 ≤ (1 / 128 : ℝ) * φ.length := by positivity
    have hcurv_nn : 0 ≤ 1 * φ.curvatureSqIntegral :=
      mul_nonneg zero_le_one φ.curvatureSqIntegral_nonneg
    linarith
  obtain ⟨-, hlen_le, hcurv_le, -⟩ :=
    paper_minimizer_bounds_of_isProbabilityMeasure hsupp_cpt (by norm_num : (0 : ℝ) < 1 / 128)
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) hmin
  refine ⟨hprob, hμ_ac, hsupp_cpt, φ, hlen_pos, hφ_H2, hmin, hlen_le, hcurv_le,
    fun t₀ ht₀ t₁ ht₁ ↦ paper_minimizer_deriv_lipschitz_of_isProbabilityMeasure hsupp_cpt
      (by norm_num : (0 : ℝ) < 1 / 128) zero_lt_one (by norm_num) hmin ht₀ ht₁,
    fun t ht ↦ corollary_3_3_projectedMass_singleton_eq_zero hμ_ac hsupp_cpt
      (by norm_num : (0 : ℝ) < 1 / 128) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) hmin ht,
    fun t₀ t₁ ht₀ ht₀₁ ht₁ ↦ ?_⟩
  have hcol := corollary_3_4_projectedMass_Icc_le_of_isProbabilityMeasure (d := 2) le_rfl hμ_ac
    hsupp_cpt (by norm_num : (0 : ℝ) < 1 / 128) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) hmin
    ht₀ ht₀₁ ht₁ le_top
  rw [show ((2 : ℕ) - 1 : ℕ) = 1 from rfl, show ((2 : ℕ) : ℝ) = 2 from rfl] at hcol
  rw [show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num] at hcol
  exact hcol

end Papers.arxiv_2012_14532
