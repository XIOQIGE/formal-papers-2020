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

public import Papers.arxiv_2012_14532.MassProjection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Thin-Rectangle Counterexample to Corollary 3.4's Radial Exponent

Refutation of the unadjusted `O(D^d)` radial integral bound in Corollary 3.4 (`\label{mass proj}`,
`\eqref{est mass proj}`, lines 2084, 2189) of `arXiv:2012.14532v1`:

- `Papers.«arxiv-2012.14532».thinRectangle_refutes_paper_mass_proj`: Constructs the uniform
  probability measure `μ` on the thin rectangle `[-W/2, W/2] × [-δ, δ] ⊂ ℝ²` with
  `W = 1 / 200000`, `δ = W / 1000`, `λ = W / 20000`, `ε = 1`, `p = 2`, `q = ∞`. For every
  minimizer `φ` of `ℰ_μ^{λ,1,2}`, there exists `[t₀, t₁] ⊆ (0, L(φ))` on which
  `projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) ≥ 1 / 5` whereas the paper's formula
  `‖dμ/dℒ²‖_{L^∞} ((t₁ - t₀) ω₁ (D²/2 + D³ Y / 3))` is strictly smaller (`< 1 / 5`, bounded
  above by `2 / 25` up to lower-order curvature terms, and explicitly verified `< projectedMass`).

## Source correspondence

- `curve-pen-arXiv.tex`, Corollary 3.4 (`\label{mass proj}`, `\eqref{est mass proj}`,
  lines 2074–2095, 2184–2206)
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology

/-! ### Thin-rectangle geometry, competitor curve, and `L^∞` density bound -/

private noncomputable def rectSet (a b δ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc a b ∧ x 1 ∈ Icc (-δ) δ}

private theorem rectSet_eq_preimage (a b δ : ℝ) :
    rectSet a b δ = WithLp.ofLp ⁻¹'
      (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a b else Icc (-δ) δ) := by
  ext x; simp only [rectSet, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  constructor
  · intro ⟨h0, h1⟩ i; fin_cases i <;> simp [h0, h1]
  · intro hx; exact ⟨by simpa using hx 0, by simpa using hx 1⟩

private theorem measurableSet_rectSet (a b δ : ℝ) : MeasurableSet (rectSet a b δ) := by
  rw [rectSet_eq_preimage]
  exact (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).preimage
    (PiLp.continuous_ofLp 2 _).measurable

private theorem volume_rectSet {a b δ : ℝ} (hab : a ≤ b) (_hδ : 0 ≤ δ) :
    volume (rectSet a b δ) = ENNReal.ofReal ((b - a) * (2 * δ)) := by
  let S : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a b else Icc (-δ) δ
  have hS_meas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  rw [rectSet_eq_preimage,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS_meas.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) S = ENNReal.ofReal ((b - a) * (2 * δ))
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.2 hab)]
  congr 1; ring

private theorem isCompact_rectSet (a b δ : ℝ) : IsCompact (rectSet a b δ) := by
  have himg : rectSet a b δ = (WithLp.toLp 2) ''
      (Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a b else Icc (-δ) δ) := by
    ext x; simp only [rectSet, mem_ofPred_eq, mem_image, mem_univ_pi]
    constructor
    · intro ⟨h0, h1⟩
      exact ⟨x.ofLp, fun i ↦ by fin_cases i <;> simp [h0, h1], rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa using hy 0, by simpa using hy 1⟩
  rw [himg]
  exact (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).image
    (PiLp.continuous_toLp 2 _)

private noncomputable def horizSegCurve (W : ℝ) (hW : 0 ≤ W) : ArcLengthCurve 2 where
  domainLen := W
  domainLen_nonneg := hW
  toFun t := WithLp.toLp 2 ![-(W / 2) + (projIcc 0 W hW t : ℝ), 0]
  eq_projIcc t := by
    ext i
    fin_cases i
    · have hidem : (projIcc 0 W hW (projIcc 0 W hW t : ℝ) : ℝ) = (projIcc 0 W hW t : ℝ) :=
        congrArg Subtype.val (projIcc_of_mem hW (projIcc 0 W hW t).2)
      change -(W / 2) + (projIcc 0 W hW t : ℝ) =
        -(W / 2) + (projIcc 0 W hW (projIcc 0 W hW t : ℝ) : ℝ)
      rw [hidem]
    · simp
  lipschitzOn := ⟨1, fun s _ t _ ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : WithLp.toLp 2 ![-(W / 2) + (projIcc 0 W hW s : ℝ), (0 : ℝ)] -
        WithLp.toLp 2 ![-(W / 2) + (projIcc 0 W hW t : ℝ), (0 : ℝ)] =
        WithLp.toLp 2 ![(projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    rw [hsub]
    have hnorm : ‖WithLp.toLp 2 ![(projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ), (0 : ℝ)]‖ =
        |(projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ)| := by
      have hsq : ‖WithLp.toLp 2 ![(projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ), (0 : ℝ)]‖ ^ 2 =
          |(projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ)| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg
        (WithLp.toLp 2 ![(projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ), (0 : ℝ)]),
        abs_nonneg ((projIcc 0 W hW s : ℝ) - (projIcc 0 W hW t : ℝ))]
    rw [hnorm]
    have hproj := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := W) hW).dist_le_mul s t
    simpa [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] using hproj⟩
  unit_speed := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hderiv : HasDerivAt (fun s : ℝ ↦
        WithLp.toLp 2 ![-(W / 2) + (projIcc 0 W hW s : ℝ), (0 : ℝ)])
        (WithLp.toLp 2 ![1, (0 : ℝ)]) t := by
      have hid : HasDerivAt (fun s ↦ -(W / 2) + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (-(W / 2))
      have hev : (fun s : ℝ ↦ WithLp.toLp 2 ![-(W / 2) + (projIcc 0 W hW s : ℝ), (0 : ℝ)]) =ᶠ[𝓝 t]
          fun s : ℝ ↦ WithLp.toLp 2 ![-(W / 2) + s, (0 : ℝ)] := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        simp [projIcc_of_mem hW (Ioo_subset_Icc_self hs)]
      have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 ![-(W / 2) + s, (0 : ℝ)])
          (WithLp.toLp 2 ![1, (0 : ℝ)]) t := by
        have hvec : (fun s : ℝ ↦ (-(W / 2) + s) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
            fun s ↦ WithLp.toLp 2 ![-(W / 2) + s, (0 : ℝ)] := by
          funext s; ext i; fin_cases i <;> simp
        have h1 : (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) =
            WithLp.toLp 2 ![1, (0 : ℝ)] := by
          ext i; fin_cases i <;> simp
        rw [← hvec, ← h1]
        exact hid.smul_const _
      exact hline.congr_of_eventuallyEq hev
    rw [hderiv.deriv]
    have hsq : ‖WithLp.toLp 2 ![1, (0 : ℝ)]‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, (0 : ℝ)])]

private theorem horizSegCurve_energy_le {W δ lam : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    (_hlam : 0 < lam) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict (rectSet (-(W / 2)) (W / 2) δ)
    curvPenalizedEnergy μ lam 1 2 (horizSegCurve W hW.le) ≤
      ((δ ^ 2 + lam * W : ℝ) : EReal) := by
  intro μ
  set γ := horizSegCurve W hW.le
  have hγ_len : γ.length = W := by
    rw [ArcLengthCurve.length_eq_domainLen]; rfl
  have hγ_apply : ∀ t ∈ Icc 0 W, γ t = WithLp.toLp 2 ![-(W / 2) + t, 0] := fun t ht ↦ by
    change WithLp.toLp 2 ![-(W / 2) + (projIcc 0 W hW.le t : ℝ), 0] = _
    simp [projIcc_of_mem hW.le ht]
  have hγ_memH2 : γ.MemH2 := by
    rw [ArcLengthCurve.memH2_def, hγ_len]
    intro _ i
    let f : ℝ → ℝ := fun t ↦ if i = 0 then -(W / 2) + t else 0
    have hcont : ContDiff ℝ 2 f := by
      fin_cases i
      · have hfeq : f = fun t ↦ -(W / 2) + t := funext fun _ ↦ by simp [f]
        rw [hfeq]; exact contDiff_const.add contDiff_id
      · have hfeq : f = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [f]
        rw [hfeq]; exact contDiff_const
    have : IsFiniteMeasure (volume.restrict (Ioo 0 W)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    obtain ⟨w, hw, -, -⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hcont.contDiffOn
      (memLp_of_continuousOn_Icc hcont.continuous.continuousOn 2)
      (memLp_of_continuousOn_Icc (hcont.continuous_deriv (by norm_num)).continuousOn 2)
      (memLp_of_continuousOn_Icc (hcont.continuous_iteratedDeriv 2 le_rfl).continuousOn 2)
    refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ ?_))⟩
    have hgt := hγ_apply t (Ioo_subset_Icc_self ht)
    change f t = (γ t) i
    rw [hgt]
    fin_cases i <;> simp [f]
  have hγ_curv0 : γ.curvatureSqIntegral = 0 := by
    have hae : ∀ᵐ t ∂(volume.restrict (Ioo 0 γ.length)), γ.curvatureVec t = 0 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      rw [hγ_len] at ht
      have hderiv_ev : (fun s ↦ ‖deriv γ s‖⁻¹ • deriv γ s) =ᶠ[𝓝 t]
          fun _ ↦ WithLp.toLp 2 ![1, (0 : ℝ)] := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        have hev_s : (fun r : ℝ ↦ γ r) =ᶠ[𝓝 s] fun r ↦ WithLp.toLp 2 ![-(W / 2) + r, 0] := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hγ_apply r (Ioo_subset_Icc_self hr)
        have hd : deriv γ s = WithLp.toLp 2 ![1, (0 : ℝ)] := by
          rw [hev_s.deriv_eq]
          have hid : HasDerivAt (fun r ↦ -(W / 2) + r) 1 s := by
            simpa using (hasDerivAt_id' s).const_add (-(W / 2))
          have hvec : (fun r : ℝ ↦ (-(W / 2) + r) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
              fun r ↦ WithLp.toLp 2 ![-(W / 2) + r, (0 : ℝ)] := by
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
    have hae0 : (fun t ↦ ‖γ.curvatureVec t‖ ^ 2)
        =ᵐ[volume.restrict (Ioo 0 γ.length)] fun _ ↦ (0 : ℝ) :=
      hae.mono fun t ht ↦ by simp [ht]
    rw [integral_congr_ae hae0, integral_zero]
  have hdist_le : ∀ x ∈ rectSet (-(W / 2)) (W / 2) δ, infDist x γ.curveImage ≤ δ := by
    intro x ⟨hx0, hx1⟩
    let t : ℝ := x 0 + W / 2
    have hx0a : -(W / 2) ≤ x 0 := hx0.1
    have hx0b : x 0 ≤ W / 2 := hx0.2
    have ht_mem : t ∈ Icc 0 γ.length := by
      rw [hγ_len]; constructor <;> dsimp [t] <;> linarith
    have hy_mem : γ t ∈ γ.curveImage := by
      rw [ArcLengthCurve.curveImage_def, ← γ.length_eq_domainLen]
      exact ⟨t, ht_mem, rfl⟩
    have hγt : γ t = WithLp.toLp 2 ![x 0, 0] := by
      rw [hγ_apply t (hγ_len ▸ ht_mem)]
      ext i; fin_cases i <;> simp [t]
    have hle := infDist_le_dist_of_mem (x := x) hy_mem
    rw [hγt, dist_eq_norm] at hle
    have hx_sub : x - WithLp.toLp 2 ![x 0, (0 : ℝ)] = WithLp.toLp 2 ![0, x 1] := by
      ext i; fin_cases i <;> simp
    have hnorm : ‖x - WithLp.toLp 2 ![x 0, (0 : ℝ)]‖ = |x 1| := by
      rw [hx_sub]
      have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), x 1]‖ ^ 2 = |x 1| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), x 1]), abs_nonneg (x 1)]
    rw [hnorm] at hle
    exact hle.trans (abs_le.2 ⟨hx1.1, hx1.2⟩)
  have hprob : μ univ = 1 := by
    rw [show μ univ = ENNReal.ofReal (1 / (2 * W * δ)) * volume (rectSet (-(W / 2)) (W / 2) δ) by
      simp [μ, Measure.restrict_apply MeasurableSet.univ],
      volume_rectSet (by linarith) hδ.le, ← ENNReal.ofReal_mul (by positivity)]
    have hcalc : (1 / (2 * W * δ)) * ((W / 2 - -(W / 2)) * (2 * δ)) = 1 := by
      field_simp [hW.ne', hδ.ne']
      ring
    rw [hcalc, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨hprob⟩
  have hrect_meas : MeasurableSet (rectSet (-(W / 2)) (W / 2) δ) := measurableSet_rectSet _ _ _
  have hμ_supp_ae : ∀ᵐ x ∂μ, x ∈ rectSet (-(W / 2)) (W / 2) δ := by
    rw [ae_iff]
    have h0 : (volume.restrict (rectSet (-(W / 2)) (W / 2) δ))
        (rectSet (-(W / 2)) (W / 2) δ)ᶜ = 0 := by
      rw [Measure.restrict_apply hrect_meas.compl, compl_inter_self, measure_empty]
    change μ (rectSet (-(W / 2)) (W / 2) δ)ᶜ = 0
    simp [μ, h0]
  have hsupp_sub : μ.support ⊆ rectSet (-(W / 2)) (W / 2) δ :=
    Measure.support_subset_of_isClosed (isCompact_rectSet _ _ _).isClosed hμ_supp_ae
  have hsupp_cpt : IsCompact μ.support :=
    (isCompact_rectSet _ _ _).of_isClosed_subset Measure.isClosed_support hsupp_sub
  have hint1 : Integrable (fun x ↦ infDist x γ.curveImage ^ (2 : ℝ)) μ :=
    integrable_infDist_rpow hsupp_cpt (by norm_num) γ.curveImage
  have hint_bdd : ∫ x, infDist x γ.curveImage ^ (2 : ℝ) ∂μ ≤ δ ^ 2 := by
    have hae : ∀ᵐ x ∂μ, infDist x γ.curveImage ^ (2 : ℝ) ≤ δ ^ 2 := by
      filter_upwards [hμ_supp_ae] with x hx
      have h1 : infDist x γ.curveImage ^ (2 : ℝ) ≤ δ ^ (2 : ℝ) :=
        Real.rpow_le_rpow infDist_nonneg (hdist_le x hx) (by norm_num)
      simpa using h1
    calc ∫ x, infDist x γ.curveImage ^ (2 : ℝ) ∂μ
      _ ≤ ∫ _, δ ^ 2 ∂μ := integral_mono_ae hint1 (integrable_const _) hae
      _ = δ ^ 2 := by simp
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hγ_memH2, avgDistCurveEnergy_def, hγ_len, hγ_curv0,
    mul_zero, add_zero, EReal.coe_le_coe_iff]
  linarith

private theorem rect_measure_properties {W δ : ℝ} (hW : 0 < W) (hδ : 0 < δ) :
    let R := rectSet (-(W / 2)) (W / 2) δ
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict R
    μ.support = R ∧ IsProbabilityMeasure μ ∧ μ ≪ volume ∧
      diam μ.support ≤ W + 2 * δ ∧
      eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume ≤
        ENNReal.ofReal (1 / (2 * W * δ)) := by
  intro R μ
  have hR_meas : MeasurableSet R := measurableSet_rectSet _ _ _
  have hR_cpt : IsCompact R := isCompact_rectSet _ _ _
  have hvol_R : volume R = ENNReal.ofReal (2 * W * δ) := by
    simpa [show W / 2 - -(W / 2) = W by ring, show W * (2 * δ) = 2 * W * δ by ring] using
      volume_rectSet (a := -(W / 2)) (b := W / 2) (δ := δ) (by linarith) hδ.le
  have hprob : IsProbabilityMeasure μ := ⟨by
    change ENNReal.ofReal (1 / (2 * W * δ)) * (volume.restrict R) univ = 1
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, hvol_R,
      ← ENNReal.ofReal_mul (by positivity)]
    have h1 : 1 / (2 * W * δ) * (2 * W * δ) = 1 := by field_simp [hW.ne', hδ.ne']
    rw [h1, ENNReal.ofReal_one]⟩
  have hμ_ae : ∀ᵐ x ∂μ, x ∈ R := by
    rw [ae_iff]
    have h0 : (volume.restrict R) Rᶜ = 0 := by
      rw [Measure.restrict_apply hR_meas.compl, compl_inter_self, measure_empty]
    change ENNReal.ofReal (1 / (2 * W * δ)) * (volume.restrict R) Rᶜ = 0
    rw [h0, mul_zero]
  have hsupp_sub : μ.support ⊆ R := Measure.support_subset_of_isClosed hR_cpt.isClosed hμ_ae
  have hsupp_sup : R ⊆ μ.support := by
    intro x hx
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.1 hU
    let ε := min r (min (W / 2) δ)
    have hε : 0 < ε := lt_min hr_pos (lt_min (by positivity) hδ)
    have hεW : ε ≤ W / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
    let a' := if x 0 ≤ 0 then x 0 else x 0 - ε / 2
    let b' := if x 0 ≤ 0 then x 0 + ε / 2 else x 0
    let c' := if x 1 ≤ 0 then x 1 else x 1 - ε / 2
    let d' := if x 1 ≤ 0 then x 1 + ε / 2 else x 1
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {y | y 0 ∈ Icc a' b' ∧ y 1 ∈ Icc c' d'}
    have ha'b' : a' < b' := by
      by_cases hx0 : x 0 ≤ 0 <;> simp only [a', b', hx0, ↓reduceIte] <;> linarith
    have hc'd' : c' < d' := by
      by_cases hx1 : x 1 ≤ 0 <;> simp only [c', d', hx1, ↓reduceIte] <;> linarith
    have hQ_sub_R : Q ⊆ R := fun y hy ↦ by
      have hx0R : x 0 ∈ Icc (-(W / 2)) (W / 2) := hx.1
      have hx1R : x 1 ∈ Icc (-δ) δ := hx.2
      have hy0a : a' ≤ y 0 := hy.1.1
      have hy0b : y 0 ≤ b' := hy.1.2
      have hy1c : c' ≤ y 1 := hy.2.1
      have hy1d : y 1 ≤ d' := hy.2.2
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · by_cases hx0 : x 0 ≤ 0 <;> dsimp only [a'] at hy0a <;> simp only [hx0, ↓reduceIte] at hy0a
        · linarith [hx0R.1]
        · linarith
      · by_cases hx0 : x 0 ≤ 0 <;> dsimp only [b'] at hy0b <;> simp only [hx0, ↓reduceIte] at hy0b
        · linarith
        · linarith [hx0R.2]
      · by_cases hx1 : x 1 ≤ 0 <;> dsimp only [c'] at hy1c <;> simp only [hx1, ↓reduceIte] at hy1c
        · linarith [hx1R.1]
        · linarith
      · by_cases hx1 : x 1 ≤ 0 <;> dsimp only [d'] at hy1d <;> simp only [hx1, ↓reduceIte] at hy1d
        · linarith
        · linarith [hx1R.2]
    have hQ_sub_U : Q ⊆ U := fun y hy ↦ hrU (by
      rw [Metric.mem_ball, dist_eq_norm]
      have hy0a : a' ≤ y 0 := hy.1.1
      have hy0b : y 0 ≤ b' := hy.1.2
      have hy1c : c' ≤ y 1 := hy.2.1
      have hy1d : y 1 ≤ d' := hy.2.2
      have hdx0 : |y 0 - x 0| ≤ ε / 2 := by
        rw [abs_le]
        by_cases hx0 : x 0 ≤ 0
        · dsimp only [a', b'] at hy0a hy0b; simp only [hx0, ↓reduceIte] at hy0a hy0b
          constructor <;> linarith
        · dsimp only [a', b'] at hy0a hy0b; simp only [hx0, ↓reduceIte] at hy0a hy0b
          constructor <;> linarith
      have hdx1 : |y 1 - x 1| ≤ ε / 2 := by
        rw [abs_le]
        by_cases hx1 : x 1 ≤ 0
        · dsimp only [c', d'] at hy1c hy1d; simp only [hx1, ↓reduceIte] at hy1c hy1d
          constructor <;> linarith
        · dsimp only [c', d'] at hy1c hy1d; simp only [hx1, ↓reduceIte] at hy1c hy1d
          constructor <;> linarith
      have hsq : ‖y - x‖ ^ 2 ≤ (ε / 2) ^ 2 + (ε / 2) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hsq0 : (y 0 - x 0) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith [abs_le.1 hdx0]
        have hsq1 : (y 1 - x 1) ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith [abs_le.1 hdx1]
        linarith
      have hr2 : ‖y - x‖ < r := by
        have h1 : ‖y - x‖ ^ 2 < r ^ 2 := by
          have hεr : ε ≤ r := min_le_left _ _
          nlinarith
        nlinarith [norm_nonneg (y - x), hr_pos]
      exact hr2)
    have hQ_meas : MeasurableSet Q := by
      let SQ : Set (Fin 2 → ℝ) :=
        Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a' b' else Icc c' d'
      have hQ_pre : Q = WithLp.ofLp ⁻¹' SQ := by
        ext y; simp only [Q, SQ, mem_ofPred_eq, mem_preimage, mem_univ_pi]
        constructor
        · intro ⟨h0, h1⟩ i; fin_cases i <;> simp [h0, h1]
        · intro hy; exact ⟨by simpa using hy 0, by simpa using hy 1⟩
      rw [hQ_pre]
      exact (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).preimage
        (PiLp.continuous_ofLp 2 _).measurable
    have hQ_vol_pos : 0 < volume Q := by
      let SQ : Set (Fin 2 → ℝ) :=
        Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Icc a' b' else Icc c' d'
      have hQ_pre : Q = WithLp.ofLp ⁻¹' SQ := by
        ext y; simp only [Q, SQ, mem_ofPred_eq, mem_preimage, mem_univ_pi]
        constructor
        · intro ⟨h0, h1⟩ i; fin_cases i <;> simp [h0, h1]
        · intro hy; exact ⟨by simpa using hy 0, by simpa using hy 1⟩
      have hSQ_meas : MeasurableSet SQ :=
        MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
      rw [hQ_pre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hSQ_meas.nullMeasurableSet]
      change 0 < (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) SQ
      rw [Measure.pi_pi, Fin.prod_univ_two]
      simp only [↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (sub_pos.2 ha'b')).ne'
        (ENNReal.ofReal_pos.2 (sub_pos.2 hc'd')).ne'
    have hμQ_pos : 0 < μ Q := by
      change 0 < ENNReal.ofReal (1 / (2 * W * δ)) * (volume.restrict R) Q
      rw [Measure.restrict_apply hQ_meas, inter_eq_self_of_subset_left hQ_sub_R]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hQ_vol_pos.ne'
    exact hμQ_pos.trans_le (measure_mono hQ_sub_U)
  have hsupp_eq : μ.support = R := Subset.antisymm hsupp_sub hsupp_sup
  have hμ_ac : μ ≪ volume :=
    (Measure.absolutelyContinuous_restrict (s := R)).smul_left _
  have hdiam_le : diam μ.support ≤ W + 2 * δ := by
    rw [hsupp_eq]
    refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    rw [dist_eq_norm]
    have h0 : |x 0 - y 0| ≤ W :=
      abs_le.2 ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
    have h1 : |x 1 - y 1| ≤ 2 * δ :=
      abs_le.2 ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
    have hsq : ‖x - y‖ ^ 2 ≤ (|x 0 - y 0| + |x 1 - y 1|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h2ab : 0 ≤ 2 * |x 0 - y 0| * |x 1 - y 1| := by positivity
      linarith only [h2ab,
        show (|x 0 - y 0| + |x 1 - y 1|) ^ 2 =
          (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + 2 * |x 0 - y 0| * |x 1 - y 1| by
          rw [add_sq, sq_abs, sq_abs]; ring]
    have htri : ‖x - y‖ ≤ |x 0 - y 0| + |x 1 - y 1| := by
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
    linarith only [htri, h0, h1]
  have hlp_top :
      eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume ≤
        ENNReal.ofReal (1 / (2 * W * δ)) := by
    have hae_rn : μ.rnDeriv volume =ᵐ[volume]
        ENNReal.ofReal (1 / (2 * W * δ)) • (volume.restrict R).rnDeriv volume := by
      have : IsFiniteMeasure (volume.restrict R) :=
        isFiniteMeasure_restrict.2 (hvol_R ▸ ENNReal.ofReal_lt_top).ne
      exact Measure.rnDeriv_smul_left_of_ne_top (volume.restrict R) volume ENNReal.ofReal_ne_top
    have hae_rest : (volume.restrict R).rnDeriv volume =ᵐ[volume]
        R.indicator ((volume : Measure (EuclideanSpace ℝ (Fin 2))).rnDeriv volume) :=
      Measure.rnDeriv_restrict volume volume hR_meas
    have hae_self : (volume : Measure (EuclideanSpace ℝ (Fin 2))).rnDeriv volume =ᵐ[volume]
        fun _ ↦ 1 :=
      Measure.rnDeriv_self volume
    have hae_le : ∀ᵐ x ∂volume, ‖(μ.rnDeriv volume x).toReal‖ ≤ 1 / (2 * W * δ) := by
      filter_upwards [hae_rn, hae_rest, hae_self] with x h1 h2 h3
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      by_cases hxR : x ∈ R
      · simp only [hxR, indicator_of_mem, h3, mul_one, Real.norm_eq_abs,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / (2 * W * δ)),
          abs_of_pos (by positivity : 0 < 1 / (2 * W * δ))]
        exact le_rfl
      · simp only [hxR, not_false_eq_true, indicator_of_notMem, mul_zero, ENNReal.toReal_zero,
          norm_zero]
        positivity
    rw [eLpNorm_exponent_top
      (Measure.measurable_rnDeriv μ volume).ennreal_toReal.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hae_le
  exact ⟨hsupp_eq, hprob, hμ_ac, hdiam_le, hlp_top⟩

private theorem rect_slice_exists_close {W δ : ℝ} (hW : 0 < W) (hδ : 0 < δ)
    {a b : ℝ} (ha : -(W / 2) ≤ a) (hb : b ≤ W / 2) (hab : b - a = W / 40)
    {φ : ArcLengthCurve 2}
    (hint : let R := rectSet (-(W / 2)) (W / 2) δ
      let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
        ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict R
      ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ ≤ ((1 / 10000 : ℝ) * W ^ 2)) :
    ∃ x ∈ rectSet a b δ, infDist x φ.curveImage ≤ W / 10 := by
  let R := rectSet (-(W / 2)) (W / 2) δ
  let Q := rectSet a b δ
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict R
  have hQ_sub : Q ⊆ R := fun x hx ↦ ⟨⟨ha.trans hx.1.1, hx.1.2.trans hb⟩, hx.2⟩
  have hQ_meas : MeasurableSet Q := measurableSet_rectSet _ _ _
  have hμQ : μ Q = ENNReal.ofReal (1 / 40) := by
    change ENNReal.ofReal (1 / (2 * W * δ)) * (volume.restrict R) Q = ENNReal.ofReal (1 / 40)
    rw [Measure.restrict_apply hQ_meas, inter_eq_self_of_subset_left hQ_sub,
      volume_rectSet (by linarith only [hW, hab]) hδ.le, ← ENNReal.ofReal_mul (by positivity), hab]
    congr 1; field_simp [hW.ne', hδ.ne']
  have hμ_real_Q : μ.real Q = 1 / 40 := by
    rw [measureReal_def, hμQ, ENNReal.toReal_ofReal (by norm_num)]
  obtain ⟨hsupp_eq, hprob, -, -, -⟩ := rect_measure_properties hW hδ
  have hsupp_cpt : IsCompact μ.support := hsupp_eq ▸ isCompact_rectSet _ _ _
  have hint_fn : Integrable (fun x ↦ infDist x φ.curveImage ^ (2 : ℝ)) μ :=
    integrable_infDist_rpow hsupp_cpt (by norm_num) φ.curveImage
  by_contra hfar
  push Not at hfar
  have hlow : (1 / 4000 : ℝ) * W ^ 2 ≤ ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ := by
    have hsub_int :
        ∫ _ in Q, ((W / 10 : ℝ) ^ 2) ∂μ ≤ ∫ x in Q, infDist x φ.curveImage ^ (2 : ℝ) ∂μ :=
      setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ Q)) hint_fn.integrableOn
        hQ_meas fun x hx ↦ by
          have h1 : (W / 10 : ℝ) ^ (2 : ℝ) ≤ infDist x φ.curveImage ^ (2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (hfar x hx).le (by norm_num)
          simpa using h1
    have htot_int : ∫ x in Q, infDist x φ.curveImage ^ (2 : ℝ) ∂μ ≤
        ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ :=
      setIntegral_le_integral hint_fn
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg infDist_nonneg _)
    rw [setIntegral_const, smul_eq_mul, hμ_real_Q] at hsub_int
    have hcalc : (1 / 4000 : ℝ) * W ^ 2 = (1 / 40 : ℝ) * (W / 10) ^ 2 := by ring
    linarith only [hsub_int, htot_int, hcalc]
  have hint' : ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ ≤ (1 / 10000 : ℝ) * W ^ 2 := hint
  have hWsq : (1 / 10000 : ℝ) * W ^ 2 < (1 / 4000 : ℝ) * W ^ 2 := by
    nlinarith [sq_pos_of_pos hW]
  linarith only [hlow, hint', hWsq]

private theorem thinRect_minimizer_bounds (W δ lam : ℝ)
    (hW : W = 1 / 200000) (hδ : δ = W / 1000) (hlam : lam = W / 20000)
    (φ : ArcLengthCurve 2) (hφ_H2 : φ.MemH2)
    (hmin : IsMinOn (curvPenalizedEnergy
      (ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict (rectSet (-(W / 2)) (W / 2) δ))
      lam 1 2) univ φ) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict (rectSet (-(W / 2)) (W / 2) δ)
    ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ ≤ (1 / 10000 : ℝ) * W ^ 2 ∧
      φ.length ≤ 2 * W ∧ φ.curvatureSqIntegral ≤ (1 / 10000 : ℝ) * W ^ 2 := by
  intro μ
  have hW_pos : 0 < W := by norm_num [hW]
  have hδ_pos : 0 < δ := by norm_num [hδ, hW]
  have hlam_pos : 0 < lam := by norm_num [hlam, hW]
  have hcomp_le :=
    (hmin (mem_univ (horizSegCurve W hW_pos.le))).trans
      (horizSegCurve_energy_le hW_pos hδ_pos hlam_pos)
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, avgDistCurveEnergy_def,
    EReal.coe_le_coe_iff] at hcomp_le
  change ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ +
    lam * φ.length + 1 * φ.curvatureSqIntegral ≤ δ ^ 2 + lam * W at hcomp_le
  have hint_nn : 0 ≤ ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg infDist_nonneg _
  have hlen_nn : 0 ≤ lam * φ.length := mul_nonneg hlam_pos.le φ.length_nonneg
  have hcurv_nn : 0 ≤ 1 * φ.curvatureSqIntegral :=
    mul_nonneg zero_le_one φ.curvatureSqIntegral_nonneg
  have hE_num : δ ^ 2 + lam * W < (1 / 10000 : ℝ) * W ^ 2 := by norm_num [hδ, hlam, hW]
  have hint_le : ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂μ ≤ (1 / 10000 : ℝ) * W ^ 2 :=
    le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl hlen_nn) hcurv_nn)
      (hcomp_le.trans hE_num.le)
  have hlam_len_le : lam * φ.length ≤ (1 / 10000 : ℝ) * W ^ 2 :=
    le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hint_nn le_rfl) hcurv_nn)
      (hcomp_le.trans hE_num.le)
  have hlen_le : φ.length ≤ 2 * W := by
    have h2 : (1 / 10000 : ℝ) * W ^ 2 = lam * (2 * W) := by norm_num [hlam, hW]
    exact le_of_mul_le_mul_left (hlam_len_le.trans_eq h2) hlam_pos
  have hcurv_le : φ.curvatureSqIntegral ≤ (1 / 10000 : ℝ) * W ^ 2 := by
    have h1 := le_trans (le_add_of_nonneg_of_le (add_nonneg hint_nn hlen_nn) le_rfl)
      (hcomp_le.trans hE_num.le)
    simpa only [one_mul] using h1
  exact ⟨hint_le, hlen_le, hcurv_le⟩

private theorem thinRect_curve_projectedMass_ge (W δ : ℝ)
    (hW : W = 1 / 200000) (hδ : δ = W / 1000)
    (φ : ArcLengthCurve 2) (hφ_H2 : φ.MemH2)
    (hint_le : ∫ x, infDist x φ.curveImage ^ (2 : ℝ) ∂(ENNReal.ofReal (1 / (2 * W * δ)) •
      volume.restrict (rectSet (-(W / 2)) (W / 2) δ)) ≤ (1 / 10000 : ℝ) * W ^ 2)
    (hlen_le : φ.length ≤ 2 * W)
    (hcurv_le : φ.curvatureSqIntegral ≤ (1 / 10000 : ℝ) * W ^ 2) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict (rectSet (-(W / 2)) (W / 2) δ)
    ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ ≤ t₁ ∧ t₁ < φ.length ∧ t₁ - t₀ ≤ 2 * W ∧
      ENNReal.ofReal (1 / 5) ≤ projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) := by
  intro μ
  have hW_pos : 0 < W := by norm_num [hW]
  have hδ_pos : 0 < δ := by norm_num [hδ, hW]
  obtain ⟨xL, hxL_mem, hxL_dist⟩ :=
    rect_slice_exists_close hW_pos hδ_pos (a := -(W / 2)) (b := -(W / 2) + W / 40)
      le_rfl (by linarith only [hW_pos]) (by ring) hint_le
  obtain ⟨xR, hxR_mem, hxR_dist⟩ :=
    rect_slice_exists_close hW_pos hδ_pos (a := W / 2 - W / 40) (b := W / 2)
      (by linarith only [hW_pos]) le_rfl (by ring) hint_le
  have hex_close : ∀ {x : EuclideanSpace ℝ (Fin 2)}, infDist x φ.curveImage ≤ W / 10 →
      ∃ t ∈ Icc 0 φ.length, |φ t 0 - x 0| ≤ W / 10 := fun {x} hx ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      φ.isCompact_curveImage.exists_infDist_eq_dist φ.curveImage_nonempty x
    rw [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen] at hy_mem
    rcases hy_mem with ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_⟩
    have h0 : |φ t 0 - x 0| ≤ ‖φ t - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (φ t - x) 0
    rw [← dist_eq_norm, dist_comm, ← hy_eq] at h0
    exact h0.trans hx
  obtain ⟨tL, htL, hφL_close⟩ := hex_close hxL_dist
  obtain ⟨tR, htR, hφR_close⟩ := hex_close hxR_dist
  have hφL_up : φ tL 0 ≤ -(3 / 8 : ℝ) * W := by
    have h1 := (abs_le.1 hφL_close).2
    have h2 : xL 0 ≤ -(W / 2) + W / 40 := hxL_mem.1.2
    linarith only [h1, h2, hW_pos]
  have hφR_lo : (3 / 8 : ℝ) * W ≤ φ tR 0 := by
    have h1 := (abs_le.1 hφR_close).1
    have h2 : W / 2 - W / 40 ≤ xR 0 := hxR_mem.1.1
    linarith only [h1, h2, hW_pos]
  have hL : 0 < φ.length := by
    have h0 : (3 / 4 : ℝ) * W ≤ ‖φ tR - φ tL‖ := by
      have hcoord : |φ tR 0 - φ tL 0| ≤ ‖φ tR - φ tL‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (φ tR - φ tL) 0
      exact (by linarith only [hφL_up, hφR_lo] : (3 / 4 : ℝ) * W ≤ φ tR 0 - φ tL 0).trans
        ((le_abs_self _).trans hcoord)
    have h1 := φ.norm_apply_sub_le tL tR
    have h2 : |tR - tL| ≤ φ.length :=
      abs_sub_le_iff.2 ⟨by linarith only [htR.2, htL.1], by linarith only [htL.2, htR.1]⟩
    linarith only [h0, h1, h2, hW_pos]
  have hvel_osc : ∀ s t : ℝ, s ∈ Icc 0 φ.length → t ∈ Icc 0 φ.length →
      ‖derivWithin φ (Icc 0 φ.length) s - derivWithin φ (Icc 0 φ.length) t‖ ≤ 1 / 1000 := by
    intro s t hs ht
    have hsq := φ.norm_derivWithin_sub_sq_le_mul_curvatureSqIntegral hφ_H2 ht hs
    have hst : |s - t| ≤ 2 * W :=
      abs_sub_le_iff.2 ⟨by linarith only [hs.2, ht.1, hlen_le],
        by linarith only [ht.2, hs.1, hlen_le]⟩
    have hprod : |s - t| * φ.curvatureSqIntegral ≤ (1 / 1000 : ℝ) ^ 2 := by
      calc |s - t| * φ.curvatureSqIntegral
        _ ≤ (2 * W) * ((1 / 10000 : ℝ) * W ^ 2) :=
            mul_le_mul hst hcurv_le φ.curvatureSqIntegral_nonneg (by positivity)
        _ ≤ (1 / 1000 : ℝ) ^ 2 := by norm_num [hW]
    have hsqrt := Real.sqrt_le_sqrt (hsq.trans hprod)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt
  let c₀ : ℝ → ℝ := fun t ↦ (φ t) 0
  have hc₀_cont : Continuous c₀ := (PiLp.continuous_apply 2 _ 0).comp φ.continuous
  have hc₀_diff : ∀ {s : ℝ} (hs : s ∈ Ioo 0 φ.length),
      HasDerivAt c₀ ((φ.tangentMap hL hφ_H2 ⟨s, Ioo_subset_Icc_self hs⟩) 0) s := fun {s} hs ↦ by
    have hfun : c₀ = fun t ↦ W1p.intervalRepresentativeL hL
        (Wkp.lowerOrder 1 (φ.wkpCoord hL hφ_H2 0)) (projIcc 0 φ.length hL.le t) :=
      funext (φ.apply_eq_intervalRepresentativeL hL hφ_H2 0)
    rw [hfun, ArcLengthCurve.tangentMap_apply_coord]
    exact Wkp.hasDerivAt_intervalRepresentativeL hL (φ.wkpCoord hL hφ_H2 0) hs
  have htan_apply : ∀ s t : ℝ, (hs : s ∈ Icc 0 φ.length) → (ht : t ∈ Icc 0 φ.length) →
      |(φ.tangentMap hL hφ_H2 ⟨s, hs⟩) 0 - (φ.tangentMap hL hφ_H2 ⟨t, ht⟩) 0| ≤ 1 / 1000 := by
    intro s t hs ht
    have h0 : |(φ.tangentMap hL hφ_H2 ⟨s, hs⟩) 0 - (φ.tangentMap hL hφ_H2 ⟨t, ht⟩) 0| ≤
        ‖φ.tangentMap hL hφ_H2 ⟨s, hs⟩ - φ.tangentMap hL hφ_H2 ⟨t, ht⟩‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (φ.tangentMap hL hφ_H2 ⟨s, hs⟩ - φ.tangentMap hL hφ_H2 ⟨t, ht⟩) 0
    have hosc := hvel_osc s t hs ht
    rw [φ.derivWithin_Icc_of_memH2 hL hφ_H2 hs,
      φ.derivWithin_Icc_of_memH2 hL hφ_H2 ht] at hosc
    exact h0.trans hosc
  have hlt_LR : tL ≠ tR := fun heq ↦ by
    rw [heq] at hφL_up
    linarith only [hφL_up, hφR_lo, hW_pos]
  let a := min tL tR
  let b := max tL tR
  have hab : a < b := min_lt_max.2 hlt_LR
  have ha_Icc : a ∈ Icc 0 φ.length := by
    rcases min_cases tL tR with ⟨ha', _⟩ | ⟨ha', _⟩
    · dsimp only [a]; rw [ha']; exact htL
    · dsimp only [a]; rw [ha']; exact htR
  have hb_Icc : b ∈ Icc 0 φ.length := by
    rcases max_cases tL tR with ⟨hb', _⟩ | ⟨hb', _⟩
    · dsimp only [b]; rw [hb']; exact htL
    · dsimp only [b]; rw [hb']; exact htR
  obtain ⟨u, hu_mem, hu_eq⟩ := exists_hasDerivAt_eq_slope c₀
    (fun s ↦ (φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le s)) 0) hab
    hc₀_cont.continuousOn fun s hs ↦ by
      have hs_Ioo : s ∈ Ioo 0 φ.length :=
        ⟨ha_Icc.1.trans_lt hs.1, lt_of_lt_of_le hs.2 hb_Icc.2⟩
      have hsub : projIcc 0 φ.length hL.le s = ⟨s, Ioo_subset_Icc_self hs_Ioo⟩ :=
        projIcc_of_mem hL.le (Ioo_subset_Icc_self hs_Ioo)
      rw [hsub]
      exact hc₀_diff hs_Ioo
  have hu_Icc : u ∈ Icc 0 φ.length :=
    ⟨ha_Icc.1.trans hu_mem.1.le, hu_mem.2.le.trans hb_Icc.2⟩
  have hu_ge : (3 / 8 : ℝ) ≤ |(φ.tangentMap hL hφ_H2 ⟨u, hu_Icc⟩) 0| := by
    have hproj_u : projIcc 0 φ.length hL.le u = ⟨u, hu_Icc⟩ := projIcc_of_mem hL.le hu_Icc
    rw [hproj_u] at hu_eq
    have hnum : (3 / 4 : ℝ) * W ≤ |c₀ b - c₀ a| := by
      rcases le_total tL tR with hle | hle
      · rw [show a = tL from min_eq_left hle, show b = tR from max_eq_right hle]
        exact (by linarith only [hφL_up, hφR_lo] : (3 / 4 : ℝ) * W ≤ c₀ tR - c₀ tL).trans
          (le_abs_self _)
      · rw [show a = tR from min_eq_right hle, show b = tL from max_eq_left hle]
        exact (by linarith only [hφL_up, hφR_lo] : (3 / 4 : ℝ) * W ≤ -(c₀ tL - c₀ tR)).trans
          (neg_le_abs _)
    have hden : b - a ≤ 2 * W := by linarith only [ha_Icc.1, hb_Icc.2, hlen_le]
    have hden_pos : 0 < b - a := sub_pos.2 hab
    rw [hu_eq, abs_div, abs_of_pos hden_pos, le_div_iff₀ hden_pos]
    have hden_mul : (3 / 8 : ℝ) * (b - a) ≤ (3 / 8 : ℝ) * (2 * W) :=
      mul_le_mul_of_nonneg_left hden (by norm_num)
    have hW_cmp : (3 / 8 : ℝ) * (2 * W) = (3 / 4 : ℝ) * W := by ring
    exact hden_mul.trans (hW_cmp.symm ▸ hnum)
  have hcoord_close : ∀ t ∈ Icc (-(W / 4)) (W / 4),
      ∃ s ∈ Icc 0 φ.length, c₀ s = t := fun t ht ↦ by
    rcases le_total tL tR with hle | hle
    · have ht_mem : t ∈ Icc (c₀ tL) (c₀ tR) :=
        ⟨by change c₀ tL ≤ t; linarith only [hφL_up, ht.1, hW_pos],
         by change t ≤ c₀ tR; linarith only [hφR_lo, ht.2, hW_pos]⟩
      obtain ⟨s, hs, hcs⟩ := intermediate_value_Icc hle hc₀_cont.continuousOn ht_mem
      exact ⟨s, ⟨htL.1.trans hs.1, hs.2.trans htR.2⟩, hcs⟩
    · have ht_mem : t ∈ Icc (c₀ tL) (c₀ tR) :=
        ⟨by change c₀ tL ≤ t; linarith only [hφL_up, ht.1, hW_pos],
         by change t ≤ c₀ tR; linarith only [hφR_lo, ht.2, hW_pos]⟩
      obtain ⟨s, hs, hcs⟩ := intermediate_value_Icc' hle hc₀_cont.continuousOn ht_mem
      exact ⟨s, ⟨htR.1.trans hs.1, hs.2.trans htL.2⟩, hcs⟩
  have hmono_or :
      (∀ s (hs : s ∈ Icc 0 φ.length), (1 / 5 : ℝ) ≤ (φ.tangentMap hL hφ_H2 ⟨s, hs⟩) 0) ∨
      (∀ s (hs : s ∈ Icc 0 φ.length), (φ.tangentMap hL hφ_H2 ⟨s, hs⟩) 0 ≤ -(1 / 5 : ℝ)) := by
    have hdiff_s : ∀ s (hs : s ∈ Icc 0 φ.length),
        |(φ.tangentMap hL hφ_H2 ⟨s, hs⟩) 0 - (φ.tangentMap hL hφ_H2 ⟨u, hu_Icc⟩) 0| ≤
          1 / 1000 := fun s hs ↦ htan_apply s u hs hu_Icc
    rcases le_total 0 ((φ.tangentMap hL hφ_H2 ⟨u, hu_Icc⟩) 0) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hu_ge
      exact Or.inl fun s hs ↦ by linarith only [hu_ge, (abs_le.1 (hdiff_s s hs)).1]
    · rw [abs_of_nonpos hneg] at hu_ge
      exact Or.inr fun s hs ↦ by linarith only [hu_ge, (abs_le.1 (hdiff_s s hs)).2]
  have hc₀_mono_anti :
      StrictMonoOn c₀ (Icc 0 φ.length) ∨ StrictAntiOn c₀ (Icc 0 φ.length) := by
    rcases hmono_or with hpos | hneg
    · left
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 φ.length) hc₀_cont.continuousOn
        (f' := fun s ↦ (φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le s)) 0)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hsub : projIcc 0 φ.length hL.le s = ⟨s, Ioo_subset_Icc_self hs⟩ :=
          projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)
        rw [hsub]
        exact (hc₀_diff hs).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hsI : s ∈ Icc 0 φ.length := Ioo_subset_Icc_self hs
        have hsub : projIcc 0 φ.length hL.le s = ⟨s, hsI⟩ := projIcc_of_mem hL.le hsI
        rw [hsub]
        linarith only [hpos s hsI]
    · right
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 φ.length) hc₀_cont.continuousOn
        (f' := fun s ↦ (φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le s)) 0)
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hsub : projIcc 0 φ.length hL.le s = ⟨s, Ioo_subset_Icc_self hs⟩ :=
          projIcc_of_mem hL.le (Ioo_subset_Icc_self hs)
        rw [hsub]
        exact (hc₀_diff hs).hasDerivWithinAt
      · rw [interior_Icc] at hs
        have hsI : s ∈ Icc 0 φ.length := Ioo_subset_Icc_self hs
        have hsub : projIcc 0 φ.length hL.le s = ⟨s, hsI⟩ := projIcc_of_mem hL.le hsI
        rw [hsub]
        linarith only [hneg s hsI]
  obtain ⟨sL, hsL_mem, hsL_eq⟩ :=
    hcoord_close (-(W / 4)) ⟨by linarith only [hW_pos], by linarith only [hW_pos]⟩
  obtain ⟨sR, hsR_mem, hsR_eq⟩ :=
    hcoord_close (W / 4) ⟨by linarith only [hW_pos], by linarith only [hW_pos]⟩
  let t₀ := min sL sR
  let t₁ := max sL sR
  have hsLR_ne : sL ≠ sR := fun heq ↦ by
    rw [heq, hsR_eq] at hsL_eq
    linarith only [hsL_eq, hW_pos]
  have ht₀₁ : t₀ < t₁ := min_lt_max.2 hsLR_ne
  have hmem_0 : 0 ∈ Icc 0 φ.length := left_mem_Icc.2 hL.le
  have hmem_L : φ.length ∈ Icc 0 φ.length := right_mem_Icc.2 hL.le
  have ht₀_pos : 0 < t₀ := by
    have ht₀_ne : t₀ ≠ 0 := by
      intro ht₀0
      rcases min_cases sL sR with ⟨h0, _⟩ | ⟨h0, _⟩
      · have hsL0 : sL = 0 := h0.symm.trans ht₀0
        rcases hc₀_mono_anti with hm | ha
        · have h_le : c₀ 0 ≤ c₀ tL := hm.monotoneOn hmem_0 htL htL.1
          rw [← hsL0, hsL_eq] at h_le
          linarith only [h_le, hφL_up, hW_pos]
        · have h_le : c₀ tR ≤ c₀ 0 := ha.antitoneOn hmem_0 htR htR.1
          rw [← hsL0, hsL_eq] at h_le
          linarith only [h_le, hφR_lo, hW_pos]
      · have hsR0 : sR = 0 := h0.symm.trans ht₀0
        rcases hc₀_mono_anti with hm | ha
        · have h_le : c₀ 0 ≤ c₀ tL := hm.monotoneOn hmem_0 htL htL.1
          rw [← hsR0, hsR_eq] at h_le
          linarith only [h_le, hφL_up, hW_pos]
        · have h_le : c₀ tR ≤ c₀ 0 := ha.antitoneOn hmem_0 htR htR.1
          rw [← hsR0, hsR_eq] at h_le
          linarith only [h_le, hφR_lo, hW_pos]
    exact lt_of_le_of_ne (le_min hsL_mem.1 hsR_mem.1) ht₀_ne.symm
  have ht₁_lt : t₁ < φ.length := by
    have ht₁_ne : t₁ ≠ φ.length := by
      intro ht₁L
      rcases max_cases sL sR with ⟨h0, _⟩ | ⟨h0, _⟩
      · have hsLL : sL = φ.length := h0.symm.trans ht₁L
        rcases hc₀_mono_anti with hm | ha
        · have h_le : c₀ tR ≤ c₀ φ.length := hm.monotoneOn htR hmem_L htR.2
          rw [← hsLL, hsL_eq] at h_le
          linarith only [h_le, hφR_lo, hW_pos]
        · have h_le : c₀ φ.length ≤ c₀ tL := ha.antitoneOn htL hmem_L htL.2
          rw [← hsLL, hsL_eq] at h_le
          linarith only [h_le, hφL_up, hW_pos]
      · have hsRL : sR = φ.length := h0.symm.trans ht₁L
        rcases hc₀_mono_anti with hm | ha
        · have h_le : c₀ tR ≤ c₀ φ.length := hm.monotoneOn htR hmem_L htR.2
          rw [← hsRL, hsR_eq] at h_le
          linarith only [h_le, hφR_lo, hW_pos]
        · have h_le : c₀ φ.length ≤ c₀ tL := ha.antitoneOn htL hmem_L htL.2
          rw [← hsRL, hsR_eq] at h_le
          linarith only [h_le, hφL_up, hW_pos]
    exact lt_of_le_of_ne (max_le hsL_mem.2 hsR_mem.2) ht₁_ne
  have hc₀_in_Icc : ∀ s ∈ Icc 0 φ.length, c₀ s ∈ Icc (-(W / 4)) (W / 4) → s ∈ Icc t₀ t₁ := by
    intro s hs hcs
    rcases hc₀_mono_anti with hm | ha
    · have hst : sL ≤ sR := by
        by_contra hlt; push Not at hlt
        have := hm hsR_mem hsL_mem hlt
        rw [hsR_eq, hsL_eq] at this; linarith only [this, hW_pos]
      rw [show t₀ = sL from min_eq_left hst, show t₁ = sR from max_eq_right hst]
      constructor
      · by_contra hlt; push Not at hlt
        have := hm hs hsL_mem hlt
        rw [hsL_eq] at this; linarith only [this, hcs.1]
      · by_contra hlt; push Not at hlt
        have := hm hsR_mem hs hlt
        rw [hsR_eq] at this; linarith only [this, hcs.2]
    · have hst : sR ≤ sL := by
        by_contra hlt; push Not at hlt
        have := ha hsL_mem hsR_mem hlt
        rw [hsR_eq, hsL_eq] at this; linarith only [this, hW_pos]
      rw [show t₀ = sR from min_eq_right hst, show t₁ = sL from max_eq_left hst]
      constructor
      · by_contra hlt; push Not at hlt
        have := ha hs hsR_mem hlt
        rw [hsR_eq] at this; linarith only [this, hcs.2]
      · by_contra hlt; push Not at hlt
        have := ha hsL_mem hs hlt
        rw [hsL_eq] at this; linarith only [this, hcs.1]
  let M : Set (EuclideanSpace ℝ (Fin 2)) := rectSet (-(W / 10)) (W / 10) δ
  have hM_sub_R : M ⊆ rectSet (-(W / 2)) (W / 2) δ := fun x hx ↦
    ⟨⟨by linarith only [hx.1.1, hW_pos], by linarith only [hx.1.2, hW_pos]⟩, hx.2⟩
  have hM_proj : M ⊆ Metric.nearestPointProj φ.curveImage ⁻¹' (φ '' Icc t₀ t₁) := by
    intro x hx
    rw [mem_preimage]
    let a' := max (-(W / 2)) (x 0 - W / 80)
    let b' := a' + W / 40
    have ha' : -(W / 2) ≤ a' := le_max_left _ _
    have hb' : b' ≤ W / 2 := by
      dsimp only [b', a']
      rcases max_cases (-(W / 2)) (x 0 - W / 80) with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax]; linarith only [hW_pos]
      · rw [hmax]; linarith only [hx.1.2, hW_pos]
    obtain ⟨z, hz_mem, hz_dist⟩ :=
      rect_slice_exists_close hW_pos hδ_pos ha' hb' (by ring) hint_le
    have hdx0 : |x 0 - z 0| ≤ W / 80 := by
      have hz0a : a' ≤ z 0 := hz_mem.1.1
      have hz0b : z 0 ≤ b' := hz_mem.1.2
      have hxb_lo : x 0 - W / 80 ≤ z 0 := (le_max_right _ _).trans hz0a
      have hdx_lo : -(W / 80) ≤ x 0 - z 0 := by
        have hz0b' : z 0 ≤ max (-(W / 2)) (x 0 - W / 80) + W / 40 := hz0b
        have hle : -(W / 2) ≤ x 0 - W / 80 := by linarith only [hx.1.1, hW_pos]
        rw [max_eq_right hle] at hz0b'
        linarith only [hz0b']
      exact abs_le.2 ⟨hdx_lo, by linarith only [hxb_lo]⟩
    have hdx1 : |x 1 - z 1| ≤ 2 * δ :=
      abs_le.2 ⟨by linarith only [hx.2.1, hz_mem.2.2], by linarith only [hx.2.2, hz_mem.2.1]⟩
    have hxz_sq : ‖x - z‖ ^ 2 ≤ (|x 0 - z 0| + |x 1 - z 1|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h2ab : 0 ≤ 2 * |x 0 - z 0| * |x 1 - z 1| := by positivity
      linarith only [h2ab,
        show (|x 0 - z 0| + |x 1 - z 1|) ^ 2 =
          (x 0 - z 0) ^ 2 + (x 1 - z 1) ^ 2 + 2 * |x 0 - z 0| * |x 1 - z 1| by
          rw [add_sq, sq_abs, sq_abs]; ring]
    have hxz_norm : dist x z ≤ W / 80 + 2 * δ := by
      rw [dist_eq_norm]
      have h1 : ‖x - z‖ ≤ |x 0 - z 0| + |x 1 - z 1| := by
        have hs := Real.sqrt_le_sqrt hxz_sq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hs
      linarith only [h1, hdx0, hdx1]
    have hinf_x : infDist x φ.curveImage ≤ W / 80 + 2 * δ + W / 10 := by
      calc infDist x φ.curveImage
        _ ≤ infDist z φ.curveImage + dist x z := infDist_le_infDist_add_dist
        _ ≤ W / 10 + (W / 80 + 2 * δ) := add_le_add hz_dist hxz_norm
        _ = W / 80 + 2 * δ + W / 10 := by ring
    have hne : (Metric.metricProjSet φ.curveImage x).Nonempty :=
      Metric.metricProjSet_nonempty φ.curveImage_nonempty φ.isCompact_curveImage.isClosed x
    have hproj_mem := Metric.nearestPointProj_mem_metricProjSet hne
    have hproj_in_img : Metric.nearestPointProj φ.curveImage x ∈ φ.curveImage :=
      (Metric.mem_metricProjSet_iff.1 hproj_mem).1
    have hproj_dist : dist x (Metric.nearestPointProj φ.curveImage x) = infDist x φ.curveImage :=
      (Metric.mem_metricProjSet_iff_dist_eq_infDist.1 hproj_mem).2
    have hproj_ex : ∃ s ∈ Icc 0 φ.length, φ s = Metric.nearestPointProj φ.curveImage x := by
      let p := Metric.nearestPointProj φ.curveImage x
      have h : p ∈ φ.curveImage := hproj_in_img
      rwa [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen] at h
    rcases hproj_ex with ⟨s, hs, hφs⟩
    have hdiff0 : |φ s 0 - x 0| ≤ ‖φ s - x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (φ s - x) 0
    have hdist_sx : ‖φ s - x‖ = infDist x φ.curveImage := by
      rw [← dist_eq_norm, dist_comm, hφs, hproj_dist]
    have hdiff_s0 : |c₀ s - x 0| ≤ W / 80 + 2 * δ + W / 10 :=
      hdiff0.trans (hdist_sx.le.trans hinf_x)
    have hs_c0 : c₀ s ∈ Icc (-(W / 4)) (W / 4) := by
      have hδW : 2 * δ ≤ W / 100 := by norm_num [hδ, hW]
      have h1 := (abs_le.1 hdiff_s0).1
      have h2 := (abs_le.1 hdiff_s0).2
      have hx0_lo : -(W / 10) ≤ x 0 := hx.1.1
      have hx0_hi : x 0 ≤ W / 10 := hx.1.2
      exact ⟨by linarith only [h1, hx0_lo, hδW, hW_pos],
        by linarith only [h2, hx0_hi, hδW, hW_pos]⟩
    exact ⟨s, hc₀_in_Icc s hs hs_c0, hφs⟩
  have hLHS : ENNReal.ofReal (1 / 5) ≤ projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) := by
    have hμM : μ M = ENNReal.ofReal (1 / 5) := by
      change ENNReal.ofReal (1 / (2 * W * δ)) *
        (volume.restrict (rectSet (-(W / 2)) (W / 2) δ)) M = ENNReal.ofReal (1 / 5)
      rw [Measure.restrict_apply (measurableSet_rectSet _ _ _),
        inter_eq_self_of_subset_left hM_sub_R,
        volume_rectSet (by linarith only [hW_pos]) hδ_pos.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp [hW_pos.ne', hδ_pos.ne']; norm_num
    rw [projectedMass_def, ← hμM]
    exact measure_mono hM_proj
  have hlen_t01 : t₁ - t₀ ≤ 2 * W :=
    by linarith only [ht₀_pos.le, ht₁_lt.le, hlen_le]
  exact ⟨t₀, t₁, ht₀_pos, ht₀₁.le, ht₁_lt, hlen_t01, hLHS⟩

private theorem thinRect_paper_rhs_lt (W δ lam : ℝ)
    (hW : W = 1 / 200000) (hδ : δ = W / 1000) (hlam : lam = W / 20000)
    (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (hdiam_le : diam μ.support ≤ W + 2 * δ)
    (hlp_top : eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume ≤
      ENNReal.ofReal (1 / (2 * W * δ)))
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) (hlen_t01 : t₁ - t₀ ≤ 2 * W) :
    eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume *
      ENNReal.ofReal ((t₁ - t₀) * unitBallVolume 1 *
        (supportDoubleDiam μ ^ 2 / 2 +
          supportDoubleDiam μ ^ 3 / 3 * paperDerivLipschitzBound μ lam 1 2)) <
      ENNReal.ofReal (1 / 5) := by
  have hdiam_bound : supportDoubleDiam μ ≤ 2 * (W + 2 * δ) := by
    rw [supportDoubleDiam_def]; linarith only [hdiam_le]
  have hD_nn : 0 ≤ supportDoubleDiam μ := by rw [supportDoubleDiam_def]; positivity
  have hY_bound : paperDerivLipschitzBound μ lam 1 2 ≤ 1 := by
    rw [paperDerivLipschitzBound_def]
    refine Real.sqrt_le_one.2 ?_
    have h2 : supportDoubleDiam μ ≤ 1 / 1000 := by
      have : 2 * (W + 2 * δ) ≤ 1 / 1000 := by norm_num [hδ, hW]
      linarith only [hdiam_bound, this]
    have hrpow : supportDoubleDiam μ ^ ((2 : ℝ) - 1) = supportDoubleDiam μ := by norm_num
    rw [hrpow]
    have hlam_le : lam ≤ 1 / 1000 := by norm_num [hlam, hW]
    linarith only [h2, hlam_le]
  have hY_nn : 0 ≤ paperDerivLipschitzBound μ lam 1 2 := by
    rw [paperDerivLipschitzBound_def]; exact Real.sqrt_nonneg _
  have hpoly :
      (t₁ - t₀) * unitBallVolume 1 *
        (supportDoubleDiam μ ^ 2 / 2 +
          supportDoubleDiam μ ^ 3 / 3 * paperDerivLipschitzBound μ lam 1 2) ≤
        (2 * W) * 2 * ((2 * (W + 2 * δ)) ^ 2 / 2 + (2 * (W + 2 * δ)) ^ 3 / 3 * 1) := by
    rw [unitBallVolume_one]
    have hb : 0 ≤ supportDoubleDiam μ ^ 2 / 2 +
        supportDoubleDiam μ ^ 3 / 3 * paperDerivLipschitzBound μ lam 1 2 := by positivity
    have hsq : supportDoubleDiam μ ^ 2 ≤ (2 * (W + 2 * δ)) ^ 2 :=
      pow_le_pow_left₀ hD_nn hdiam_bound 2
    have hcu : supportDoubleDiam μ ^ 3 ≤ (2 * (W + 2 * δ)) ^ 3 :=
      pow_le_pow_left₀ hD_nn hdiam_bound 3
    have hterm2_nn : 0 ≤ (2 * (W + 2 * δ)) ^ 3 / 3 := by norm_num [hδ, hW]
    have hterm2 : supportDoubleDiam μ ^ 3 / 3 * paperDerivLipschitzBound μ lam 1 2 ≤
        (2 * (W + 2 * δ)) ^ 3 / 3 * 1 :=
      mul_le_mul (div_le_div_of_nonneg_right hcu (by norm_num)) hY_bound hY_nn hterm2_nn
    have h01 : 0 ≤ t₁ - t₀ := sub_nonneg.2 ht₀₁
    have hrhs_mul_nn : 0 ≤ (2 * W) * 2 := by norm_num [hW]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hlen_t01 (by norm_num))
      (add_le_add (div_le_div_of_nonneg_right hsq (by norm_num)) hterm2) hb hrhs_mul_nn
  have hval :
      (1 / (2 * W * δ)) *
        ((2 * W) * 2 * ((2 * (W + 2 * δ)) ^ 2 / 2 + (2 * (W + 2 * δ)) ^ 3 / 3 * 1)) < 1 / 5 := by
    norm_num [hδ, hW]
  have h_nn : 0 ≤ 1 / (2 * W * δ) := by norm_num [hδ, hW]
  calc eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume *
        ENNReal.ofReal ((t₁ - t₀) * unitBallVolume 1 *
          (supportDoubleDiam μ ^ 2 / 2 +
            supportDoubleDiam μ ^ 3 / 3 * paperDerivLipschitzBound μ lam 1 2))
    _ ≤ ENNReal.ofReal (1 / (2 * W * δ)) *
          ENNReal.ofReal ((2 * W) * 2 *
            ((2 * (W + 2 * δ)) ^ 2 / 2 + (2 * (W + 2 * δ)) ^ 3 / 3 * 1)) :=
        mul_le_mul' hlp_top (ENNReal.ofReal_le_ofReal hpoly)
    _ = ENNReal.ofReal ((1 / (2 * W * δ)) * ((2 * W) * 2 *
          ((2 * (W + 2 * δ)) ^ 2 / 2 + (2 * (W + 2 * δ)) ^ 3 / 3 * 1))) :=
        (ENNReal.ofReal_mul h_nn).symm
    _ < ENNReal.ofReal (1 / 5) := ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 hval

/-- **Counterexample to the unadjusted `O(D^d)` exponent in Corollary 3.4** (`\label{mass proj}`,
`\eqref{est mass proj}`, lines 2084, 2189): For `d = 2`, `q = ∞`, `p = 2`, `ε = 1`,
`W = 1 / 200000`, `δ = W / 1000`, `λ = W / 20000`, and the uniform probability measure `μ` on the
thin rectangle `[-W/2, W/2] × [-δ, δ] ⊂ ℝ²`, every minimizer `φ` of `ℰ_μ^{λ,1,2}` admits
`[t₀, t₁] ⊆ (0, L(φ))` for which the projected mass strictly exceeds the paper's unadjusted formula
`‖dμ/dℒ²‖_{L^∞} * ((t₁ - t₀) * ω₁ * (D²/2 + D³ * Y / 3))`. -/
theorem thinRectangle_refutes_paper_mass_proj :
    let W : ℝ := 1 / 200000
    let δ : ℝ := W / 1000
    let lam : ℝ := W / 20000
    let R : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Icc (-(W / 2)) (W / 2) ∧ x 1 ∈ Icc (-δ) δ}
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict R
    IsProbabilityMeasure μ ∧ μ ≪ volume ∧ IsCompact μ.support ∧
      ∃ φ : ArcLengthCurve 2, IsMinOn (curvPenalizedEnergy μ lam 1 2) univ φ ∧
        ∃ t₀ t₁ : ℝ, 0 < t₀ ∧ t₀ ≤ t₁ ∧ t₁ < φ.length ∧
          eLpNorm (fun x ↦ (μ.rnDeriv volume x).toReal) ⊤ volume *
            ENNReal.ofReal ((t₁ - t₀) * unitBallVolume 1 *
              (supportDoubleDiam μ ^ 2 / 2 +
                supportDoubleDiam μ ^ 3 / 3 * paperDerivLipschitzBound μ lam 1 2)) <
            projectedMass μ φ.curveImage (φ '' Icc t₀ t₁) := by
  dsimp only
  let W : ℝ := 1 / 200000
  let δ : ℝ := W / 1000
  let lam : ℝ := W / 20000
  let R : Set (EuclideanSpace ℝ (Fin 2)) := rectSet (-(W / 2)) (W / 2) δ
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / (2 * W * δ)) • volume.restrict R
  have hW_pos : 0 < W := by norm_num [W]
  have hδ_pos : 0 < δ := by norm_num [δ, W]
  have hlam_pos : 0 < lam := by norm_num [lam, W]
  obtain ⟨hsupp_eq, hprob, hμ_ac, hdiam_le, hlp_top⟩ := rect_measure_properties hW_pos hδ_pos
  have hsupp_cpt : IsCompact μ.support := hsupp_eq ▸ isCompact_rectSet _ _ _
  obtain ⟨φ, hφ_H2, hmin⟩ :=
    exists_isMinOn_curvPenalizedEnergy hsupp_cpt hlam_pos zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨hint_le, hlen_le, hcurv_le⟩ :=
    thinRect_minimizer_bounds W δ lam rfl rfl rfl φ hφ_H2 hmin
  obtain ⟨t₀, t₁, ht₀_pos, ht₀₁, ht₁_lt, hlen_t01, hLHS⟩ :=
    thinRect_curve_projectedMass_ge W δ rfl rfl φ hφ_H2 hint_le hlen_le hcurv_le
  have hRHS_bound :=
    thinRect_paper_rhs_lt W δ lam rfl rfl rfl μ hdiam_le hlp_top ht₀₁ hlen_t01
  exact ⟨hprob, hμ_ac, hsupp_cpt, φ, hmin, t₀, t₁, ht₀_pos, ht₀₁, ht₁_lt,
    hRHS_bound.trans_le hLHS⟩

end Papers.arxiv_2012_14532




