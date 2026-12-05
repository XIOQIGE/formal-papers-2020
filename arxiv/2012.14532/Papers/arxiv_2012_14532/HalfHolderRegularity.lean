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

public import Papers.arxiv_2012_14532.ExistenceMinimizers
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# `C^{1,1/2}` Regularity of Minimizers (Lemma 3.1)

Initial Sobolev-based `C^{1,1/2}` Hölder regularity of minimizers from Section 3.1 of
`arXiv:2012.14532v1`:

1. **Lemma 3.1 (`\label{half}`)**: Any minimizer `φ` of `ℰ_μ^{λ,ε,p}` (`λ, ε > 0`, `p ≥ 1`) for a
   compactly supported finite measure `μ` satisfies
   `‖φ'(t₁) - φ'(t₀)‖ ≤ √(((diam supp μ)^p μ(ℝ^d) / ε) |t₁ - t₀|)` on `[0, L(φ)]`
   (`minimizer_half_holder`, `paper_minimizer_half_holder_of_isProbabilityMeasure`).
2. **Finite-measure counterexample**: On `ℝ²` with `R = 10⁻³`, `M₀ = 10¹²`, and
   `μ = (M₀ / 4) • (δ_{(R,0)} + δ_{(0,R)} + δ_{(-R,0)} + δ_{(0,-R)})`, every minimizer of
   `ℰ_μ^{1,1,2}` violates the unadjusted bound `‖φ'(t₁) - φ'(t₀)‖ ≤ √((diam supp μ)^2 |t₁ - t₀|)`
   (`fourPointCircle_refutes_unadjusted_half_holder`), under standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2012.14532».minimizer_half_holder`: repaired Lemma 3.1 (`\label{half}`) for
  general compactly supported finite measures.
- `Papers.«arxiv-2012.14532».paper_minimizer_half_holder_of_isProbabilityMeasure`: specialization
  to probability measures matching the paper's exact formula.
- `Papers.«arxiv-2012.14532».fourPointCircle_refutes_unadjusted_half_holder`: counterexample
  showing the necessity of the total-mass factor `μ(ℝ^d)`.

## Source correspondence

- `curve-pen-arXiv.tex`, Lemma 3.1 (`\label{half}`, lines 1514–1566)

## Formalization notes

- Lemma 3.1 (`\label{half}`, line 1518) omits the total-mass factor `μ(ℝ^d)` in the `C^{1,1/2}`
  constant for general non-probability finite measures (witnessed by
  `fourPointCircle_refutes_unadjusted_half_holder`).
  See `Papers/arxiv-2012.14532/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology ContDiff

/-! ### Private Euclidean circle helpers -/

private theorem hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s]) (WithLp.toLp 2 ![d₀, d₁]) t := by
  have hfun : (fun s ↦ f₀ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      f₁ s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
      fun s ↦ WithLp.toLp 2 ![f₀ s, f₁ s] := by funext s; ext i; fin_cases i <;> simp
  have hv : d₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      d₁ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = WithLp.toLp 2 ![d₀, d₁] := by
    ext i; fin_cases i <;> simp
  rw [← hfun, ← hv]; exact (h₀.smul_const _).add (h₁.smul_const _)

private theorem norm_fin2_eq {x y r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖WithLp.toLp 2 ![x, y]‖ = r := by
  have hsq : ‖WithLp.toLp 2 ![x, y]‖ ^ 2 = r ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simpa [Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![x, y])]

private noncomputable def circleRaw (R s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![R * Real.cos (s / R), R * Real.sin (s / R)]

private theorem hasDerivAt_circleRaw {R : ℝ} (hR : 0 < R) (s : ℝ) :
    HasDerivAt (circleRaw R) (WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)]) s :=
  hasDerivAt_fin2
    ((((hasDerivAt_id' s).div_const R).cos.const_mul R).congr_deriv (by field_simp [hR.ne']))
    ((((hasDerivAt_id' s).div_const R).sin.const_mul R).congr_deriv (by field_simp [hR.ne']))

private theorem norm_deriv_circleRaw {R : ℝ} (hR : 0 < R) (s : ℝ) :
    ‖deriv (circleRaw R) s‖ = 1 := by
  rw [(hasDerivAt_circleRaw hR s).deriv]
  exact norm_fin2_eq zero_le_one (by simpa [sq] using Real.sin_sq_add_cos_sq (s / R))

private noncomputable def circleCurve (R : ℝ) (hR : 0 < R) : ArcLengthCurve 2 where
  domainLen := 2 * Real.pi * R
  domainLen_nonneg := by positivity
  toFun t := circleRaw R (projIcc 0 (2 * Real.pi * R) (by positivity) t)
  eq_projIcc t := by
    congr 1; exact (projIcc_of_mem (by positivity)
      (projIcc 0 (2 * Real.pi * R) (by positivity) t).2).symm |> Subtype.ext_iff.1
  lipschitzOn := by
    have hlip : LipschitzWith 1 (circleRaw R) :=
      lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_circleRaw hR s).differentiableAt)
        fun s ↦ by
          change (‖deriv (circleRaw R) s‖₊ : ℝ) ≤ (1 : ℝ≥0)
          rw [coe_nnNorm, norm_deriv_circleRaw hR s]; rfl
    refine ⟨1, fun s hs t ht ↦ ?_⟩
    simp only [projIcc_of_mem (by positivity) hs, projIcc_of_mem (by positivity) ht]
    exact hlip s t
  unit_speed := by
    rw [ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun t ht ↦ ?_
    have heq : (fun r ↦ circleRaw R (projIcc 0 (2 * Real.pi * R) (by positivity) r)) =ᶠ[𝓝 t]
        circleRaw R := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
      rw [projIcc_of_mem (by positivity) (Ioo_subset_Icc_self hr)]
    rw [heq.deriv_eq, norm_deriv_circleRaw hR t]

private theorem circleCurve_length (R : ℝ) (hR : 0 < R) :
    (circleCurve R hR).length = 2 * Real.pi * R := by
  rw [ArcLengthCurve.length_eq_domainLen]; rfl

private theorem circleCurve_apply_of_mem (R : ℝ) (hR : 0 < R)
    {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi * R)) :
    circleCurve R hR t = circleRaw R t := by
  change circleRaw R (projIcc 0 (2 * Real.pi * R) (by positivity) t) = circleRaw R t
  rw [projIcc_of_mem (by positivity) ht]

private theorem memH2_circleCurve (R : ℝ) (hR : 0 < R) : (circleCurve R hR).MemH2 := by
  rw [ArcLengthCurve.memH2_def, circleCurve_length]; intro _ i
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (2 * Real.pi * R))) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hcr : ContDiff ℝ 2 (circleRaw R) := by
    rw [show circleRaw R = fun s ↦ (R * Real.cos (s / R)) • EuclideanSpace.single 0 (1 : ℝ) +
        (R * Real.sin (s / R)) • EuclideanSpace.single 1 (1 : ℝ) by
      funext s; ext j; fin_cases j <;> simp [circleRaw]]
    exact ((contDiff_const.mul ((Real.contDiff_cos.of_le le_top).comp
      (contDiff_id.div_const R))).smul contDiff_const).add ((contDiff_const.mul
        ((Real.contDiff_sin.of_le le_top).comp (contDiff_id.div_const R))).smul contDiff_const)
  have hg : ContDiff ℝ 2 (fun t ↦ circleRaw R t i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hcr
  obtain ⟨w, hw, -, -⟩ := Wkp.exists_two_of_contDiffOn hg.contDiffOn
    (memLp_of_continuousOn_Icc hg.continuous.continuousOn 2)
    (memLp_of_continuousOn_Icc (hg.continuous_deriv (by norm_num)).continuousOn 2)
    (memLp_of_continuousOn_Icc (hg.continuous_iteratedDeriv 2 le_rfl).continuousOn 2)
  refine ⟨w, hw.trans ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_))⟩
  change circleRaw R t i = circleCurve R hR t i
  rw [circleCurve_apply_of_mem R hR (Ioo_subset_Icc_self ht)]

private theorem curvatureSqIntegral_circleCurve (R : ℝ) (hR : 0 < R) :
    (circleCurve R hR).curvatureSqIntegral = 2 * Real.pi / R := by
  have hL : 0 < (circleCurve R hR).length := by rw [circleCurve_length]; positivity
  have hH2 := memH2_circleCurve R hR
  rw [ArcLengthCurve.curvatureSqIntegral_def, circleCurve_length]
  have hae : (fun t ↦ ‖(circleCurve R hR).curvatureVec t‖ ^ 2)
      =ᵐ[volume.restrict (Ioo 0 (2 * Real.pi * R))] fun _ ↦ R⁻¹ ^ 2 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]; refine Eventually.of_forall fun t ht ↦ ?_
    rw [(circleCurve R hR).curvatureVec_eq_deriv_deriv hL hH2 (by rwa [circleCurve_length])]
    have heq2 : deriv (circleCurve R hR) =ᶠ[𝓝 t]
        fun s ↦ WithLp.toLp 2 ![-Real.sin (s / R), Real.cos (s / R)] := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      have hs' : (circleCurve R hR : ℝ → EuclideanSpace ℝ (Fin 2)) =ᶠ[𝓝 s] circleRaw R := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        exact circleCurve_apply_of_mem R hR (Ioo_subset_Icc_self hr)
      rw [hs'.deriv_eq, (hasDerivAt_circleRaw hR s).deriv]
    have h0' : HasDerivAt (fun s ↦ -Real.sin (s / R)) (-R⁻¹ * Real.cos (t / R)) t :=
      (((hasDerivAt_id' t).div_const R).sin.neg).congr_deriv (by simp only [one_div]; ring)
    have h1' : HasDerivAt (fun s ↦ Real.cos (s / R)) (-R⁻¹ * Real.sin (t / R)) t :=
      (((hasDerivAt_id' t).div_const R).cos).congr_deriv (by simp only [one_div]; ring)
    rw [heq2.deriv_eq, (hasDerivAt_fin2 h0' h1').deriv, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, mul_pow, neg_sq]
    rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    sub_zero, ENNReal.toReal_ofReal (by positivity)]
  field_simp [hR.ne']

/-! ### Lemma 3.1 (`\label{half}`) and finite-measure counterexample -/

/-- **Lemma 3.1 (`\label{half}`, repaired for general finite measures)**: Any minimizer `φ` of
`ℰ_μ^{λ,ε,p}` (`λ, ε > 0`, `p ≥ 1`) for a compactly supported finite measure `μ` satisfies
`‖φ'(t₁) - φ'(t₀)‖ ≤ √(((diam supp μ)^p μ(ℝ^d) / ε) |t₁ - t₀|)` on `[0, L(φ)]`. -/
theorem minimizer_half_holder {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 φ.length) (ht₁ : t₁ ∈ Icc 0 φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
      Real.sqrt ((diam μ.support ^ p * μ.real univ / eps) * |t₁ - t₀|) := by
  obtain ⟨hH2, -, hcurv, -⟩ :=
    minimizer_length_curvature_confinement_bounds hsupp hlam heps hp hmin
  have hsq : ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ^ 2 ≤
      (diam μ.support ^ p * μ.real univ / eps) * |t₁ - t₀| :=
    (φ.norm_derivWithin_sub_sq_le_mul_curvatureSqIntegral hH2 ht₀ ht₁).trans (by
      rw [mul_comm |t₁ - t₀|]; exact mul_le_mul_of_nonneg_right hcurv (abs_nonneg _))
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- Probability-measure specialization of `minimizer_half_holder`, recovering the exact bound in
Lemma 3.1 (`\label{half}`). -/
theorem paper_minimizer_half_holder_of_isProbabilityMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 φ.length) (ht₁ : t₁ ∈ Icc 0 φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
      Real.sqrt ((diam μ.support ^ p / eps) * |t₁ - t₀|) := by
  simpa using minimizer_half_holder hsupp hlam heps hp hmin ht₀ ht₁

private theorem fourPt_geom {R : ℝ} (hR : 0 < R) :
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, R]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-R, 0]
    let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -R]
    (∀ q ∈ ({p₀, p₁, p₂, p₃} : Set _), ‖q‖ = R) ∧
    (∀ x ∈ ({p₀, p₁, p₂, p₃} : Set _), ∀ y ∈ ({p₀, p₁, p₂, p₃} : Set _), dist x y ≤ 2 * R) ∧
    dist p₀ p₂ = 2 * R := by
  intro p₀ p₁ p₂ p₃
  have hnorm : ∀ q ∈ ({p₀, p₁, p₂, p₃} : Set _), ‖q‖ = R := fun q hq ↦ by
    rcases hq with rfl | rfl | rfl | hq
    · exact norm_fin2_eq hR.le (by ring)
    · exact norm_fin2_eq hR.le (by ring)
    · exact norm_fin2_eq hR.le (by ring)
    · rw [mem_singleton_iff.1 hq]; exact norm_fin2_eq hR.le (by ring)
  refine ⟨hnorm, fun x hx y hy ↦ (dist_eq_norm x y ▸ norm_sub_le x y).trans
      (by rw [hnorm x hx, hnorm y hy]; linarith), ?_⟩
  rw [dist_eq_norm, show p₀ - p₂ = WithLp.toLp 2 ![2 * R, (0 : ℝ)] by
    ext i; fin_cases i <;> simp [p₀, p₂]; ring]
  exact norm_fin2_eq (by positivity) (by ring)

private theorem fourPointCircle_contradiction {R : ℝ} (hR : 0 < R) (hRval : R = 1 / 1000)
    {φ : ArcLengthCurve 2} (hφ_H2 : φ.MemH2) (hlen_le : φ.length ≤ 8008)
    (hdist : ∀ q ∈ ({WithLp.toLp 2 ![R, 0], WithLp.toLp 2 ![0, R], WithLp.toLp 2 ![-R, 0],
        WithLp.toLp 2 ![0, -R]} : Set (EuclideanSpace ℝ (Fin 2))),
      infDist q φ.curveImage ≤ R / 5)
    (hbad : ∀ s₀ ∈ Icc 0 φ.length, ∀ s₁ ∈ Icc 0 φ.length,
      ‖derivWithin φ (Icc 0 φ.length) s₁ - derivWithin φ (Icc 0 φ.length) s₀‖ ≤
        Real.sqrt (((2 * R) ^ (2 : ℝ) / 1) * |s₁ - s₀|)) : False := by
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, R]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-R, 0]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -R]
  obtain ⟨-, hpair_le, hdist02⟩ := fourPt_geom hR
  have hex_t : ∀ q ∈ ({p₀, p₁, p₂, p₃} : Set _),
      ∃ t ∈ Icc 0 φ.length, dist q (φ t) ≤ R / 5 := fun q hq ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      φ.isCompact_curveImage.exists_infDist_eq_dist φ.curveImage_nonempty q
    rw [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen] at hy_mem
    rcases hy_mem with ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [← hy_eq]; exact hdist q hq⟩
  obtain ⟨t₀, ht₀, hdt₀⟩ := hex_t p₀ (by simp); obtain ⟨t₁, ht₁, hdt₁⟩ := hex_t p₁ (by simp)
  obtain ⟨t₂, ht₂, hdt₂⟩ := hex_t p₂ (by simp); obtain ⟨t₃, ht₃, hdt₃⟩ := hex_t p₃ (by simp)
  have hL : 0 < φ.length := by
    have htri := (dist_triangle p₀ (φ t₂) p₂).trans (add_le_add (dist_triangle p₀ (φ t₀) (φ t₂))
      le_rfl)
    have h1 : dist (φ t₀) (φ t₂) ≤ φ.length := by
      rw [dist_eq_norm]
      exact (φ.norm_apply_sub_le t₂ t₀).trans (abs_sub_le_iff.2
        ⟨by linarith [ht₀.1, ht₀.2, ht₂.1, ht₂.2], by linarith [ht₀.1, ht₀.2, ht₂.1, ht₂.2]⟩)
    rw [hdist02, dist_comm (φ t₂) p₂] at htri; linarith
  let u₀ := φ.tangentMap hL hφ_H2 ⟨0, left_mem_Icc.2 hL.le⟩
  have hu₀_norm : ‖u₀‖ = 1 := φ.norm_tangentMap hL hφ_H2 _
  have htan_close : ∀ t (ht : t ∈ Icc 0 φ.length),
      ‖φ.tangentMap hL hφ_H2 ⟨t, ht⟩ - u₀‖ ≤ 9 / 50 := fun t ht ↦ by
    have h0 := hbad 0 (left_mem_Icc.2 hL.le) t ht
    rw [φ.derivWithin_Icc_of_memH2 hL hφ_H2 ht,
      φ.derivWithin_Icc_of_memH2 hL hφ_H2 (left_mem_Icc.2 hL.le), sub_zero,
      abs_of_nonneg ht.1, hRval] at h0
    refine h0.trans (Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩); norm_num; linarith [ht.2, hlen_le]
  have hinner_ge : ∀ t (ht : t ∈ Icc 0 φ.length),
      (49 / 50 : ℝ) ≤ ⟪φ.tangentMap hL hφ_H2 ⟨t, ht⟩, u₀⟫_ℝ := fun t ht ↦ by
    have hsq : ‖φ.tangentMap hL hφ_H2 ⟨t, ht⟩ - u₀‖ ^ 2 =
        2 - 2 * ⟪φ.tangentMap hL hφ_H2 ⟨t, ht⟩, u₀⟫_ℝ := by
      rw [norm_sub_sq_real, φ.norm_tangentMap hL hφ_H2, hu₀_norm]; ring
    linarith [pow_le_pow_left₀ (norm_nonneg _) (htan_close t ht) 2]
  have hcont : Continuous (fun r ↦ φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le r)) :=
    (φ.tangentMap hL hφ_H2).continuous.comp continuous_projIcc
  have hinner_int : ∀ a b : ℝ, a ∈ Icc 0 φ.length → b ∈ Icc 0 φ.length → a ≤ b →
      (49 / 50 : ℝ) * (b - a) ≤ ⟪φ b - φ a, u₀⟫_ℝ := fun a b ha hb hab ↦ by
    have hin : ⟪φ b - φ a, u₀⟫_ℝ =
        ∫ r in a..b, ⟪φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le r), u₀⟫_ℝ := by
      rw [φ.sub_eq_intervalIntegral_tangentMap hL hφ_H2 ha hb, real_inner_comm]
      refine ((innerSL ℝ u₀).intervalIntegral_comp_comm (hcont.intervalIntegrable a b)).symm.trans
        (intervalIntegral.integral_congr fun r _ ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_comm]
    rw [hin]
    have hmono := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (μ := volume))
      ((hcont.inner (continuous_const : Continuous fun _ ↦ u₀)).intervalIntegrable
        (μ := volume) a b) fun r hr ↦ by
      have hrIcc : r ∈ Icc 0 φ.length := ⟨ha.1.trans hr.1, hr.2.trans hb.2⟩
      simpa [projIcc_of_mem hL.le hrIcc] using hinner_ge r hrIcc
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith
  have hdev_bound : ∀ {s : ℝ} (hs : s ∈ Icc 0 φ.length) {q : EuclideanSpace ℝ (Fin 2)},
      q ∈ ({p₀, p₁, p₂, p₃} : Set _) → dist q (φ s) ≤ R / 5 →
      dist q (φ t₀ + (s - t₀) • u₀) ≤ (13 / 20) * R := fun {s} hs {q} hq hds ↦ by
    have hq0 : dist q p₀ ≤ 2 * R := hpair_le q hq p₀ (by simp [p₀])
    have hdist_y : dist (φ s) (φ t₀) ≤ (12 / 5) * R := by
      have h1 := dist_triangle (φ s) q (φ t₀)
      have h2 := dist_triangle q p₀ (φ t₀)
      rw [dist_comm (φ s) q] at h1; linarith
    have hproj_le : |⟪φ s - φ t₀, u₀⟫_ℝ| ≤ (12 / 5) * R :=
      (abs_real_inner_le_norm _ _).trans (by rw [hu₀_norm, mul_one, ← dist_eq_norm]; exact hdist_y)
    have hproj_ge : (49 / 50 : ℝ) * |s - t₀| ≤ |⟪φ s - φ t₀, u₀⟫_ℝ| := by
      rcases le_total t₀ s with hts | hst
      · rw [abs_of_nonneg (sub_nonneg.2 hts)]
        exact (hinner_int t₀ s ht₀ hs hts).trans (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.2 hst), neg_sub, ← neg_sub (φ t₀) (φ s), inner_neg_left,
          abs_neg]
        exact (hinner_int s t₀ hs ht₀ hst).trans (le_abs_self _)
    have hst : |s - t₀| ≤ (5 / 2) * R := by linarith
    have hdiff : φ s - (φ t₀ + (s - t₀) • u₀) =
        ∫ r in t₀..s, (φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le r) - u₀) := by
      rw [show φ s - (φ t₀ + (s - t₀) • u₀) = (φ s - φ t₀) - (s - t₀) • u₀ by module,
        φ.sub_eq_intervalIntegral_tangentMap hL hφ_H2 ht₀ hs,
        ← intervalIntegral.integral_const (a := t₀) (b := s) (c := u₀),
        ← intervalIntegral.integral_sub (hcont.intervalIntegrable t₀ s) intervalIntegrable_const]
    have hbd : ∀ r ∈ uIoc t₀ s,
        ‖φ.tangentMap hL hφ_H2 (projIcc 0 φ.length hL.le r) - u₀‖ ≤ 9 / 50 := fun r hr ↦ by
      have hrIcc : r ∈ Icc 0 φ.length := (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀ hs)) hr
      simpa [projIcc_of_mem hL.le hrIcc] using htan_close r hrIcc
    have hnorm_dev : dist (φ s) (φ t₀ + (s - t₀) • u₀) ≤ (9 / 20) * R := by
      rw [dist_eq_norm, hdiff]
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans (by nlinarith)
    exact (dist_triangle q (φ s) _).trans (by linarith)
  let n₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-u₀ 1, u₀ 0]
  have hn₀_norm : ‖n₀‖ = 1 := norm_fin2_eq zero_le_one (by
    have hu := congrArg (· ^ 2) hu₀_norm
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hu
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs] at hu; linarith)
  have hu₀n₀ : ⟪u₀, n₀⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [n₀, Fin.isValue, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  have hproj_n₀ : ∀ {s : ℝ} (hs : s ∈ Icc 0 φ.length) {q : EuclideanSpace ℝ (Fin 2)},
      q ∈ ({p₀, p₁, p₂, p₃} : Set _) → dist q (φ s) ≤ R / 5 →
      |⟪q - φ t₀, n₀⟫_ℝ| ≤ (13 / 20) * R := fun {s} hs {q} hq hds ↦ by
    have h1 : ⟪q - φ t₀, n₀⟫_ℝ = ⟪q - (φ t₀ + (s - t₀) • u₀), n₀⟫_ℝ := by
      rw [show q - φ t₀ = (q - (φ t₀ + (s - t₀) • u₀)) + (s - t₀) • u₀ by module,
        inner_add_left, inner_smul_left, hu₀n₀, mul_zero, add_zero]
    rw [h1]; exact (abs_real_inner_le_norm _ _).trans
      (by rw [hn₀_norm, mul_one, ← dist_eq_norm]; exact hdev_bound hs hq hds)
  have hcoord : ∀ a c : ℝ, |R * a - c| ≤ (13 / 20) * R → |-(R * a) - c| ≤ (13 / 20) * R →
      a ^ 2 ≤ (13 / 20) ^ 2 := fun a c hpos hneg ↦ by
    have htri := (abs_sub (R * a - c) (-(R * a) - c)).trans (add_le_add hpos hneg)
    rw [show (R * a - c) - (-(R * a) - c) = 2 * R * a by ring, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * R)] at htri
    have h_abs : |a| ≤ 13 / 20 := by nlinarith
    simpa [sq_abs] using (by nlinarith [abs_nonneg a] : |a| ^ 2 ≤ (13 / 20) ^ 2)
  have hn_sq : n₀ 0 ^ 2 + n₀ 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn₀_norm
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hq0 := hproj_n₀ ht₀ (by simp) hdt₀; have hq1 := hproj_n₀ ht₁ (by simp) hdt₁
  have hq2 := hproj_n₀ ht₂ (by simp) hdt₂; have hq3 := hproj_n₀ ht₃ (by simp) hdt₃
  set c := ⟪φ t₀, n₀⟫_ℝ
  have hdot : ⟪p₀ - φ t₀, n₀⟫_ℝ = R * n₀ 0 - c ∧ ⟪p₂ - φ t₀, n₀⟫_ℝ = -(R * n₀ 0) - c ∧
      ⟪p₁ - φ t₀, n₀⟫_ℝ = R * n₀ 1 - c ∧ ⟪p₃ - φ t₀, n₀⟫_ℝ = -(R * n₀ 1) - c := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [inner_sub_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p₀, p₁, p₂, p₃, RCLike.inner_apply, conj_trivial, c]; ring
  rw [hdot.1] at hq0; rw [hdot.2.1] at hq2; rw [hdot.2.2.1] at hq1; rw [hdot.2.2.2] at hq3
  linarith [hcoord (n₀ 0) c hq0 hq2, hcoord (n₀ 1) c hq1 hq3]

/-- **Counterexample to unadjusted Lemma 3.1**: On `ℝ²` with `R = 10⁻³`, `M₀ = 10¹²`,
and `μ = (M₀ / 4) • (δ_{(R,0)} + δ_{(0,R)} + δ_{(-R,0)} + δ_{(0,-R)})`, every minimizer of
`ℰ_μ^{1,1,2}` violates the unadjusted bound `‖φ'(t₁) - φ'(t₀)‖ ≤ √((diam supp μ)^2 |t₁ - t₀|)`. -/
theorem fourPointCircle_refutes_unadjusted_half_holder :
    let R : ℝ := (10 : ℝ)⁻¹ ^ 3
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, R]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-R, 0]
    let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -R]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (250000000000 : ℝ≥0∞) •
        (Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃)
    IsFiniteMeasure μ ∧ IsCompact μ.support ∧
      ∃ φ : ArcLengthCurve 2, φ.MemH2 ∧
        IsMinOn (curvPenalizedEnergy μ 1 1 2) univ φ ∧
        ¬ (∀ t₀ ∈ Icc 0 φ.length, ∀ t₁ ∈ Icc 0 φ.length,
          ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
            Real.sqrt ((diam μ.support ^ (2 : ℝ) / 1) * |t₁ - t₀|)) := by
  dsimp only; let R : ℝ := (10 : ℝ)⁻¹ ^ 3
  have hR : 0 < R := by norm_num [R]
  have hRval : R = 1 / 1000 := by norm_num [R]
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![R, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, R]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-R, 0]
  let p₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -R]
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    Measure.dirac p₀ + Measure.dirac p₁ + Measure.dirac p₂ + Measure.dirac p₃
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (250000000000 : ℝ≥0∞) • ν
  have hfin : IsFiniteMeasure μ := ⟨by
    simp only [μ, ν, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_add, Pi.add_apply,
      measure_univ]
    exact ENNReal.mul_lt_top (by simp) (by norm_num)⟩
  have hsupp_eq : μ.support = {p₀, p₁, p₂, p₃} := by
    simp only [μ, ν]
    rw [Measure.support_smul_measure _ _ (by norm_num), Measure.support_add, Measure.support_add,
      Measure.support_add, Measure.support_dirac, Measure.support_dirac, Measure.support_dirac,
      Measure.support_dirac, closure_singleton, closure_singleton, closure_singleton,
      closure_singleton]
    ext x; simp; tauto
  have hsupp_cpt : IsCompact μ.support := by rw [hsupp_eq]; exact (Set.toFinite _).isCompact
  obtain ⟨-, hpair_le, h02⟩ := fourPt_geom hR
  have hdiam : diam μ.support = 2 * R := by
    rw [hsupp_eq]; refine le_antisymm (diam_le_of_forall_dist_le (by positivity) hpair_le) ?_
    rw [← h02]; exact dist_le_diam_of_mem (Set.toFinite _).isBounded
      (by simp [p₀, p₁, p₂, p₃]) (by simp [p₀, p₁, p₂, p₃])
  let ψ := circleCurve R hR
  have hint_eval : ∀ (χ : ArcLengthCurve 2),
      ∫ x, infDist x χ.curveImage ^ (2 : ℝ) ∂μ = 250000000000 *
        (infDist p₀ χ.curveImage ^ (2 : ℝ) + infDist p₁ χ.curveImage ^ (2 : ℝ) +
          infDist p₂ χ.curveImage ^ (2 : ℝ) + infDist p₃ χ.curveImage ^ (2 : ℝ)) := fun χ ↦ by
    have hI : ∀ q, Integrable (fun x ↦ infDist x χ.curveImage ^ (2 : ℝ)) (Measure.dirac q) :=
      fun _ ↦ integrable_dirac (by simp)
    rw [show μ = (250000000000 : ℝ≥0∞) • ν from rfl, integral_smul_measure, ENNReal.toReal_ofNat,
      smul_eq_mul]; congr 1; simp only [ν]
    rw [integral_add_measure (((hI p₀).add_measure (hI p₁)).add_measure (hI p₂)) (hI p₃),
      integral_add_measure ((hI p₀).add_measure (hI p₁)) (hI p₂),
      integral_add_measure (hI p₀) (hI p₁),
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  have hp_mem : ∀ q ∈ ({p₀, p₁, p₂, p₃} : Set _), q ∈ ψ.curveImage := fun q hq ↦ by
    have hpt : ∀ t ∈ Icc 0 (2 * Real.pi * R),
        WithLp.toLp 2 ![R * Real.cos (t / R), R * Real.sin (t / R)] ∈ ψ.curveImage := fun t ht ↦ by
      rw [ArcLengthCurve.curveImage_def, ← ψ.length_eq_domainLen, circleCurve_length]
      exact ⟨t, ht, circleCurve_apply_of_mem R hR ht⟩
    rcases hq with rfl | rfl | rfl | hq
    · convert hpt 0 ⟨le_refl 0, by positivity⟩ using 1; ext i; fin_cases i <;> simp [p₀]
    · convert hpt (Real.pi * R / 2) ⟨by positivity, by nlinarith [Real.pi_pos]⟩ using 1
      have ha : Real.pi * R / 2 / R = Real.pi / 2 := by field_simp [hR.ne']
      ext i; fin_cases i <;> simp [p₁, ha]
    · convert hpt (Real.pi * R) ⟨by positivity, by nlinarith [Real.pi_pos]⟩ using 1
      have ha : Real.pi * R / R = Real.pi := by field_simp [hR.ne']
      ext i; fin_cases i <;> simp [p₂, ha]
    · rw [mem_singleton_iff.1 hq]
      convert hpt (3 * Real.pi * R / 2) ⟨by positivity, by nlinarith [Real.pi_pos]⟩ using 1
      have ha : 3 * Real.pi * R / 2 / R = Real.pi + Real.pi / 2 := by field_simp [hR.ne']; ring
      ext i; fin_cases i <;> simp [p₃, ha, Real.cos_add, Real.sin_add]
  have hψ_le : curvPenalizedEnergy μ 1 1 2 ψ ≤ ((8008 : ℝ) : EReal) := by
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ (memH2_circleCurve R hR), avgDistCurveEnergy_def,
      hint_eval ψ, infDist_zero_of_mem (hp_mem p₀ (by simp)),
      infDist_zero_of_mem (hp_mem p₁ (by simp)), infDist_zero_of_mem (hp_mem p₂ (by simp)),
      infDist_zero_of_mem (hp_mem p₃ (by simp)), circleCurve_length,
      curvatureSqIntegral_circleCurve R hR, EReal.coe_le_coe_iff]
    have hpi : Real.pi < 4 := Real.pi_lt_four; rw [hRval]; norm_num; nlinarith
  obtain ⟨φ, hφ_H2, hmin⟩ := exists_isMinOn_curvPenalizedEnergy hsupp_cpt zero_lt_one zero_lt_one
    (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨hfin, hsupp_cpt, φ, hφ_H2, hmin, fun hbad ↦ ?_⟩
  have hφ_le := (hmin (mem_univ ψ)).trans hψ_le
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, avgDistCurveEnergy_def, hint_eval φ,
    EReal.coe_le_coe_iff] at hφ_le
  have hnn : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ infDist q φ.curveImage ^ (2 : ℝ) :=
    fun _ ↦ Real.rpow_nonneg infDist_nonneg _
  have hlen_le : φ.length ≤ 8008 := by
    linarith [hnn p₀, hnn p₁, hnn p₂, hnn p₃, φ.curvatureSqIntegral_nonneg]
  have hdist_pt : ∀ q ∈ ({p₀, p₁, p₂, p₃} : Set _), infDist q φ.curveImage ≤ R / 5 := fun q hq ↦ by
    have hsq_le : 250000000000 * infDist q φ.curveImage ^ (2 : ℝ) ≤ 8008 := by
      have hln := φ.length_nonneg; have hcn := φ.curvatureSqIntegral_nonneg
      rcases hq with rfl | rfl | rfl | hq
      · linarith [hnn p₁, hnn p₂, hnn p₃]
      · linarith [hnn p₀, hnn p₂, hnn p₃]
      · linarith [hnn p₀, hnn p₁, hnn p₃]
      · rw [mem_singleton_iff.1 hq]; linarith [hnn p₀, hnn p₁, hnn p₂]
    have hsq' : infDist q φ.curveImage ^ 2 ≤ (R / 5) ^ 2 := by
      rw [show infDist q φ.curveImage ^ (2 : ℝ) = infDist q φ.curveImage ^ (2 : ℕ) by norm_cast]
        at hsq_le
      rw [hRval]; linarith
    simpa only [Real.sqrt_sq infDist_nonneg, Real.sqrt_sq (by positivity : 0 ≤ R / 5)] using
      Real.sqrt_le_sqrt hsq'
  rw [hdiam] at hbad; exact fourPointCircle_contradiction hR hRval hφ_H2 hlen_le hdist_pt hbad

end Papers.arxiv_2012_14532
