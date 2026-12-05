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

public import Papers.arxiv_2012_14532.LipschitzRegularity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Counterexample to Unadjusted Theorem 1.4 (`C^{1,1}` Regularity)

Refutation of the literal finite-measure Lipschitz derivative bound `paperDerivLipschitzBound`
from Theorem 1.4 (`\label{1-1}`, `\eqref{Y}`–`\eqref{cal2}`) of `arXiv:2012.14532v1`:

For `r = 1/10`, `801` equally spaced points `pts k` on the circle of radius `r` in `ℝ²`, and the
compactly supported finite measure `μ = 10¹⁰ • ∑ k : Fin 801, δ_{pts k}`, every minimizer `φ` of
`ℰ_μ^{1,1,1}` violates `‖φ'(t₁) - φ'(t₀)‖ ≤ paperDerivLipschitzBound μ 1 1 1 * |t₁ - t₀|`
(`circlePoints_refutes_unadjusted_deriv_lipschitz`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2012.14532».circlePoints_refutes_unadjusted_deriv_lipschitz`: counterexample
  showing that the total-mass factor `μ(ℝ^d)` cannot be omitted from Theorem 1.4 (`\label{1-1}`).

## Source correspondence

- `curve-pen-arXiv.tex`, Theorem 1.4 (`\label{1-1}`, `\eqref{Y}`, `\eqref{cal2}`, lines 516–528)

## Formalization notes

- Theorem 1.4 (`\label{1-1}`, lines 516–528) omits the total-mass factor `μ(ℝ^d)` in `ϑ` for
  general non-probability finite measures; `circlePoints_refutes_unadjusted_deriv_lipschitz`
  provides an explicit counterexample for `λ = ε = p = 1`, while `minimizer_deriv_lipschitz` in
  `LipschitzRegularity.lean` proves the repaired bound.
  See `Papers/arxiv-2012.14532/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology ContDiff

/-! ### Private circle competitor and finite Dirac sum helpers -/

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

private theorem support_sum_dirac {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) :
    (∑ i ∈ s, Measure.dirac (f i)).support = f '' (s : Set ι) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Measure.support_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.support_add, Measure.support_dirac, closure_singleton, ih,
      Finset.coe_insert, image_insert_eq, singleton_union]

private theorem integral_sum_dirac {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ x, g x ∂(∑ i ∈ s, Measure.dirac (f i)) = ∑ i ∈ s, g (f i) := by
  classical
  have hI : ∀ t : Finset ι, Integrable g (∑ i ∈ t, Measure.dirac (f i)) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb iht =>
      rw [Finset.sum_insert hb]
      exact (integrable_dirac (by simp)).add_measure iht
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac (by simp)) (hI s),
      integral_dirac, ih, Finset.sum_insert ha]

private theorem sum_dirac_univ_lt_top {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 2)) :
    (∑ i ∈ s, Measure.dirac (f i)) univ < ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply]
    exact ENNReal.add_lt_top.2 ⟨by simp, ih⟩

/-! ### Private geometric separation and radial convexity contradiction -/

private noncomputable def circlePt (k : Fin 801) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.cos (2 * Real.pi * (k : ℕ) / 801),
    (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (k : ℕ) / 801)]

private theorem norm_circlePt (k : Fin 801) : ‖circlePt k‖ = 1 / 10 := by
  refine norm_fin2_eq (by norm_num) ?_
  have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * (k : ℕ) / 801)
  nlinarith

private theorem dist_circlePt_ge {j k : Fin 801} (hjk : j ≠ k) :
    (1 / 2500 : ℝ) ≤ ‖circlePt j - circlePt k‖ := by
  wlog hjlt : (j : ℕ) < (k : ℕ) generalizing j k
  · rw [norm_sub_rev]
    exact this hjk.symm (lt_of_le_of_ne (not_lt.1 hjlt) (Fin.val_ne_of_ne hjk).symm)
  set α : ℝ := 2 * Real.pi * (j : ℕ) / 801
  set β : ℝ := 2 * Real.pi * (k : ℕ) / 801
  set m : ℝ := (k : ℕ) - (j : ℕ)
  set θ : ℝ := Real.pi * m / 801
  have hm_ge : (1 : ℝ) ≤ m := by
    have : (j : ℕ) + 1 ≤ (k : ℕ) := hjlt
    have : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast this
    linarith [m]
  have hm_le : m ≤ 800 := by
    have hk : ((k : ℕ) : ℝ) ≤ 800 := by exact_mod_cast Nat.lt_succ_iff.1 k.isLt
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    linarith [m]
  have hθ_pos : 0 < θ := by positivity
  have hsin_ge : (2 / 801 : ℝ) ≤ Real.sin θ := by
    by_cases hle : θ ≤ Real.pi / 2
    · have h1 := Real.mul_le_sin hθ_pos.le hle
      have h2 : 2 / Real.pi * θ = 2 * m / 801 := by
        dsimp only [θ]; field_simp [Real.pi_ne_zero]
      linarith
    · have hlt : Real.pi / 2 < θ := lt_of_not_ge hle
      have hpi_sub_nn : 0 ≤ Real.pi - θ := by
        dsimp only [θ]; nlinarith [Real.pi_pos]
      have h1 := Real.mul_le_sin hpi_sub_nn (by linarith)
      rw [Real.sin_pi_sub] at h1
      have h2 : 2 / Real.pi * (Real.pi - θ) = 2 * (801 - m) / 801 := by
        dsimp only [θ]; field_simp [Real.pi_ne_zero]
      linarith
  have hsub : β - α = 2 * θ := by dsimp only [α, β, θ, m]; ring
  have hnorm_sq : ‖circlePt j - circlePt k‖ ^ 2 = (1 / 25 : ℝ) * Real.sin θ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [circlePt, PiLp.sub_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hcs1 := Real.cos_sq_add_sin_sq α
    have hcs2 := Real.cos_sq_add_sin_sq β
    have hcs3 := Real.cos_sub β α
    have hcs4 := Real.cos_two_mul θ
    have hcs5 := Real.sin_sq_add_cos_sq θ
    rw [hsub] at hcs3
    change ((1 / 10 : ℝ) * Real.cos α - (1 / 10 : ℝ) * Real.cos β) ^ 2 +
      ((1 / 10 : ℝ) * Real.sin α - (1 / 10 : ℝ) * Real.sin β) ^ 2 =
      (1 / 25 : ℝ) * Real.sin θ ^ 2
    nlinarith
  have hsq_ge : (1 / 2500 : ℝ) ^ 2 ≤ ‖circlePt j - circlePt k‖ ^ 2 := by
    rw [hnorm_sq]; nlinarith
  nlinarith [norm_nonneg (circlePt j - circlePt k)]

private theorem radial_growth_step {φ : ArcLengthCurve 2} (hL : 0 < φ.length) (hH2 : φ.MemH2)
    (hlip : ∀ (s : ℝ) (hs : s ∈ Icc 0 φ.length) (t : ℝ) (ht : t ∈ Icc 0 φ.length),
      ‖φ.tangentMap hL hH2 ⟨t, ht⟩ - φ.tangentMap hL hH2 ⟨s, hs⟩‖ ≤ (5 / 2 : ℝ) * |t - s|)
    {s t : ℝ} (hs : s ∈ Icc 0 φ.length) (ht : t ∈ Icc 0 φ.length) (hst : s ≤ t)
    (hstep : t - s ≤ 1 / 20) (hball : ‖φ s‖ ≤ 1 / 5) :
    (1 / 2 : ℝ) * (t - s) ≤
      2 * ⟪φ t, φ.tangentMap hL hH2 ⟨t, ht⟩⟫_ℝ - 2 * ⟪φ s, φ.tangentMap hL hH2 ⟨s, hs⟩⟫_ℝ := by
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)
  have hv_cont : Continuous v := (φ.tangentMap hL hH2).continuous.comp continuous_projIcc
  have hvt_eq : v t = φ.tangentMap hL hH2 ⟨t, ht⟩ := by simp [v, projIcc_of_mem hL.le ht]
  have hvs_eq : v s = φ.tangentMap hL hH2 ⟨s, hs⟩ := by simp [v, projIcc_of_mem hL.le hs]
  have hvt_norm : ‖v t‖ = 1 := by rw [hvt_eq]; exact φ.norm_tangentMap hL hH2 _
  have hdiff_int : (φ t - φ s) - (t - s) • v t = ∫ r in s..t, (v r - v t) := by
    rw [φ.sub_eq_intervalIntegral_tangentMap hL hH2 hs ht,
      ← intervalIntegral.integral_const (a := s) (b := t) (c := v t),
      ← intervalIntegral.integral_sub (hv_cont.intervalIntegrable s t) intervalIntegrable_const]
  have hbd : ∀ r ∈ uIoc s t, ‖v r - v t‖ ≤ (5 / 2 : ℝ) * (t - s) := fun r hr ↦ by
    rw [uIoc_of_le hst] at hr
    have hrIcc : r ∈ Icc 0 φ.length := ⟨hs.1.trans hr.1.le, hr.2.trans ht.2⟩
    have hvr : v r = φ.tangentMap hL hH2 ⟨r, hrIcc⟩ := by simp [v, projIcc_of_mem hL.le hrIcc]
    rw [hvr, hvt_eq]
    refine (hlip t ht r hrIcc).trans ?_
    have habs : |r - t| ≤ t - s := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    nlinarith
  have hdev : ‖(φ t - φ s) - (t - s) • v t‖ ≤ (5 / 2 : ℝ) * (t - s) ^ 2 := by
    rw [hdiff_int]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
    rw [abs_of_nonneg (sub_nonneg.2 hst)]; nlinarith
  have hterm1 : (7 / 4 : ℝ) * (t - s) ≤ 2 * ⟪φ t - φ s, v t⟫_ℝ := by
    have hsplit : ⟪φ t - φ s, v t⟫_ℝ =
        (t - s) * ‖v t‖ ^ 2 + ⟪(φ t - φ s) - (t - s) • v t, v t⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_left, ← inner_add_left]
      congr 1; abel
    have hcs : |⟪(φ t - φ s) - (t - s) • v t, v t⟫_ℝ| ≤ (5 / 2 : ℝ) * (t - s) ^ 2 :=
      (abs_real_inner_le_norm _ _).trans (by rw [hvt_norm, mul_one]; exact hdev)
    have hcs_lo := (abs_le.1 hcs).1
    rw [hvt_norm, one_pow, mul_one] at hsplit
    nlinarith
  have hterm2 : -(t - s) ≤ 2 * ⟪φ s, v t - v s⟫_ℝ := by
    have hv_diff : ‖v t - v s‖ ≤ (5 / 2 : ℝ) * (t - s) := by
      rw [hvt_eq, hvs_eq]
      simpa [abs_of_nonneg (sub_nonneg.2 hst)] using hlip s hs t ht
    have hcs : |⟪φ s, v t - v s⟫_ℝ| ≤ (1 / 2 : ℝ) * (t - s) :=
      (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (φ s)])
    linarith [(abs_le.1 hcs).1]
  have halg : 2 * ⟪φ t, v t⟫_ℝ - 2 * ⟪φ s, v s⟫_ℝ =
      2 * ⟪φ t - φ s, v t⟫_ℝ + 2 * ⟪φ s, v t - v s⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [← hvt_eq, ← hvs_eq, halg]; linarith

private theorem radial_growth_on_ball {φ : ArcLengthCurve 2} (hL : 0 < φ.length) (hH2 : φ.MemH2)
    (hlip : ∀ (s : ℝ) (hs : s ∈ Icc 0 φ.length) (t : ℝ) (ht : t ∈ Icc 0 φ.length),
      ‖φ.tangentMap hL hH2 ⟨t, ht⟩ - φ.tangentMap hL hH2 ⟨s, hs⟩‖ ≤ (5 / 2 : ℝ) * |t - s|)
    {a b : ℝ} (ha : a ∈ Icc 0 φ.length) (hb : b ∈ Icc 0 φ.length)
    (hball : ∀ u ∈ Icc a b, ‖φ u‖ ≤ 1 / 5)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    (1 / 2 : ℝ) * (t - s) ≤
      2 * ⟪φ t, φ.tangentMap hL hH2 ⟨t, ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩⟩⟫_ℝ -
        2 * ⟪φ s, φ.tangentMap hL hH2 ⟨s, ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩⟩⟫_ℝ := by
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)
  let g : ℝ → ℝ := fun r ↦ 2 * ⟪φ r, v r⟫_ℝ
  obtain ⟨n, hn⟩ := exists_nat_gt (20 * (t - s))
  set m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  set h : ℝ := (t - s) / m
  have hh_nn : 0 ≤ h := by positivity
  have hh_le : h ≤ 1 / 20 := by
    dsimp only [h]
    rw [div_le_iff₀ hm_pos]
    dsimp only [m]
    push_cast
    linarith
  let u : ℕ → ℝ := fun k ↦ s + (k : ℝ) * h
  have hu_mem : ∀ k ≤ m, u k ∈ Icc a b := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hkh : (k : ℝ) * h ≤ t - s := by
      dsimp only [h]; rw [← mul_div_assoc, div_le_iff₀ hm_pos]; nlinarith
    exact ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hh_nn], by linarith [ht.2]⟩
  have hstep : ∀ k ∈ Finset.range m, (1 / 2 : ℝ) * h ≤ g (u (k + 1)) - g (u k) := fun k hk ↦ by
    have hk_lt : k < m := Finset.mem_range.1 hk
    have hu1 := hu_mem k hk_lt.le
    have hu2 := hu_mem (k + 1) hk_lt
    have hu1' : u k ∈ Icc 0 φ.length := ⟨ha.1.trans hu1.1, hu1.2.trans hb.2⟩
    have hu2' : u (k + 1) ∈ Icc 0 φ.length := ⟨ha.1.trans hu2.1, hu2.2.trans hb.2⟩
    have hdu : u (k + 1) - u k = h := by dsimp only [u]; push_cast; ring
    have hgrow := radial_growth_step hL hH2 hlip hu1' hu2' (by linarith) (by linarith)
      (hball (u k) hu1)
    simpa only [g, v, projIcc_of_mem hL.le hu1', projIcc_of_mem hL.le hu2', hdu] using hgrow
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i ↦ g (u i)) m] at hsum
  have hu0 : u 0 = s := by simp [u]
  have hum : u m = t := by dsimp only [u, h]; field_simp [hm_pos.ne']; ring
  have hmul : (m : ℝ) * ((1 / 2 : ℝ) * h) = (1 / 2 : ℝ) * (t - s) := by
    dsimp only [h]; field_simp [hm_pos.ne']
  have hs' : s ∈ Icc 0 φ.length := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have ht' : t ∈ Icc 0 φ.length := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
  rw [hu0, hum, hmul] at hsum
  simpa only [g, v, projIcc_of_mem hL.le hs', projIcc_of_mem hL.le ht'] using hsum

private theorem norm_sq_sub_eq_integral_radial {φ : ArcLengthCurve 2} (hL : 0 < φ.length)
    (hH2 : φ.MemH2) {s t : ℝ} (hs : s ∈ Icc 0 φ.length) (ht : t ∈ Icc 0 φ.length) (hst : s ≤ t) :
    ‖φ t‖ ^ 2 - ‖φ s‖ ^ 2 =
      ∫ r in s..t, 2 * ⟪φ r, φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)⟫_ℝ := by
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)
  have hv_cont : Continuous v := (φ.tangentMap hL hH2).continuous.comp continuous_projIcc
  have hg_cont : Continuous (fun r ↦ 2 * ⟪φ r, v r⟫_ℝ) :=
    continuous_const.mul (φ.continuous.inner hv_cont)
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst
    (φ.continuous.norm.pow 2).continuousOn (fun r hr ↦ ?_) (hg_cont.intervalIntegrable s t)
  have hrIoo : r ∈ Ioo 0 φ.length := ⟨hs.1.trans_lt hr.1, hr.2.trans_le ht.2⟩
  have hdφ : HasDerivAt φ (v r) r := by
    simpa [v, projIcc_of_mem hL.le (Ioo_subset_Icc_self hrIoo)] using
      φ.hasDerivAt_of_memH2 hL hH2 hrIoo
  have hinner := HasDerivAt.inner ℝ hdφ hdφ
  have hfun : (fun x ↦ ⟪φ x, φ x⟫_ℝ) = (fun x ↦ ‖φ x‖ ^ 2) :=
    funext fun x ↦ real_inner_self_eq_norm_sq (φ x)
  rw [hfun] at hinner
  exact hinner.congr_deriv (by rw [real_inner_comm]; ring)

private theorem exists_exit_ball_of_three_hits {φ : ArcLengthCurve 2} (hL : 0 < φ.length)
    (hH2 : φ.MemH2)
    (hlip : ∀ (s : ℝ) (hs : s ∈ Icc 0 φ.length) (t : ℝ) (ht : t ∈ Icc 0 φ.length),
      ‖φ.tangentMap hL hH2 ⟨t, ht⟩ - φ.tangentMap hL hH2 ⟨s, hs⟩‖ ≤ (5 / 2 : ℝ) * |t - s|)
    {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ Icc 0 φ.length) (ht₃ : t₃ ∈ Icc 0 φ.length)
    (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (hr₁ : |‖φ t₁‖ - 1 / 10| ≤ 1 / 100000000)
    (hr₂ : |‖φ t₂‖ - 1 / 10| ≤ 1 / 100000000)
    (hr₃ : |‖φ t₃‖ - 1 / 10| ≤ 1 / 100000000)
    (hsep12 : (1 / 5000 : ℝ) < ‖φ t₂ - φ t₁‖)
    (hsep23 : (1 / 5000 : ℝ) < ‖φ t₃ - φ t₂‖) :
    ∃ u ∈ Icc t₁ t₃, (1 / 5 : ℝ) < ‖φ u‖ := by
  by_contra hstay
  push Not at hstay
  let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le r)
  let g : ℝ → ℝ := fun r ↦ 2 * ⟪φ r, v r⟫_ℝ
  have hg_cont : Continuous g :=
    continuous_const.mul
      (φ.continuous.inner ((φ.tangentMap hL hH2).continuous.comp continuous_projIcc))
  have ht₂ : t₂ ∈ Icc 0 φ.length := ⟨ht₁.1.trans h12.le, h23.le.trans ht₃.2⟩
  have hsq_close : ∀ {x : ℝ}, |‖φ x‖ - 1 / 10| ≤ 1 / 100000000 →
      |‖φ x‖ ^ 2 - 1 / 100| ≤ 3 / 1000000000 := fun {x} hx ↦ by
    have h1 := (abs_le.1 hx).1; have h2 := (abs_le.1 hx).2
    rw [abs_le]; constructor <;> nlinarith
  have hf1 := hsq_close hr₁; have hf2 := hsq_close hr₂; have hf3 := hsq_close hr₃
  rcases le_total 0 (g t₂) with hg_nn | hg_np
  · have hint : (1 / 4 : ℝ) * (t₃ - t₂) ^ 2 ≤ ‖φ t₃‖ ^ 2 - ‖φ t₂‖ ^ 2 := by
      rw [norm_sq_sub_eq_integral_radial hL hH2 ht₂ ht₃ h23.le]
      have hquad : ∫ r in t₂..t₃, (1 / 2 : ℝ) * (r - t₂) = (1 / 4 : ℝ) * (t₃ - t₂) ^ 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r ↦ (1 / 4 : ℝ) * (r - t₂) ^ 2) (f' := fun r ↦ (1 / 2 : ℝ) * (r - t₂))
          (fun r _ ↦ ((((hasDerivAt_id' r).sub_const t₂).fun_pow 2).const_mul
            (1 / 4 : ℝ)).congr_deriv (by ring))
          ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t₂ t₃)
        simpa using hftc
      rw [← hquad]
      refine intervalIntegral.integral_mono_on h23.le
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t₂ t₃)
        (hg_cont.intervalIntegrable t₂ t₃) fun r hr ↦ ?_
      have hrI : r ∈ Icc t₁ t₃ := ⟨h12.le.trans hr.1, hr.2⟩
      have hgr := radial_growth_on_ball hL hH2 hlip ht₁ ht₃ hstay
        ⟨h12.le, h23.le⟩ hrI hr.1
      have hgr' : (1 / 2 : ℝ) * (r - t₂) ≤ g r - g t₂ := by
        simpa only [g, v, projIcc_of_mem hL.le ht₂,
          projIcc_of_mem hL.le ⟨ht₁.1.trans hrI.1, hrI.2.trans ht₃.2⟩] using hgr
      linarith
    have hdiff_le : ‖φ t₃‖ ^ 2 - ‖φ t₂‖ ^ 2 ≤ 6 / 1000000000 := by
      linarith [(abs_le.1 hf3).2, (abs_le.1 hf2).1]
    have hdt : t₃ - t₂ ≤ 1 / 5000 := by nlinarith
    have hlip_φ : ‖φ t₃ - φ t₂‖ ≤ t₃ - t₂ := by
      simpa [abs_of_nonneg (sub_nonneg.2 h23.le)] using φ.norm_apply_sub_le t₂ t₃
    linarith
  · have hint : (1 / 4 : ℝ) * (t₂ - t₁) ^ 2 ≤ ‖φ t₁‖ ^ 2 - ‖φ t₂‖ ^ 2 := by
      have hneg := norm_sq_sub_eq_integral_radial hL hH2 ht₁ ht₂ h12.le
      have hquad : ∫ r in t₁..t₂, -(1 / 2 : ℝ) * (t₂ - r) = -(1 / 4 : ℝ) * (t₂ - t₁) ^ 2 := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun r ↦ (1 / 4 : ℝ) * (t₂ - r) ^ 2) (f' := fun r ↦ -(1 / 2 : ℝ) * (t₂ - r))
          (fun r _ ↦ ((((hasDerivAt_id' r).const_sub t₂).fun_pow 2).const_mul
            (1 / 4 : ℝ)).congr_deriv (by ring))
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable t₁ t₂)
        simpa using hftc
      have hmono : ∫ r in t₁..t₂, g r ≤ ∫ r in t₁..t₂, -(1 / 2 : ℝ) * (t₂ - r) := by
        refine intervalIntegral.integral_mono_on h12.le (hg_cont.intervalIntegrable t₁ t₂)
          ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable t₁ t₂)
          fun r hr ↦ ?_
        have hrI : r ∈ Icc t₁ t₃ := ⟨hr.1, hr.2.trans h23.le⟩
        have hgr := radial_growth_on_ball hL hH2 hlip ht₁ ht₃ hstay
          hrI ⟨h12.le, h23.le⟩ hr.2
        have hgr' : (1 / 2 : ℝ) * (t₂ - r) ≤ g t₂ - g r := by
          simpa only [g, v, projIcc_of_mem hL.le ht₂,
            projIcc_of_mem hL.le ⟨ht₁.1.trans hrI.1, hrI.2.trans ht₃.2⟩] using hgr
        linarith
      linarith
    have hdiff_le : ‖φ t₁‖ ^ 2 - ‖φ t₂‖ ^ 2 ≤ 6 / 1000000000 := by
      linarith [(abs_le.1 hf1).2, (abs_le.1 hf2).1]
    have hdt : t₂ - t₁ ≤ 1 / 5000 := by nlinarith
    have hlip_φ : ‖φ t₂ - φ t₁‖ ≤ t₂ - t₁ := by
      simpa [abs_of_nonneg (sub_nonneg.2 h12.le)] using φ.norm_apply_sub_le t₁ t₂
    linarith

private theorem circlePoints_contradiction {φ : ArcLengthCurve 2} (hH2 : φ.MemH2)
    (hlen_le : φ.length ≤ 64)
    (hdist : ∀ k : Fin 801, infDist (circlePt k) φ.curveImage ≤ 1 / 100000000)
    (hbad : ∀ t₀ ∈ Icc 0 φ.length, ∀ t₁ ∈ Icc 0 φ.length,
      ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
        Real.sqrt 6 * |t₁ - t₀|) : False := by
  have hex_t : ∀ k : Fin 801, ∃ t ∈ Icc 0 φ.length, ‖circlePt k - φ t‖ ≤ 1 / 100000000 := fun k ↦ by
    obtain ⟨y, hy_mem, hy_eq⟩ :=
      φ.isCompact_curveImage.exists_infDist_eq_dist φ.curveImage_nonempty (circlePt k)
    rw [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen] at hy_mem
    rcases hy_mem with ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [← dist_eq_norm, ← hy_eq]; exact hdist k⟩
  choose t ht_mem ht_close using hex_t
  have hsep : ∀ j k : Fin 801, j ≠ k → (1 / 5000 : ℝ) < ‖φ (t j) - φ (t k)‖ := fun j k hjk ↦ by
    have h1 := dist_circlePt_ge hjk
    have htri : ‖circlePt j - circlePt k‖ ≤
        ‖circlePt j - φ (t j)‖ + ‖φ (t j) - φ (t k)‖ + ‖circlePt k - φ (t k)‖ := by
      have hdecomp : circlePt j - circlePt k =
          (circlePt j - φ (t j)) + (φ (t j) - φ (t k)) - (circlePt k - φ (t k)) := by abel
      rw [hdecomp]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith [ht_close j, ht_close k]
  have hL : 0 < φ.length := by
    have h01 : (0 : Fin 801) ≠ 1 := by decide
    have h1 := hsep 0 1 h01
    have h2 : ‖φ (t 0) - φ (t 1)‖ ≤ φ.length := by
      refine (φ.norm_apply_sub_le (t 1) (t 0)).trans ?_
      rw [abs_le]; constructor <;> linarith [(ht_mem 0).1, (ht_mem 0).2, (ht_mem 1).1, (ht_mem 1).2]
    linarith
  have hlip : ∀ (s : ℝ) (hs : s ∈ Icc 0 φ.length) (r : ℝ) (hr : r ∈ Icc 0 φ.length),
      ‖φ.tangentMap hL hH2 ⟨r, hr⟩ - φ.tangentMap hL hH2 ⟨s, hs⟩‖ ≤ (5 / 2 : ℝ) * |r - s| := by
    intro s hs r hr
    rw [← φ.derivWithin_Icc_of_memH2 hL hH2 hs, ← φ.derivWithin_Icc_of_memH2 hL hH2 hr]
    refine (hbad s hs r hr).trans ?_
    have hsq6 : Real.sqrt 6 ≤ 5 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    exact mul_le_mul_of_nonneg_right hsq6 (abs_nonneg _)
  have ht_inj : Function.Injective t := fun j k hjk ↦ by
    by_contra hne
    have h1 := hsep j k hne
    rw [hjk, sub_self, norm_zero] at h1
    linarith
  let S : Finset ℝ := Finset.univ.image t
  have hScard : S.card = 801 := by
    rw [Finset.card_image_of_injective _ ht_inj, Finset.card_univ, Fintype.card_fin]
  let s : Fin 801 ↪o ℝ := S.orderEmbOfFin hScard
  have hs_idx : ∀ i : Fin 801, ∃ k : Fin 801, t k = s i := fun i ↦ by
    have hmem : s i ∈ S := Finset.orderEmbOfFin_mem S hScard i
    simpa [S] using hmem
  choose idx hidx using hs_idx
  have hs_mem : ∀ i : Fin 801, s i ∈ Icc 0 φ.length := fun i ↦ hidx i ▸ ht_mem (idx i)
  have hs_rad : ∀ i : Fin 801, |‖φ (s i)‖ - 1 / 10| ≤ 1 / 100000000 := fun i ↦ by
    rw [← hidx i, ← norm_circlePt (idx i)]
    exact (abs_norm_sub_norm_le (φ (t (idx i))) (circlePt (idx i))).trans (by
      rw [norm_sub_rev]; exact ht_close (idx i))
  have hs_sep : ∀ i j : Fin 801, i ≠ j → (1 / 5000 : ℝ) < ‖φ (s i) - φ (s j)‖ := fun i j hij ↦ by
    rw [← hidx i, ← hidx j]
    refine hsep (idx i) (idx j) fun heq ↦ hij ?_
    exact s.injective (by rw [← hidx i, ← hidx j, heq])
  let e : ℕ → ℝ := fun m ↦ if h : 2 * m < 801 then s ⟨2 * m, h⟩ else 0
  have hjump : ∀ m ∈ Finset.range 400, (19 / 100 : ℝ) ≤ e (m + 1) - e m := fun m hm ↦ by
    have hm_lt : m < 400 := Finset.mem_range.1 hm
    let i₀ : Fin 801 := ⟨2 * m, by omega⟩
    let i₁ : Fin 801 := ⟨2 * m + 1, by omega⟩
    let i₂ : Fin 801 := ⟨2 * m + 2, by omega⟩
    have h01 : s i₀ < s i₁ := s.strictMono (by simp [i₀, i₁])
    have h12 : s i₁ < s i₂ := s.strictMono (by simp [i₁, i₂])
    obtain ⟨u, hu, hu_norm⟩ := exists_exit_ball_of_three_hits hL hH2 hlip
      (hs_mem i₀) (hs_mem i₂) h01 h12 (hs_rad i₀) (hs_rad i₁) (hs_rad i₂)
      (hs_sep i₁ i₀ (by simp [Fin.ext_iff, i₀, i₁]))
      (hs_sep i₂ i₁ (by simp [Fin.ext_iff, i₁, i₂]))
    have hleft : (1 / 10 : ℝ) - 1 / 100000000 ≤ u - s i₀ := by
      have h1 : ‖φ u‖ - ‖φ (s i₀)‖ ≤ ‖φ u - φ (s i₀)‖ := norm_sub_norm_le _ _
      have h2 : ‖φ u - φ (s i₀)‖ ≤ u - s i₀ := by
        simpa [abs_of_nonneg (sub_nonneg.2 hu.1)] using φ.norm_apply_sub_le (s i₀) u
      linarith [(abs_le.1 (hs_rad i₀)).2]
    have hright : (1 / 10 : ℝ) - 1 / 100000000 ≤ s i₂ - u := by
      have h1 : ‖φ u‖ - ‖φ (s i₂)‖ ≤ ‖φ u - φ (s i₂)‖ := norm_sub_norm_le _ _
      have h2 : ‖φ u - φ (s i₂)‖ ≤ s i₂ - u := by
        simpa [abs_sub_comm u (s i₂), abs_of_nonneg (sub_nonneg.2 hu.2)] using
          φ.norm_apply_sub_le (s i₂) u
      linarith [(abs_le.1 (hs_rad i₂)).2]
    have he0 : e m = s i₀ := by
      simp only [e, show 2 * m < 801 by omega, ↓reduceDIte]; rfl
    have he1 : e (m + 1) = s i₂ := by
      simp only [e, show 2 * (m + 1) < 801 by omega, ↓reduceDIte]; rfl
    rw [he0, he1]; linarith
  have hsum := Finset.sum_le_sum hjump
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub e 400] at hsum
  have he0 : e 0 = s ⟨0, by omega⟩ := by simp only [e, show 2 * 0 < 801 by omega, ↓reduceDIte]
  have he400 : e 400 = s ⟨800, by omega⟩ := by
    simp only [e, show 2 * 400 < 801 by omega, ↓reduceDIte]
  rw [he0, he400] at hsum
  linarith [(hs_mem ⟨0, by omega⟩).1, (hs_mem ⟨800, by omega⟩).2]

/-! ### Main counterexample theorem -/

/-- **Counterexample to unadjusted Theorem 1.4 (`\label{1-1}`)**: On `ℝ²` with `801` equally
spaced points on the circle of radius `1/10`, each weighted by `10¹⁰`, every minimizer of
`ℰ_μ^{1,1,1}` violates the unadjusted derivative Lipschitz bound
`‖φ'(t₁) - φ'(t₀)‖ ≤ paperDerivLipschitzBound μ 1 1 1 * |t₁ - t₀|`. -/
theorem circlePoints_refutes_unadjusted_deriv_lipschitz :
    let r : ℝ := 1 / 10
    let pts : Fin 801 → EuclideanSpace ℝ (Fin 2) := fun k ↦
      WithLp.toLp 2 ![r * Real.cos (2 * Real.pi * (k : ℕ) / 801),
        r * Real.sin (2 * Real.pi * (k : ℕ) / 801)]
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (10000000000 : ℝ≥0∞) • ∑ k : Fin 801, Measure.dirac (pts k)
    IsFiniteMeasure μ ∧ IsCompact μ.support ∧ 0 < diam μ.support ∧
      ∃ φ : ArcLengthCurve 2, φ.MemH2 ∧
        IsMinOn (curvPenalizedEnergy μ 1 1 1) univ φ ∧
        ¬ (∀ t₀ ∈ Icc 0 φ.length, ∀ t₁ ∈ Icc 0 φ.length,
          ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
            paperDerivLipschitzBound μ 1 1 1 * |t₁ - t₀|) := by
  dsimp only
  have hpt_eq : ∀ k : Fin 801,
      WithLp.toLp 2 ![(1 / 10 : ℝ) * Real.cos (2 * Real.pi * (k : ℕ) / 801),
        (1 / 10 : ℝ) * Real.sin (2 * Real.pi * (k : ℕ) / 801)] = circlePt k := fun _ ↦ rfl
  simp_rw [hpt_eq]
  set ν : Measure (EuclideanSpace ℝ (Fin 2)) := ∑ k : Fin 801, Measure.dirac (circlePt k)
  set μ : Measure (EuclideanSpace ℝ (Fin 2)) := (10000000000 : ℝ≥0∞) • ν
  have hfin_ν : ν univ < ⊤ := by
    dsimp only [ν]
    exact sum_dirac_univ_lt_top Finset.univ circlePt
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [show μ = (10000000000 : ℝ≥0∞) • ν from rfl, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp) hfin_ν⟩
  have hsupp_eq : μ.support = range circlePt := by
    simp only [μ, ν]
    rw [Measure.support_smul_measure _ _ (by norm_num), support_sum_dirac, Finset.coe_univ,
      image_univ]
  have hsupp_cpt : IsCompact μ.support := by rw [hsupp_eq]; exact (finite_range circlePt).isCompact
  have hdiam_pos : 0 < diam μ.support := by
    have h01 : (0 : Fin 801) ≠ 1 := by decide
    have hd : (1 / 2500 : ℝ) ≤ dist (circlePt 0) (circlePt 1) := by
      rw [dist_eq_norm]; exact dist_circlePt_ge h01
    have hle : dist (circlePt 0) (circlePt 1) ≤ diam μ.support :=
      dist_le_diam_of_mem hsupp_cpt.isBounded
        (by rw [hsupp_eq]; exact mem_range_self 0) (by rw [hsupp_eq]; exact mem_range_self 1)
    linarith
  have hr_pos : (0 : ℝ) < 1 / 10 := by norm_num
  let ψ := circleCurve (1 / 10) hr_pos
  have hc_toReal : (10000000000 : ℝ≥0∞).toReal = (10000000000 : ℝ) := by norm_num
  have hint_eval : ∀ χ : ArcLengthCurve 2,
      ∫ x, infDist x χ.curveImage ^ (1 : ℝ) ∂μ =
        10000000000 * ∑ k : Fin 801, infDist (circlePt k) χ.curveImage := fun χ ↦ by
    rw [show μ = (10000000000 : ℝ≥0∞) • ν from rfl, integral_smul_measure, smul_eq_mul,
      hc_toReal]
    simp only [Real.rpow_one, ν]
    rw [integral_sum_dirac Finset.univ circlePt (fun x ↦ infDist x χ.curveImage)]
  have hp_mem : ∀ k : Fin 801, circlePt k ∈ ψ.curveImage := fun k ↦ by
    let tk : ℝ := (2 * Real.pi * (k : ℕ) / 801) * (1 / 10)
    have htk : tk ∈ Icc 0 (2 * Real.pi * (1 / 10)) := by
      refine ⟨by positivity, ?_⟩
      have hk : ((k : ℕ) : ℝ) ≤ 801 := by exact_mod_cast k.isLt.le
      dsimp only [tk]
      nlinarith [Real.pi_pos]
    rw [ArcLengthCurve.curveImage_def, ← ψ.length_eq_domainLen, circleCurve_length]
    refine ⟨tk, htk, ?_⟩
    rw [circleCurve_apply_of_mem (1 / 10) hr_pos htk]
    have hdiv : tk / (1 / 10 : ℝ) = 2 * Real.pi * (k : ℕ) / 801 := by dsimp only [tk]; ring
    rw [circleRaw, hdiv]
    simp [circlePt]
  have hψ_le : curvPenalizedEnergy μ 1 1 1 ψ ≤ ((64 : ℝ) : EReal) := by
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ (memH2_circleCurve (1 / 10) hr_pos),
      avgDistCurveEnergy_def, hint_eval ψ, circleCurve_length,
      curvatureSqIntegral_circleCurve (1 / 10) hr_pos, EReal.coe_le_coe_iff]
    have hsum0 : ∑ k : Fin 801, infDist (circlePt k) ψ.curveImage = 0 :=
      Finset.sum_eq_zero fun k _ ↦ infDist_zero_of_mem (hp_mem k)
    rw [hsum0]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    linarith
  obtain ⟨φ, hφ_H2, hmin⟩ := exists_isMinOn_curvPenalizedEnergy hsupp_cpt zero_lt_one zero_lt_one
    le_rfl
  refine ⟨hfin, hsupp_cpt, hdiam_pos, φ, hφ_H2, hmin, fun hbad ↦ ?_⟩
  have hφ_le := (hmin (mem_univ ψ)).trans hψ_le
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2, avgDistCurveEnergy_def, hint_eval φ,
    EReal.coe_le_coe_iff] at hφ_le
  have hsum_nn : 0 ≤ ∑ k : Fin 801, infDist (circlePt k) φ.curveImage :=
    Finset.sum_nonneg fun _ _ ↦ infDist_nonneg
  have hlen_le : φ.length ≤ 64 := by linarith [φ.curvatureSqIntegral_nonneg]
  have hdist_pt : ∀ k : Fin 801, infDist (circlePt k) φ.curveImage ≤ 1 / 100000000 := fun k ↦ by
    have hle_sum : infDist (circlePt k) φ.curveImage ≤
        ∑ j : Fin 801, infDist (circlePt j) φ.curveImage :=
      Finset.single_le_sum (f := fun j ↦ infDist (circlePt j) φ.curveImage)
        (fun _ _ ↦ infDist_nonneg) (Finset.mem_univ k)
    linarith [φ.length_nonneg, φ.curvatureSqIntegral_nonneg]
  have hbound_eq : paperDerivLipschitzBound μ 1 1 1 = Real.sqrt 6 := by
    rw [paperDerivLipschitzBound_def]
    norm_num
  rw [hbound_eq] at hbad
  exact circlePoints_contradiction hφ_H2 hlen_le hdist_pt hbad

end Papers.arxiv_2012_14532
