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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Spatial Homothety Scaling (`\eqref{scale}`)

Homothety rescaling `φ_r(t) := r • φ(t / r)` (`r > 0`) of arc-length curves, energies,
minimizers, and the derivative Lipschitz constant `derivLipschitzBound` from Section 3.1 of
`arXiv:2012.14532v1`:

1. **Curve rescaling (`ArcLengthCurve.scale`)**: Preserves unit speed and `H²` regularity,
   scales length by `r` (`ArcLengthCurve.scale_length`), and scales squared curvature by `r⁻¹`
   (`ArcLengthCurve.curvatureSqIntegral_scale`).
2. **Energy and minimizer covariance**: Under spatial pushforward `μ.map (r • ·)`,
   `ℰ_{μ.map (r • ·)}^{r^{p-1} λ, r^{p+1} ε, p}(φ_r) = r^p ℰ_μ^{λ, ε, p}(φ)`
   (`curvPenalizedEnergy_map_smul_scale`, `isMinOn_map_smul_scale`).
3. **Lipschitz constant covariance (`\eqref{scale}`)**: `Y_r = r⁻¹ Y` holds for
   `paperDerivLipschitzBound` and `derivLipschitzBound` under `(r^{p-1} λ, r^{p+1} ε)` on
   `μ.map (r • ·)` (`paperDerivLipschitzBound_scale`, `derivLipschitzBound_scale`), and under
   `(r^{p-d-1} λ, r^{p-d+1} ε)` on the rescaled measure `r^{-d} • μ.map (r • ·)`
   (`derivLipschitzBound_rescaled_scale`, with counterexample
   `twoPointProb_refutes_unadjusted_scale`), under standard Lean axioms (`propext`,
   `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2012.14532».ArcLengthCurve.scale`: spatial homothety `φ_r(t) = r • φ(t / r)`.
- `Papers.«arxiv-2012.14532».ArcLengthCurve.memH2_scale_iff` and
  `ArcLengthCurve.curvatureSqIntegral_scale`: `H²` invariance and curvature scaling.
- `Papers.«arxiv-2012.14532».curvPenalizedEnergy_map_smul_scale` and
  `isMinOn_map_smul_scale`: energy and minimizer covariance.
- `Papers.«arxiv-2012.14532».paperDerivLipschitzBound_scale`, `derivLipschitzBound_scale`,
  `derivLipschitzBound_rescaled_scale`, and `twoPointProb_refutes_unadjusted_scale`: scaling
  covariance `\eqref{scale}` of the derivative Lipschitz constant.

## Source correspondence

- `curve-pen-arXiv.tex`, homothety scaling (`\eqref{scale}`, lines 1869–1913)

## Formalization notes

- In lines 1880–1908, the pushforward `T_# μ = μ.map (r • ·)` scales the `L^p` distance term by
  `r^p` (yielding `λ_r = r^{p-1} λ`, `ε_r = r^{p+1} ε`), whereas the factor `r^{p-d}`
  (`λ_r = r^{p-d-1} λ`, `ε_r = r^{p-d+1} ε`) corresponds to the rescaled measure `r^{-d} T_# μ`
  and requires the total-mass factor in `derivLipschitzBound`
  (`twoPointProb_refutes_unadjusted_scale`).
  See `Papers/arxiv-2012.14532/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology ContDiff

/-! ### Private derivative scaling helpers -/

private theorem deriv_const_smul_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) (f : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ c • f s) t = c • deriv f t := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (hf.hasDerivAt.const_smul c).deriv
  · have hg : ¬ DifferentiableAt ℝ (fun s ↦ c • f s) t := fun hd ↦ hf (by
      exact (funext fun s ↦ inv_smul_smul₀ hc (f s)) ▸ hd.const_smul c⁻¹)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, smul_zero]

private theorem deriv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    deriv (fun s ↦ f (a * s + b)) t = a • deriv f (a * t + b) := by
  by_cases hf : DifferentiableAt ℝ f (a * t + b)
  · exact (hf.hasDerivAt.scomp t ((((hasDerivAt_id' t).const_mul a).add_const b).congr_deriv
      (mul_one a))).deriv
  · have hg : ¬ DifferentiableAt ℝ (fun s ↦ f (a * s + b)) t := fun hd ↦ hf (by
      have hlin := (((hasDerivAt_id' (a * t + b)).sub_const b).const_mul a⁻¹).congr_deriv
        (mul_one a⁻¹)
      have hd' : HasDerivAt (fun s ↦ f (a * s + b))
          (deriv (fun s ↦ f (a * s + b)) t) (a⁻¹ * (a * t + b - b)) := by
        simpa [add_sub_cancel_right, inv_mul_cancel_left₀ ha] using hd.hasDerivAt
      have hcomp := hd'.scomp (a * t + b) hlin
      rw [show (fun s ↦ f (a * s + b)) ∘ (fun u ↦ a⁻¹ * (u - b)) = f from
        funext fun u ↦ by simp [mul_inv_cancel_left₀ ha]] at hcomp
      exact hcomp.differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hg, smul_zero]

private theorem deriv_scale_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) (f : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ r • f (s / r)) t = deriv f (t / r) := by
  rw [deriv_const_smul_of_ne hr, show (fun s ↦ f (s / r)) = fun s ↦ f (r⁻¹ * s + 0) from
    funext fun s ↦ by ring_nf, deriv_comp_affine f (inv_ne_zero hr) 0 t,
    smul_smul, mul_inv_cancel₀ hr, one_smul]; ring_nf

/-! ### Homothety scaling (`\eqref{scale}`, lines 1869–1913) -/

/-- Spatial homothety scaling `φ_r(t) := r • φ(t / r)` on `[0, r L(φ)]` for `r > 0` (line 1877). -/
noncomputable def ArcLengthCurve.scale {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : ArcLengthCurve d where
  domainLen := r * φ.domainLen
  domainLen_nonneg := mul_nonneg hr.le φ.domainLen_nonneg
  toFun t := r • φ (t / r)
  eq_projIcc t := by
    congr 1; rw [φ.eq_projIcc (t / r), φ.eq_projIcc]; congr 1
    have hnn := mul_nonneg hr.le φ.domainLen_nonneg
    have h_eq : (projIcc 0 (r * φ.domainLen) hnn t : ℝ) / r =
        (projIcc 0 φ.domainLen φ.domainLen_nonneg (t / r) : ℝ) := by
      rcases le_total t 0 with ht0 | ht0
      · rw [projIcc_of_le_left hnn ht0, zero_div,
          projIcc_of_le_left φ.domainLen_nonneg (div_nonpos_of_nonpos_of_nonneg ht0 hr.le)]
      · rcases le_total (r * φ.domainLen) t with htL | htL
        · rw [projIcc_of_right_le hnn htL, mul_div_cancel_left₀ _ hr.ne',
            projIcc_of_right_le φ.domainLen_nonneg ((le_div_iff₀ hr).2 (by linarith))]
        · rw [projIcc_of_mem hnn ⟨ht0, htL⟩, projIcc_of_mem φ.domainLen_nonneg
            ⟨div_nonneg ht0 hr.le, (div_le_iff₀ hr).2 (by linarith)⟩]
    rw [h_eq, projIcc_of_mem φ.domainLen_nonneg (projIcc 0 φ.domainLen _ (t / r)).2]
  lipschitzOn := ⟨1, fun s _ t _ ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h1 := φ.norm_apply_sub_le (t / r) (s / r)
    rw [← sub_div, abs_div, abs_of_pos hr] at h1
    exact (mul_le_mul_of_nonneg_left h1 hr.le).trans_eq (mul_div_cancel₀ _ hr.ne')⟩
  unit_speed := by
    have hmap : QuasiMeasurePreserving (fun t : ℝ ↦ t / r) volume volume := by
      have h1 : (fun t : ℝ ↦ t / r) = (r⁻¹ • ·) := funext fun t ↦ by simp [div_eq_inv_mul]
      rw [h1]
      exact Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hr.ne')
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hmap.ae ((ae_restrict_iff' measurableSet_Ioo).1 φ.unit_speed)] with t ht hm
    rw [show (fun s : ℝ ↦ r • φ (s / r)) = fun s ↦ r • (φ : ℝ → _) (s / r) from rfl,
      deriv_scale_fun hr.ne' φ t, ht ⟨div_pos hm.1 hr, (div_lt_iff₀ hr).2 (by linarith [hm.2])⟩]

@[simp] theorem ArcLengthCurve.scale_domainLen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : (φ.scale r hr).domainLen = r * φ.domainLen := by rfl

@[simp] theorem ArcLengthCurve.scale_length {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : (φ.scale r hr).length = r * φ.length := by
  rw [ArcLengthCurve.length_eq_domainLen, ArcLengthCurve.scale_domainLen,
    ArcLengthCurve.length_eq_domainLen]

@[simp] theorem ArcLengthCurve.scale_apply {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) (t : ℝ) : φ.scale r hr t = r • φ (t / r) := by rfl

@[simp] theorem ArcLengthCurve.scale_inv_scale {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : (φ.scale r hr).scale r⁻¹ (inv_pos.2 hr) = φ :=
  ArcLengthCurve.ext_on (by simp [inv_mul_cancel_left₀ hr.ne']) fun t _ ↦ by
    simp [div_inv_eq_mul, mul_div_cancel_right₀ _ hr.ne', inv_smul_smul₀ hr.ne']

@[simp] theorem ArcLengthCurve.scale_curveImage {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : (φ.scale r hr).curveImage = (fun x ↦ r • x) '' φ.curveImage := by
  ext y; simp only [ArcLengthCurve.curveImage_def, ArcLengthCurve.scale_domainLen, mem_image,
    ArcLengthCurve.scale_apply]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨φ (t / r), ⟨t / r,
    ⟨div_nonneg ht.1 hr.le, (div_le_iff₀ hr).2 (by linarith [ht.2])⟩, rfl⟩, h⟩, ?_⟩
  rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact ⟨r * s, ⟨mul_nonneg hr.le hs.1, mul_le_mul_of_nonneg_left hs.2 hr.le⟩,
    by rw [mul_div_cancel_left₀ _ hr.ne']⟩

private theorem ArcLengthCurve.memH2_scale_of_memH2 {d : ℕ} {r : ℝ} (hr : 0 < r)
    {φ : ArcLengthCurve d} (hH2 : φ.MemH2) : (φ.scale r hr).MemH2 := by
  rw [ArcLengthCurve.memH2_def, ArcLengthCurve.scale_length]; intro hrL i
  have hL : 0 < φ.length := pos_of_mul_pos_right hrL hr.le
  have : IsFiniteMeasure (volume.restrict (Ioo 0 (r * φ.length))) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  let u := φ.wkpCoord hL hH2 i
  let v₁ : ℝ → ℝ := fun t ↦ W1p.value (Wkp.lowerOrder 1 u) t
  let v₂ : ℝ → ℝ := fun t ↦ W1p.gradient (Wkp.lowerOrder 1 u) t
  let v₃ : ℝ → ℝ := fun t ↦ W1p.gradient (Wkp.derivW1pL 0 φ.length 2 u) t
  have himg : (fun t : ℝ ↦ r⁻¹ * t + 0) '' Icc 0 (r * φ.length) ⊆ Icc 0 φ.length := by
    rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [add_zero, inv_mul_eq_div]
    exact ⟨div_nonneg ht.1 hr.le, (div_le_iff₀ hr).2 (by linarith [ht.2])⟩
  have hmaps : MapsTo (fun t : ℝ ↦ r⁻¹ * t + 0) (Ioo 0 (r * φ.length)) (Ioo 0 φ.length) :=
    fun t ht ↦ by dsimp only; rw [add_zero, inv_mul_eq_div]; exact
      ⟨div_pos ht.1 hr, (div_lt_iff₀ hr).2 (by linarith [ht.2])⟩
  have hm₁ : MemLp (fun t ↦ v₁ (r⁻¹ * t + 0)) 2 (volume.restrict (Ioo 0 (r * φ.length))) :=
    memLp_two_comp_affine_Ioo (inv_ne_zero hr.ne') (mul_nonneg hr.le hL.le) hL.le himg (Lp.memLp _)
  have hm₂ : MemLp (fun t ↦ v₂ (r⁻¹ * t + 0)) 2 (volume.restrict (Ioo 0 (r * φ.length))) :=
    memLp_two_comp_affine_Ioo (inv_ne_zero hr.ne') (mul_nonneg hr.le hL.le) hL.le himg (Lp.memLp _)
  have hm₃ : MemLp (fun t ↦ r⁻¹ * v₃ (r⁻¹ * t + 0)) 2
      (volume.restrict (Ioo 0 (r * φ.length))) :=
    (memLp_two_comp_affine_Ioo (inv_ne_zero hr.ne') (mul_nonneg hr.le hL.le) hL.le himg
      (Lp.memLp _)).const_mul r⁻¹
  have hd₁ : HasWeakLineDerivOn volume ⟨Ioo 0 (r * φ.length), isOpen_Ioo⟩
      (fun t ↦ r * v₁ (r⁻¹ * t + 0)) (fun t ↦ r * (r⁻¹ * v₂ (r⁻¹ * t + 0))) 1 := by
    have hd₁_orig : HasWeakLineDerivOn volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩ v₁ v₂ 1 := by
      simpa [v₁, v₂] using (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn 1
    have h0 := hasWeakLineDerivOn_comp_affine (Ω₁ := ⟨Ioo 0 (r * φ.length), isOpen_Ioo⟩)
      (Ω₂ := ⟨Ioo 0 φ.length, isOpen_Ioo⟩) (a := r⁻¹) (b := 0) (inv_ne_zero hr.ne') hmaps hd₁_orig
      (IntegrableOn.locallyIntegrableOn (hm₁.integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn ((hm₂.const_mul r⁻¹).integrable one_le_two))
    simpa only [Pi.smul_def, smul_eq_mul] using h0.const_smul r
  have hd₂ : HasWeakLineDerivOn volume ⟨Ioo 0 (r * φ.length), isOpen_Ioo⟩
      (fun t ↦ r * (r⁻¹ * v₂ (r⁻¹ * t + 0)))
      (fun t ↦ r * (r⁻¹ * (r⁻¹ * v₃ (r⁻¹ * t + 0)))) 1 := by
    have hd₂_orig : HasWeakLineDerivOn volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩ v₂ v₃ 1 := by
      have h0 := (W1p.hasWeakFDerivOn (Wkp.derivW1pL 0 φ.length 2 u)).hasWeakLineDerivOn 1
      rw [Wkp.value_derivW1pL] at h0; simpa [v₂, v₃] using h0
    have haff := hasWeakLineDerivOn_comp_affine (Ω₁ := ⟨Ioo 0 (r * φ.length), isOpen_Ioo⟩)
      (Ω₂ := ⟨Ioo 0 φ.length, isOpen_Ioo⟩) (a := r⁻¹) (b := 0) (inv_ne_zero hr.ne') hmaps hd₂_orig
      (IntegrableOn.locallyIntegrableOn (hm₂.integrable one_le_two))
      (IntegrableOn.locallyIntegrableOn (hm₃.integrable one_le_two))
    simpa only [Pi.smul_def, smul_eq_mul] using (haff.const_smul r⁻¹).const_smul r
  obtain ⟨w, hw_val, -, -⟩ := Wkp.exists_two_of_hasWeakLineDerivOn
    (hm₁.const_mul r) ((hm₂.const_mul r⁻¹).const_mul r) ((hm₃.const_mul r⁻¹).const_mul r) hd₁ hd₂
  have hu_ae := φ.value_wkpCoord_ae hL hH2 i; rw [Wkp.value_succ, Wkp.value_one] at hu_ae
  refine ⟨w, hw_val.trans (((qmp_affine_Ioo (inv_ne_zero hr.ne') hmaps).ae hu_ae).mono
    fun t ht ↦ ?_)⟩
  dsimp only [v₁] at ht ⊢
  rw [ht, add_zero, inv_mul_eq_div, ArcLengthCurve.scale_apply, PiLp.smul_apply, smul_eq_mul]

@[simp] theorem ArcLengthCurve.memH2_scale_iff {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : (φ.scale r hr).MemH2 ↔ φ.MemH2 :=
  ⟨fun h ↦ by simpa using ArcLengthCurve.memH2_scale_of_memH2 (inv_pos.2 hr) h,
    ArcLengthCurve.memH2_scale_of_memH2 hr⟩

theorem ArcLengthCurve.curvatureSqIntegral_scale {d : ℕ} (r : ℝ) (hr : 0 < r)
    (φ : ArcLengthCurve d) : (φ.scale r hr).curvatureSqIntegral = r⁻¹ * φ.curvatureSqIntegral := by
  have hd1 : ∀ s : ℝ, deriv (φ.scale r hr) s = deriv φ (s / r) := fun s ↦ by
    rw [show (φ.scale r hr : ℝ → EuclideanSpace ℝ (Fin d)) = fun w ↦ r • φ (w / r) from
      funext (ArcLengthCurve.scale_apply r hr φ)]
    exact deriv_scale_fun hr.ne' φ s
  have hcurv : ∀ t : ℝ, (φ.scale r hr).curvatureVec t = r⁻¹ • φ.curvatureVec (t / r) := fun t ↦ by
    rw [ArcLengthCurve.curvatureVec_def, ArcLengthCurve.curvatureVec_def]; simp_rw [hd1]
    rw [show (fun s ↦ ‖deriv φ (s / r)‖⁻¹ • deriv φ (s / r)) =
        fun s ↦ (fun u ↦ ‖deriv φ u‖⁻¹ • deriv φ u) (r⁻¹ * s + 0) from funext fun s ↦ by ring_nf,
      deriv_comp_affine (fun u ↦ ‖deriv φ u‖⁻¹ • deriv φ u) (inv_ne_zero hr.ne') 0 t]; ring_nf
  rw [ArcLengthCurve.curvatureSqIntegral_def, ArcLengthCurve.curvatureSqIntegral_def,
    ArcLengthCurve.scale_length, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (mul_nonneg hr.le φ.length_nonneg),
    ← intervalIntegral.integral_of_le φ.length_nonneg]
  simp_rw [hcurv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr), mul_pow]
  rw [intervalIntegral.integral_const_mul,
    show (fun t ↦ ‖φ.curvatureVec (t / r)‖ ^ 2) = fun t ↦ ‖φ.curvatureVec (r⁻¹ * t)‖ ^ 2 from
      funext fun t ↦ by ring_nf,
    intervalIntegral.integral_comp_mul_left (fun u ↦ ‖φ.curvatureVec u‖ ^ 2)
      (inv_ne_zero hr.ne'), mul_zero, inv_mul_cancel_left₀ hr.ne', smul_eq_mul, inv_inv]
  field_simp [hr.ne']

/-- Scaling of `supportDoubleDiam` under spatial homothety `x ↦ r • x` (`r > 0`). -/
theorem supportDoubleDiam_map_smul {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hsupp : IsCompact μ.support) {r : ℝ} (hr : 0 < r) :
    supportDoubleDiam (μ.map (fun x ↦ r • x)) = r * supportDoubleDiam μ := by
  let T : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun x ↦ r • x, invFun := fun x ↦ r⁻¹ • x,
      left_inv := inv_smul_smul₀ hr.ne', right_inv := smul_inv_smul₀ hr.ne',
      continuous_toFun := continuous_const_smul r, continuous_invFun := continuous_const_smul r⁻¹ }
  have hsupp_map : (Measure.map (fun x ↦ r • x) μ).support = T '' μ.support :=
    Measure.support_map_homeomorph μ T
  have hdiam_eq : diam (T '' μ.support) = r * diam μ.support := by
    rcases eq_empty_or_nonempty μ.support with hemp | _
    · simp [hemp]
    · have hb_map : Bornology.IsBounded (T '' μ.support) := (hsupp.image T.continuous).isBounded
      refine le_antisymm (diam_le_of_forall_dist_le (mul_nonneg hr.le diam_nonneg) ?_) ?_
      · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        change dist (r • x) (r • y) ≤ r * diam μ.support
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hsupp.isBounded hx hy) hr.le
      · rw [← le_div_iff₀' hr]
        refine diam_le_of_forall_dist_le (div_nonneg diam_nonneg hr.le) fun x hx y hy ↦ ?_
        rw [le_div_iff₀' hr, show r * dist x y = dist (T x) (T y) from by
          change r * dist x y = dist (r • x) (r • y)
          rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]]
        exact dist_le_diam_of_mem hb_map (mem_image_of_mem T hx) (mem_image_of_mem T hy)
  rw [supportDoubleDiam_def, supportDoubleDiam_def, hsupp_map, hdiam_eq]; ring

private theorem infDist_smul_image {d : ℕ} {r : ℝ} (hr : 0 < r)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSne : S.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    infDist (r • x) ((fun z ↦ r • z) '' S) = r * infDist x S := by
  refine le_antisymm ?_ ?_
  · rw [← inv_mul_le_iff₀ hr]; refine (le_infDist hSne).2 fun z hz ↦ ?_; rw [inv_mul_le_iff₀ hr]
    have h1 := infDist_le_dist_of_mem (x := r • x) (mem_image_of_mem (fun z ↦ r • z) hz)
    rwa [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr] at h1
  · refine (le_infDist (hSne.image _)).2 ?_; rintro _ ⟨z, hz, rfl⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (x := x) hz) hr.le

/-- Scaling covariance of `ℰ_μ^{λ,ε,p}` under the spatial pushforward `μ.map (r • ·)`:
`ℰ_{T_# μ}^{r^{p-1} λ, r^{p+1} ε, p}(φ_r) = r^p ℰ_μ^{λ, ε, p}(φ)`. -/
theorem curvPenalizedEnergy_map_smul_scale {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {r lam eps p : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    (φ : ArcLengthCurve d) :
    curvPenalizedEnergy (μ.map (fun x ↦ r • x)) (r ^ (p - 1) * lam) (r ^ (p + 1) * eps) p
        (φ.scale r hr) = ((r ^ p : ℝ) : EReal) * curvPenalizedEnergy μ lam eps p φ := by
  by_cases h : φ.MemH2
  · have hs : (φ.scale r hr).MemH2 := (φ.memH2_scale_iff r hr).2 h
    have hint_map : ∫ y, infDist y ((fun z ↦ r • z) '' φ.curveImage) ^ p ∂(μ.map (fun x ↦ r • x)) =
        r ^ p * ∫ x, infDist x φ.curveImage ^ p ∂μ := by
      rw [integral_map (continuous_const_smul r).measurable.aemeasurable
        (((continuous_infDist_pt _).rpow_const fun _ ↦ Or.inr hp).aestronglyMeasurable)]
      simp_rw [infDist_smul_image hr φ.curveImage_nonempty, Real.mul_rpow hr.le infDist_nonneg]
      exact integral_const_mul _ _
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hs, curvPenalizedEnergy_of_memH2 _ _ _ _ h,
      ← EReal.coe_mul, EReal.coe_eq_coe_iff, avgDistCurveEnergy_def, avgDistCurveEnergy_def,
      ArcLengthCurve.scale_curveImage, ArcLengthCurve.scale_length,
      ArcLengthCurve.curvatureSqIntegral_scale, hint_map]
    have hp1 : r ^ (p - 1) * r = r ^ p := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    have hp2 : r ^ (p + 1) * r⁻¹ = r ^ p := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hr, show p + 1 + -1 = p by ring]
    calc r ^ p * ∫ x, infDist x φ.curveImage ^ p ∂μ + r ^ (p - 1) * lam * (r * φ.length) +
          r ^ (p + 1) * eps * (r⁻¹ * φ.curvatureSqIntegral)
        = r ^ p * ∫ x, infDist x φ.curveImage ^ p ∂μ + (r ^ (p - 1) * r) * (lam * φ.length) +
            (r ^ (p + 1) * r⁻¹) * (eps * φ.curvatureSqIntegral) := by ring
      _ = r ^ p * ((∫ x, infDist x φ.curveImage ^ p ∂μ) + lam * φ.length +
            eps * φ.curvatureSqIntegral) := by rw [hp1, hp2]; ring
  · have hns : ¬ (φ.scale r hr).MemH2 := by rwa [ArcLengthCurve.memH2_scale_iff]
    rw [curvPenalizedEnergy_of_not_memH2 _ _ _ _ hns, curvPenalizedEnergy_of_not_memH2 _ _ _ _ h,
      EReal.coe_mul_top_of_pos (Real.rpow_pos_of_pos hr p)]

/-- Minimizer covariance under spatial homothety: if `φ` minimizes `ℰ_μ^{λ,ε,p}`, then
`φ.scale r hr` minimizes `ℰ_{μ.map (r • ·)}^{r^{p-1} λ, r^{p+1} ε, p}` (lines 1898–1899). -/
theorem isMinOn_map_smul_scale {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {r lam eps p : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ) :
    IsMinOn (curvPenalizedEnergy (μ.map (fun x ↦ r • x)) (r ^ (p - 1) * lam)
      (r ^ (p + 1) * eps) p) univ (φ.scale r hr) := by
  rw [isMinOn_iff] at hmin ⊢; intro ψ _
  let ψ₀ := ψ.scale r⁻¹ (inv_pos.2 hr)
  have hψ_eq : ψ₀.scale r hr = ψ := by
    refine ArcLengthCurve.ext_on (by simp [ψ₀, mul_inv_cancel_left₀ hr.ne']) fun t _ ↦ ?_
    simp [ψ₀, div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hr.ne', smul_smul, mul_inv_cancel₀ hr.ne']
  rw [curvPenalizedEnergy_map_smul_scale μ hr hp φ, ← hψ_eq,
    curvPenalizedEnergy_map_smul_scale μ hr hp ψ₀]
  exact mul_le_mul_of_nonneg_left (hmin ψ₀ (mem_univ ψ₀))
    (EReal.coe_nonneg.2 (Real.rpow_nonneg hr.le _))

private theorem sqrt_derivBound_scale {r k D M lam eps p : ℝ} (hr : 0 < r) (hD : 0 ≤ D) :
    Real.sqrt (2 * (2 * (p * (r * D) ^ (p - 1) * (r ^ k * M)) + r ^ (p + k - 1) * lam) /
        (r ^ (p + k + 1) * eps)) =
      r⁻¹ * Real.sqrt (2 * (2 * (p * D ^ (p - 1) * M) + lam) / eps) := by
  rw [Real.mul_rpow hr.le hD]
  have hprod : r ^ (p - 1) * r ^ k = r ^ (p + k - 1) := by rw [← Real.rpow_add hr]; congr 1; ring
  have hrp : r ^ (p + k + 1) = r ^ (p + k - 1) * r ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; ring
  have harg : 2 * (2 * (p * (r ^ (p - 1) * D ^ (p - 1)) * (r ^ k * M)) +
        r ^ (p + k - 1) * lam) / (r ^ (p + k + 1) * eps) =
      r⁻¹ ^ 2 * (2 * (2 * (p * D ^ (p - 1) * M) + lam) / eps) := by
    rw [show p * (r ^ (p - 1) * D ^ (p - 1)) * (r ^ k * M) =
        r ^ (p + k - 1) * (p * D ^ (p - 1) * M) by rw [← hprod]; ring, hrp]
    have hne : r ^ (p + k - 1) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hr.ne', hne]
  rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.2 hr).le]

/-- Homothety scaling covariance `\eqref{scale}` for `paperDerivLipschitzBound` under the true
pushforward parameters `(r ^ (p - 1) * lam, r ^ (p + 1) * eps)`. -/
theorem paperDerivLipschitzBound_scale {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hsupp : IsCompact μ.support)
    {r lam eps p : ℝ} (hr : 0 < r) :
    paperDerivLipschitzBound (μ.map (fun x ↦ r • x)) (r ^ (p - 1) * lam) (r ^ (p + 1) * eps) p =
      r⁻¹ * paperDerivLipschitzBound μ lam eps p := by
  rw [paperDerivLipschitzBound_def, paperDerivLipschitzBound_def,
    supportDoubleDiam_map_smul μ hsupp hr]
  simpa [sub_eq_add_neg, add_assoc] using sqrt_derivBound_scale (k := 0) (M := 1) (lam := lam)
    (eps := eps) (p := p) hr (by rw [supportDoubleDiam_def]; positivity)

/-- Homothety scaling covariance for `derivLipschitzBound` under the pushforward
`μ.map (r • ·)` and `(r ^ (p - 1) * lam, r ^ (p + 1) * eps)`. -/
theorem derivLipschitzBound_scale {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hsupp : IsCompact μ.support)
    {r lam eps p : ℝ} (hr : 0 < r) :
    derivLipschitzBound (μ.map (fun x ↦ r • x)) (r ^ (p - 1) * lam) (r ^ (p + 1) * eps) p =
      r⁻¹ * derivLipschitzBound μ lam eps p := by
  have huniv : (μ.map (fun x ↦ r • x)).real univ = μ.real univ := by
    rw [measureReal_def, Measure.map_apply (continuous_const_smul r).measurable MeasurableSet.univ,
      preimage_univ, ← measureReal_def]
  rw [derivLipschitzBound_def, derivLipschitzBound_def, huniv,
    supportDoubleDiam_map_smul μ hsupp hr]
  simpa [sub_eq_add_neg, add_assoc] using sqrt_derivBound_scale (k := 0) (M := μ.real univ)
    (lam := lam) (eps := eps) (p := p) hr (by rw [supportDoubleDiam_def]; positivity)

/-- Homothety scaling covariance `\eqref{scale}` with the paper's `r^(p-d-1) λ` and
`r^(p-d+1) ε` parameters holds for `derivLipschitzBound` on the rescaled measure
`μ_r := ENNReal.ofReal (r ^ (-(d : ℝ))) • μ.map (fun x ↦ r • x)`. -/
theorem derivLipschitzBound_rescaled_scale {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hsupp : IsCompact μ.support)
    {r lam eps p : ℝ} (hr : 0 < r) :
    let μr : Measure (EuclideanSpace ℝ (Fin d)) :=
      ENNReal.ofReal (r ^ (-(d : ℝ))) • μ.map (fun x ↦ r • x)
    derivLipschitzBound μr (r ^ (p - (d : ℝ) - 1) * lam) (r ^ (p - (d : ℝ) + 1) * eps) p =
      r⁻¹ * derivLipschitzBound μ lam eps p := by
  intro μr
  have hcf : ENNReal.ofReal (r ^ (-(d : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hr _)).ne'
  have hdiam : supportDoubleDiam μr = r * supportDoubleDiam μ := by
    rw [supportDoubleDiam_def, Measure.support_smul_measure _ _ hcf, ← supportDoubleDiam_def,
      supportDoubleDiam_map_smul μ hsupp hr]
  have huniv : μr.real univ = r ^ (-(d : ℝ)) * μ.real univ := by
    rw [measureReal_def, show μr univ = ENNReal.ofReal (r ^ (-(d : ℝ))) *
        (μ.map (fun x ↦ r • x)) univ from rfl,
      Measure.map_apply (continuous_const_smul r).measurable MeasurableSet.univ, preimage_univ,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _), ← measureReal_def]
  rw [derivLipschitzBound_def, derivLipschitzBound_def, hdiam, huniv]
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
    sqrt_derivBound_scale (k := -(d : ℝ)) (M := μ.real univ) (lam := lam) (eps := eps) (p := p) hr
      (by rw [supportDoubleDiam_def]; positivity)

/-- Non-degenerate counterexample showing that for `d = 2`, `p = 2`, `r = 2`, and the two-point
probability measure `μ = (1/2) • δ_0 + (1/2) • δ_{e_0}` (`diam supp μ = 1 > 0`), the pushforward
`μ.map (2 • ·)` with parameters `(r^{p-d-1} λ, r^{p-d+1} ε)` refutes both the unadjusted
Lipschitz constant scaling (`\eqref{scale}`, L1906) and the `r^{p-d}` energy scaling (L1880). -/
theorem twoPointProb_refutes_unadjusted_scale :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
    IsProbabilityMeasure μ ∧ IsCompact μ.support ∧ 0 < diam μ.support ∧
      paperDerivLipschitzBound (μ.map (fun x ↦ (2 : ℝ) • x))
          ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) - 1) * 1)
          ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) + 1) * 1) 2 ≠
        (2 : ℝ)⁻¹ * paperDerivLipschitzBound μ 1 1 2 ∧
      ∃ φ : ArcLengthCurve 2,
        curvPenalizedEnergy (μ.map (fun x ↦ (2 : ℝ) • x))
            ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) - 1) * 1)
            ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) + 1) * 1) 2 (φ.scale 2 zero_lt_two) ≠
          (((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ)) : ℝ) : EReal) *
            curvPenalizedEnergy μ 1 1 2 φ := by
  dsimp only
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac e₀
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hprob : IsProbabilityMeasure μ := ⟨by
    change (1 / 2 : ℝ≥0∞) * Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) univ +
      (1 / 2 : ℝ≥0∞) * Measure.dirac e₀ univ = 1
    rw [Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1⟩
  have hsupp_eq : μ.support = ({0, e₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [μ]
    rw [Measure.support_add, Measure.support_smul_measure _ _ hhalf_ne,
      Measure.support_smul_measure _ _ hhalf_ne, Measure.support_dirac, Measure.support_dirac,
      closure_singleton, closure_singleton]
    ext x; simp [or_comm]
  have hsupp_cpt : IsCompact μ.support := by
    rw [hsupp_eq]; exact isCompact_singleton.union isCompact_singleton
  have hnorm_e₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hdiam_eq : diam μ.support = 1 := by
    rw [hsupp_eq]
    refine le_antisymm (diam_le_of_forall_dist_le zero_le_one fun x hx y hy ↦ ?_) ?_
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [dist_eq_norm, hnorm_e₀]
    · have hmem0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ({0, e₀} : Set _) := by simp
      have hmeme : e₀ ∈ ({0, e₀} : Set _) := by simp
      have hle := dist_le_diam_of_mem (isCompact_singleton.insert 0).isBounded hmem0 hmeme
      simpa [dist_zero_left, hnorm_e₀] using hle
  have hdiam_pos : 0 < diam μ.support := by rw [hdiam_eq]; exact zero_lt_one
  have hD : supportDoubleDiam μ = 2 := by rw [supportDoubleDiam_def, hdiam_eq]; norm_num
  have hD2 : supportDoubleDiam (μ.map (fun x ↦ (2 : ℝ) • x)) = 4 := by
    rw [supportDoubleDiam_map_smul μ hsupp_cpt zero_lt_two, hD]; norm_num
  have hY_ne : paperDerivLipschitzBound (μ.map (fun x ↦ (2 : ℝ) • x))
      ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) - 1) * 1)
      ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) + 1) * 1) 2 ≠
      (2 : ℝ)⁻¹ * paperDerivLipschitzBound μ 1 1 2 := by
    rw [paperDerivLipschitzBound_def, paperDerivLipschitzBound_def, hD2, hD]
    intro heq
    have h1 : Real.sqrt (33 / 2) = 2⁻¹ * Real.sqrt 18 := by
      have hpow1 : (2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) - 1) = (1 / 2 : ℝ) := by norm_num
      have hpow2 : (2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) + 1) = (2 : ℝ) := by norm_num
      rw [hpow1, hpow2] at heq
      convert heq using 2 <;> norm_num
    have hsq := congrArg (· ^ 2) h1
    rw [Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  have hE_ne : ∃ φ : ArcLengthCurve 2,
      curvPenalizedEnergy (μ.map (fun x ↦ (2 : ℝ) • x))
          ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) - 1) * 1)
          ((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ) + 1) * 1) 2 (φ.scale 2 zero_lt_two) ≠
        (((2 : ℝ) ^ ((2 : ℝ) - (2 : ℕ)) : ℝ) : EReal) *
          curvPenalizedEnergy μ 1 1 2 φ := by
    let φ := ArcLengthCurve.singleton (0 : EuclideanSpace ℝ (Fin 2))
    refine ⟨φ, ?_⟩
    have hφ_len : φ.length = 0 := ArcLengthCurve.singleton_length 0
    have hφ_H2 : φ.MemH2 := by rw [ArcLengthCurve.memH2_def]; intro hpos; linarith
    have hφ_curv : φ.curvatureSqIntegral = 0 := ArcLengthCurve.curvatureSqIntegral_singleton 0
    have hφ_img : φ.curveImage = {0} := ArcLengthCurve.curveImage_singleton 0
    have hφs_len : (φ.scale 2 zero_lt_two).length = 0 := by
      rw [ArcLengthCurve.scale_length, hφ_len, mul_zero]
    have hφs_H2 : (φ.scale 2 zero_lt_two).MemH2 :=
      (ArcLengthCurve.memH2_scale_iff 2 zero_lt_two φ).2 hφ_H2
    have hφs_curv : (φ.scale 2 zero_lt_two).curvatureSqIntegral = 0 := by
      rw [ArcLengthCurve.curvatureSqIntegral_scale 2 zero_lt_two φ, hφ_curv, mul_zero]
    have hφs_img : (φ.scale 2 zero_lt_two).curveImage = {0} := by
      rw [ArcLengthCurve.scale_curveImage 2 zero_lt_two φ, hφ_img, image_singleton, smul_zero]
    have hint1 : ∫ x, infDist x ({0} : Set _) ^ (2 : ℝ) ∂μ = 1 / 2 := by
      have hI : ∀ q : EuclideanSpace ℝ (Fin 2),
          Integrable (fun x ↦ infDist x ({0} : Set _) ^ (2 : ℝ))
            ((1 / 2 : ℝ≥0∞) • Measure.dirac q) := fun q ↦
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      simp only [μ]
      rw [integral_add_measure (hI 0) (hI e₀), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [infDist_singleton, dist_eq_norm, hnorm_e₀]
    have hint2 : ∫ x, infDist x ({0} : Set _) ^ (2 : ℝ) ∂(μ.map (fun x ↦ (2 : ℝ) • x)) = 2 := by
      rw [integral_map (continuous_const_smul (2 : ℝ)).measurable.aemeasurable
        ((continuous_infDist_pt _).rpow_const fun _ ↦ Or.inr (by norm_num)).aestronglyMeasurable]
      have hfn :
          (fun x : EuclideanSpace ℝ (Fin 2) ↦ infDist ((2 : ℝ) • x) ({0} : Set _) ^ (2 : ℝ)) =
            fun x ↦ (4 : ℝ) * (infDist x ({0} : Set _) ^ (2 : ℝ)) := funext fun x ↦ by
        simp only [infDist_singleton, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two,
          Real.mul_rpow zero_le_two (norm_nonneg x)]
        norm_num
      rw [hfn, integral_const_mul, hint1]; norm_num
    rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hφs_H2, curvPenalizedEnergy_of_memH2 _ _ _ _ hφ_H2,
      avgDistCurveEnergy_def, avgDistCurveEnergy_def, hφs_img, hφ_img, hφs_len, hφ_len, hφs_curv,
      hφ_curv, hint2, hint1]
    simp only [mul_zero, add_zero]
    rw [← EReal.coe_mul, ne_eq, EReal.coe_eq_coe_iff]
    norm_num
  exact ⟨hprob, hsupp_cpt, hdiam_pos, hY_ne, hE_ne⟩

end Papers.arxiv_2012_14532
