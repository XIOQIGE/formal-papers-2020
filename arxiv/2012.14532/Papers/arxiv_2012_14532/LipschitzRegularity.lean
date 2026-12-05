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
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Measure.Support

/-!
# `C^{1,1}` Regularity of Minimizers (Theorem 1.4 and Homothety Competitor)

`C^{1,1}` regularity theory from Section 3.1 of `arXiv:2012.14532v1`:

1. **Confinement & weak gluing**: For any minimizer `φ` of `ℰ_μ^{λ,ε,p}` (`λ, ε > 0`, `p ≥ 1`)
   and any `x ∈ supp μ`, `d(x, Γ_φ) ≤ 2 diam(supp μ)`
   (`infDist_le_supportDoubleDiam_of_mem_support`),
   together with gluing of 1D weak derivatives across interior points (`hasWeakLineDerivOn_glue`).
2. **Piecewise homothety competitor (`\eqref{psi defn}`)**: Expanding `φ|_{[t₀, t₁]}` by factor `2`
   and translating `φ|_{[t₁, L(φ)]}` by `φ(t₁) - φ(t₀)` yields an arc-length competitor
   `homothetyCompetitor` of length `L(φ) + (t₁ - t₀)` (`homothetyCompetitor_memH2`) with
   `∫ |κ_ψ|² = ∫ |κ_φ|² - (1/2) ∫_{t₀}^{t₁} |κ_φ|²` (`homothetyCompetitor_curvatureSqIntegral`)
   and `d(x, Γ_ψ) ≤ d(x, Γ_φ) + (t₁ - t₀)` (`infDist_homothetyCompetitor_le`).
3. **Theorem 1.4 (`\label{1-1}`)**: Every minimizer `φ` is `C^{1,1}` regular with `φ'` Lipschitz
   continuous on `[0, L(φ)]` with constant `derivLipschitzBound μ lam eps p`
   (`minimizer_deriv_lipschitz`, `paper_minimizer_deriv_lipschitz_of_isProbabilityMeasure`,
   `minimizer_lipschitzWith_tangentMap`) under standard Lean axioms (`propext`, `Classical.choice`,
   `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2012.14532».infDist_le_supportDoubleDiam_of_mem_support`,
  `hasWeakLineDerivOn_glue`, `homothetyCompetitor`: distance bound, weak-derivative gluing, and
  piecewise homothety competitor (`\eqref{psi defn}`).
- `Papers.«arxiv-2012.14532».minimizer_deriv_lipschitz`,
  `paper_minimizer_deriv_lipschitz_of_isProbabilityMeasure`, and
  `minimizer_lipschitzWith_tangentMap`: Theorem 1.4 (`\label{1-1}`, `\eqref{Y}`–`\eqref{cal2}`).

## Source correspondence

- `curve-pen-arXiv.tex`, Theorem 1.4 (`\label{1-1}`, `\eqref{Y}`, `\eqref{cal2}`, lines 516–528)
- `curve-pen-arXiv.tex`, proof of Theorem 1.4 (`\eqref{psi defn}`, lines 1637–1867)

## Formalization notes

- Theorem 1.4 (`\label{1-1}`) omits the total-mass factor `μ(ℝ^d)` in `ϑ` for general finite
  measures (repaired via `derivLipschitzBound`; see `HalfHolderRegularity.lean`).
- In the piecewise homothety competitor `\eqref{psi defn}`, the middle branch runs over
  `[t₀, t₀ + 2(t₁ - t₀)]` (`Δ := t₁ - t₀`) rather than `[t₀, t₀ + 2|φ(t₁) - φ(t₀)|]`, so that
  the curve remains continuous and unit-speed (`homothetyCompetitor`).
-/

public section

namespace Papers.arxiv_2012_14532

open MeasureTheory Metric Set Filter TauCeti
open scoped ENNReal NNReal Real InnerProductSpace Topology ContDiff

/-! ### Private calculus and Lipschitz helpers -/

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

private theorem dist_if_le_one {E : Type*} [PseudoMetricSpace E]
    {f g : ℝ → E} (hf : LipschitzWith 1 f) (hg : LipschitzWith 1 g) {p : ℝ} (hp : f p = g p) :
    LipschitzWith 1 (fun t ↦ if t ≤ p then f t else g t) := by
  refine lipschitzWith_iff_dist_le_mul.2 fun s t ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm s t]; exact this t s (le_of_not_ge hst)
  rw [NNReal.coe_one, one_mul]
  by_cases htp : t ≤ p
  · simp only [hst.trans htp, htp, ↓reduceIte]; simpa using hf.dist_le_mul s t
  · by_cases hsp : s ≤ p
    · simp only [hsp, htp, ↓reduceIte]
      have h1 : dist (f s) (f p) ≤ p - s := by
        simpa [Real.dist_eq, abs_sub_comm s p, abs_of_nonneg (sub_nonneg.2 hsp)] using
          hf.dist_le_mul s p
      have h2 : dist (g p) (g t) ≤ t - p := by
        simpa [Real.dist_eq, abs_sub_comm p t, abs_of_nonneg (sub_nonneg.2 (lt_of_not_ge htp).le)]
          using hg.dist_le_mul p t
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst), ← hp] at *
      exact (dist_triangle (f s) (f p) (g t)).trans (by linarith)
    · simp only [hsp, htp, ↓reduceIte]; simpa using hg.dist_le_mul s t

private theorem hasWeakLineDerivOn_of_hasDerivAt_coord {a b : ℝ} {v w : ℝ → ℝ}
    (hv : LocallyIntegrableOn v (Ioo a b) volume) (hw : LocallyIntegrableOn w (Ioo a b) volume)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt v (w t) t) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v w 1 :=
  TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt hv hw fun t ht ↦ by
    simpa only [HasLineDerivAt, Function.comp_def, smul_eq_mul, mul_one] using
      (hd t ht).comp_of_eq 0 ((hasDerivAt_id' 0).const_add t) (add_zero t).symm

/-! ### Theorem 1.4 (`\label{1-1}`): distance bound, weak gluing, and homothety competitor -/

/-- For any minimizer `φ` of `ℰ_μ^{λ,ε,p}` and `x ∈ supp μ`, `d(x, Γ_φ) ≤ 2 diam(supp μ)`. -/
theorem infDist_le_supportDoubleDiam_of_mem_support {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ μ.support) :
    infDist x φ.curveImage ≤ supportDoubleDiam μ := by
  have hμ : μ ≠ 0 := fun h0 ↦ by rw [h0, Measure.support_zero] at hx; exact hx
  obtain ⟨hH2, -, -, -⟩ :=
    minimizer_length_curvature_confinement_bounds hsupp hlam heps hp hmin
  have hle_ub : curvPenalizedEnergy μ lam eps p φ ≤
      ((diam μ.support ^ p * μ.real univ : ℝ) : EReal) :=
    (hmin (mem_univ (ArcLengthCurve.singleton x))).trans
      (curvPenalizedEnergy_singleton_le hsupp lam eps (zero_le_one.trans hp) hx)
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hH2, avgDistCurveEnergy_def,
    EReal.coe_le_coe_iff] at hle_ub
  have hint_le : ∫ y, infDist y φ.curveImage ^ p ∂μ ≤ diam μ.support ^ p * μ.real univ := by
    linarith [mul_nonneg hlam.le φ.length_nonneg, mul_nonneg heps.le φ.curvatureSqIntegral_nonneg]
  obtain ⟨y, hy_curve, hy_supp⟩ := exists_mem_curveImage_mem_thickenedSupport hμ hsupp
    (zero_lt_one.trans_le hp) diam_nonneg hint_le
  rw [mem_thickenedSupport_iff] at hy_supp
  obtain ⟨z, hz_supp, hz_dist⟩ := hsupp.exists_infDist_eq_dist ⟨x, hx⟩ y
  have hxz : dist x z ≤ diam μ.support := dist_le_diam_of_mem hsupp.isBounded hx hz_supp
  have hzy : dist z y ≤ diam μ.support := by rw [dist_comm, ← hz_dist]; exact hy_supp
  calc infDist x φ.curveImage ≤ dist x y := infDist_le_dist_of_mem hy_curve
    _ ≤ dist x z + dist z y := dist_triangle x z y
    _ ≤ diam μ.support + diam μ.support := add_le_add hxz hzy
    _ = supportDoubleDiam μ := by rw [supportDoubleDiam_def, two_mul]

/-- Gluing lemma for 1D weak derivatives across an interior point `c ∈ (a, b)` where the
representative `v` is continuous on `[a, b]`. -/
theorem hasWeakLineDerivOn_glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a c b : ℝ} (hac : a < c) (hcb : c < b) {v g : ℝ → F}
    (hv : ContinuousOn v (Icc a b)) (hg : IntegrableOn g (Ioo a b) volume)
    (h1 : HasWeakLineDerivOn volume ⟨Ioo a c, isOpen_Ioo⟩ v g 1)
    (h2 : HasWeakLineDerivOn volume ⟨Ioo c b, isOpen_Ioo⟩ v g 1) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v g 1 := by
  have hv_loc : LocallyIntegrableOn v (Ioo a b) volume :=
    ((hv.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
  rw [hasWeakLineDerivOn_iff hv_loc hg.locallyIntegrableOn]
  intro χ hχ _ hχs
  have hχa : χ a = 0 := notMem_tsupport_iff_eventuallyEq.1 (fun ha ↦ (hχs ha).1.false) |>.eq_of_nhds
  have hχb : χ b = 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hb ↦ (hχs hb).2.false) |>.eq_of_nhds
  have hcompl : ∀ t ∉ Ioo a b, lineDeriv ℝ χ t 1 • v t = 0 ∧ χ t • g t = 0 := fun t ht ↦ by
    have hev : χ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hs ↦ ht (hχs hs)
    simp [TauCeti.lineDeriv_one, hev.deriv_eq, hev.eq_of_nhds]
  have hL_set : ∫ t, lineDeriv ℝ χ t 1 • v t = ∫ t in a..b, deriv χ t • v t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ (hcompl t ht).1,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (hac.trans hcb).le]
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [TauCeti.lineDeriv_one]
  have hR_set : ∫ t, χ t • g t = ∫ t in a..b, χ t • g t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ (hcompl t ht).2,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (hac.trans hcb).le]
  have hint_L : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun t ↦ deriv χ t • v t) volume x y := fun x y hx hxy hy ↦
    ((hχ.continuous_deriv (by simp)).continuousOn.smul
      (hv.mono (Icc_subset_Icc hx hy))).intervalIntegrable_of_Icc hxy
  have hint_g : IntegrableOn (fun t ↦ χ t • g t) (Ioo a b) volume := by
    obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image (continuous_norm.comp hχ.continuous).continuousOn
    refine (hg.norm.const_mul (max C 0)).mono'
      (((hχ.continuous.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).smul hg.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right
      ((hC (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).trans (le_max_left C 0)) (norm_nonneg _)
  have hint_R : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      IntervalIntegrable (fun t ↦ χ t • g t) volume x y := fun x y hx hxy hy ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2 (hint_g.mono_set (Ioo_subset_Ioo hx hy))
  have hibp1 := h1.integral_deriv_smul_eq_sub (hg.mono_set (Ioo_subset_Ioo le_rfl hcb.le))
    (hv.mono (Icc_subset_Icc le_rfl hcb.le)) EventuallyEq.rfl hac.le (hχ.of_le (by simp))
  have hibp2 := h2.integral_deriv_smul_eq_sub (hg.mono_set (Ioo_subset_Ioo hac.le le_rfl))
    (hv.mono (Icc_subset_Icc hac.le le_rfl)) EventuallyEq.rfl hcb.le (hχ.of_le (by simp))
  rw [hL_set, hR_set,
    ← intervalIntegral.integral_add_adjacent_intervals (hint_L a c le_rfl hac.le hcb.le)
      (hint_L c b hac.le hcb.le le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint_R a c le_rfl hac.le hcb.le)
      (hint_R c b hac.le hcb.le le_rfl),
    hibp1, hibp2, hχa, hχb, zero_smul, zero_smul]
  abel

private noncomputable def homothetyRaw {d : ℕ} (φ : ArcLengthCurve d)
    (t₀ t₁ t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  let Δ := t₁ - t₀
  if t ≤ t₀ then φ t
  else if t ≤ t₀ + 2 * Δ then φ t₀ + (2 : ℝ) • (φ ((t₀ + t) / 2) - φ t₀)
  else φ (t - Δ) + (φ t₁ - φ t₀)

private theorem homothetyRaw_of_le {d : ℕ} (φ : ArcLengthCurve d) {t₀ t₁ t : ℝ} (ht : t ≤ t₀) :
    homothetyRaw φ t₀ t₁ t = φ t := ite_eq_left_iff.mpr fun h ↦ (h ht).elim

private theorem homothetyRaw_of_mid {d : ℕ} (φ : ArcLengthCurve d) {t₀ t₁ t : ℝ}
    (ht₁ : t₀ < t) (ht₂ : t ≤ t₀ + 2 * (t₁ - t₀)) :
    homothetyRaw φ t₀ t₁ t = φ t₀ + (2 : ℝ) • (φ ((t₀ + t) / 2) - φ t₀) := by
  dsimp only [homothetyRaw]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht₁ h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h ht₂).elim]

private theorem homothetyRaw_of_gt {d : ℕ} (φ : ArcLengthCurve d) {t₀ t₁ t : ℝ}
    (hlt : t₀ < t₁) (ht : t₀ + 2 * (t₁ - t₀) < t) :
    homothetyRaw φ t₀ t₁ t = φ (t - (t₁ - t₀)) + (φ t₁ - φ t₀) := by
  dsimp only [homothetyRaw]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 (by linarith : t₀ < t) h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht h).elim]

private theorem homothetyRaw_lipschitzWith_one {d : ℕ} (φ : ArcLengthCurve d)
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) : LipschitzWith 1 (homothetyRaw φ t₀ t₁) := by
  let Δ := t₁ - t₀
  let f₂ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ φ t₀ + (2 : ℝ) • (φ ((t₀ + t) / 2) - φ t₀)
  let f₃ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ φ (t - Δ) + (φ t₁ - φ t₀)
  have hf₂ : LipschitzWith 1 f₂ := lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
      show f₂ s - f₂ t = (2 : ℝ) • (φ ((t₀ + s) / 2) - φ ((t₀ + t) / 2)) by dsimp [f₂]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
    have h1 := φ.norm_apply_sub_le ((t₀ + t) / 2) ((t₀ + s) / 2)
    have h2 : |(t₀ + s) / 2 - (t₀ + t) / 2| = |s - t| / 2 := by
      rw [show (t₀ + s) / 2 - (t₀ + t) / 2 = (s - t) / 2 by ring, abs_div, abs_two]
    linarith
  have hf₃ : LipschitzWith 1 f₃ := lipschitzWith_iff_dist_le_mul.2 fun s t ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq,
      show f₃ s - f₃ t = φ (s - Δ) - φ (t - Δ) by dsimp [f₃]; module]
    simpa [sub_sub_sub_cancel_right] using φ.norm_apply_sub_le (t - Δ) (s - Δ)
  have hp₁ : φ t₀ = (if t₀ ≤ t₀ + 2 * Δ then f₂ t₀ else f₃ t₀) := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim]
    simp [f₂, show (t₀ + t₀) / 2 = t₀ by ring]
  have hp₂ : f₂ (t₀ + 2 * Δ) = f₃ (t₀ + 2 * Δ) := by
    have h1 : (t₀ + (t₀ + 2 * Δ)) / 2 = t₁ := by simp only [Δ]; ring
    have h2 : t₀ + 2 * Δ - Δ = t₁ := by simp only [Δ]; ring
    simp only [f₂, f₃, h1, h2]; module
  exact dist_if_le_one φ.lipschitzWith_one (dist_if_le_one hf₂ hf₃ hp₂) hp₁

private theorem homothetyRaw_hasDerivAt_left {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ t : ℝ} (hlt : t₀ < t₁) (ht₁ : t₁ ≤ φ.length)
    (ht : t ∈ Ioo 0 t₀) :
    HasDerivAt (homothetyRaw φ t₀ t₁) (φ.tangentMap hL hH2
      ⟨t, Ioo_subset_Icc_self ⟨ht.1, ht.2.trans_le (hlt.le.trans ht₁)⟩⟩) t := by
  have hev : homothetyRaw φ t₀ t₁ =ᶠ[𝓝 t] φ := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs; exact homothetyRaw_of_le φ hs.le
  exact (φ.hasDerivAt_of_memH2 hL hH2 ⟨ht.1, ht.2.trans_le (hlt.le.trans ht₁)⟩)
    |>.congr_of_eventuallyEq hev

private theorem homothetyRaw_hasDerivAt_mid {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ t : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length)
    (ht : t ∈ Ioo t₀ (t₀ + 2 * (t₁ - t₀))) :
    HasDerivAt (homothetyRaw φ t₀ t₁) (φ.tangentMap hL hH2
      ⟨(t₀ + t) / 2, Ioo_subset_Icc_self ⟨by linarith [ht.1], by linarith [ht.2, ht₁]⟩⟩) t := by
  have hev : homothetyRaw φ t₀ t₁ =ᶠ[𝓝 t]
      fun s ↦ φ t₀ + (2 : ℝ) • (φ ((t₀ + s) / 2) - φ t₀) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact homothetyRaw_of_mid φ hs.1 hs.2.le
  have hm : (t₀ + t) / 2 ∈ Ioo 0 φ.length := ⟨by linarith [ht.1], by linarith [ht.2, ht₁]⟩
  have hlin : HasDerivAt (fun s ↦ (t₀ + s) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).const_add t₀).div_const 2
  have hcomp := (((φ.hasDerivAt_of_memH2 hL hH2 hm).scomp t hlin).sub_const (φ t₀)).const_smul
    (2 : ℝ) |>.const_add (φ t₀)
  refine (hcomp.congr_deriv ?_).congr_of_eventuallyEq hev
  rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]

private theorem homothetyRaw_hasDerivAt_right {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ t : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁)
    (ht : t ∈ Ioo (t₀ + 2 * (t₁ - t₀)) (φ.length + (t₁ - t₀))) :
    HasDerivAt (homothetyRaw φ t₀ t₁) (φ.tangentMap hL hH2
      ⟨t - (t₁ - t₀), Ioo_subset_Icc_self ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩) t := by
  have hev : homothetyRaw φ t₀ t₁ =ᶠ[𝓝 t] fun s ↦ φ (s - (t₁ - t₀)) + (φ t₁ - φ t₀) := by
    filter_upwards [Ioi_mem_nhds ht.1] with s hs; exact homothetyRaw_of_gt φ hlt (mem_Ioi.1 hs)
  have hm : t - (t₁ - t₀) ∈ Ioo 0 φ.length := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlin : HasDerivAt (fun s ↦ s - (t₁ - t₀)) 1 t := by
    simpa using (hasDerivAt_id t).sub_const (t₁ - t₀)
  exact (((φ.hasDerivAt_of_memH2 hL hH2 hm).scomp t hlin).add_const (φ t₁ - φ t₀)).congr_deriv
    (one_smul _ _) |>.congr_of_eventuallyEq hev

/-- Piecewise homothety competitor `ψ` (`\eqref{psi defn}`, lines 1692–1699) of length
`L(φ) + (t₁ - t₀)`, obtained by expanding `φ|_{[t₀, t₁]}` by factor `2` and translating
`φ|_{[t₁, L(φ)]}` by `φ(t₁) - φ(t₀)`. -/
noncomputable def homothetyCompetitor {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) : ArcLengthCurve d where
  domainLen := φ.length + (t₁ - t₀)
  domainLen_nonneg := by linarith
  toFun := homothetyRaw φ t₀ t₁
  eq_projIcc t := by
    set Δ := t₁ - t₀; set Lψ := φ.length + Δ; have hLψ : 0 ≤ Lψ := by linarith
    rcases le_total t 0 with ht_neg | ht_pos
    · rw [projIcc_of_le_left hLψ ht_neg, homothetyRaw_of_le φ (ht_neg.trans ht₀),
        homothetyRaw_of_le φ ht₀, φ.apply_of_nonpos ht_neg]
    · rcases le_total Lψ t with ht_hi | ht_lo
      · rw [projIcc_of_right_le hLψ ht_hi]
        rcases eq_or_lt_of_le ht_hi with rfl | ht_gt
        · rfl
        · rw [homothetyRaw_of_gt φ hlt (by linarith), φ.apply_of_length_le (by linarith)]
          by_cases hmid : Lψ ≤ t₀ + 2 * Δ
          · have ht1_len : t₁ = φ.length := by linarith
            rw [homothetyRaw_of_mid φ (by linarith) hmid,
              show (t₀ + Lψ) / 2 = t₁ by linarith, ht1_len]; module
          · rw [homothetyRaw_of_gt φ hlt (lt_of_not_ge hmid),
              show Lψ - Δ = φ.length by simp only [Lψ]; ring]
      · rw [projIcc_of_mem hLψ ⟨ht_pos, ht_lo⟩]
  lipschitzOn := ⟨1, fun s _ t _ ↦ (homothetyRaw_lipschitzWith_one φ hlt) s t⟩
  unit_speed := by
    set Δ := t₁ - t₀
    have hne0 : ∀ᵐ t ∂volume, t ≠ t₀ := ae_iff.2 (by simp)
    have hne2 : ∀ᵐ t ∂volume, t ≠ t₀ + 2 * Δ := ae_iff.2 (by simp)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hne0, hne2] with t ht0 ht2 ht
    rcases lt_or_gt_of_ne ht0 with ht_lt | ht_gt
    · rw [(homothetyRaw_hasDerivAt_left φ hL hH2 hlt ht₁ ⟨ht.1, ht_lt⟩).deriv,
        φ.norm_tangentMap hL hH2]
    · rcases lt_or_gt_of_ne ht2 with ht_lt2 | ht_gt2
      · rw [(homothetyRaw_hasDerivAt_mid φ hL hH2 ht₀ ht₁ ⟨ht_gt, ht_lt2⟩).deriv,
          φ.norm_tangentMap hL hH2]
      · rw [(homothetyRaw_hasDerivAt_right φ hL hH2 ht₀ hlt ⟨ht_gt2, ht.2⟩).deriv,
          φ.norm_tangentMap hL hH2]

private theorem homothetyCompetitor_coe {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) :
    (homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt : ℝ → EuclideanSpace ℝ (Fin d)) =
      homothetyRaw φ t₀ t₁ := by rfl

@[simp]
theorem homothetyCompetitor_domainLen {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) :
    (homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt).domainLen = φ.length + (t₁ - t₀) := by rfl

@[simp]
theorem homothetyCompetitor_length {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) :
    (homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt).length = φ.length + (t₁ - t₀) := by
  rw [ArcLengthCurve.length_eq_domainLen, homothetyCompetitor_domainLen]

theorem homothetyCompetitor_apply_left {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) {t : ℝ} (ht : t ≤ t₀) :
    homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt t = φ t := by
  rw [homothetyCompetitor_coe, homothetyRaw_of_le φ ht]

theorem homothetyCompetitor_apply_mid {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁)
    {t : ℝ} (ht_lo : t₀ < t) (ht_hi : t ≤ t₀ + 2 * (t₁ - t₀)) :
    homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt t =
      φ t₀ + (2 : ℝ) • (φ ((t₀ + t) / 2) - φ t₀) := by
  rw [homothetyCompetitor_coe, homothetyRaw_of_mid φ ht_lo ht_hi]

theorem homothetyCompetitor_apply_right {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁)
    {t : ℝ} (ht : t₀ + 2 * (t₁ - t₀) < t) :
    homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt t =
      φ (t - (t₁ - t₀)) + (φ t₁ - φ t₀) := by
  rw [homothetyCompetitor_coe, homothetyRaw_of_gt φ hlt ht]

private theorem hasWeakLineDerivOn_tangentMap_coord {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) (i : Fin d) :
    HasWeakLineDerivOn volume ⟨Ioo 0 φ.length, isOpen_Ioo⟩
      (fun t ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le t) i)
      (fun t ↦ φ.curvatureVec t i) 1 := by
  let u := φ.wkpCoord hL hH2 i
  have h1 := (W1p.hasWeakFDerivOn (Wkp.derivW1pL 0 φ.length 2 u)).hasWeakLineDerivOn 1
  rw [Wkp.value_derivW1pL] at h1
  have hval : (W1p.gradient (Wkp.lowerOrder 1 u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 φ.length)]
      fun t ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le t) i := by
    simpa [ArcLengthCurve.tangentMap_apply_coord] using
      Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hL u
  have hgrad : (fun x ↦
      innerSL ℝ ((W1p.gradient (Wkp.derivW1pL 0 φ.length 2 u) : ℝ → ℝ) x) 1)
      =ᵐ[volume.restrict (Ioo 0 φ.length)] fun t ↦ φ.curvatureVec t i := by
    filter_upwards [(φ.curvatureVec_ae_eq_weakSecondDeriv hL hH2).symm] with t ht
    simpa [innerSL_apply_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ht
  exact (h1.congr_ae hval).congr_ae_deriv hgrad

private theorem memLp_two_curvatureVec_coord {d : ℕ} (φ : ArcLengthCurve d)
    (hH2 : φ.MemH2) (i : Fin d) :
    MemLp (fun t ↦ φ.curvatureVec t i) 2 (volume.restrict (Ioo 0 φ.length)) := by
  have haesm : AEStronglyMeasurable (fun t ↦ φ.curvatureVec t i)
      (volume.restrict (Ioo 0 φ.length)) := by
    rcases eq_or_lt_of_le φ.length_nonneg with h0 | hL
    · rw [← h0, Ioo_self, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
    · have hmeas : AEStronglyMeasurable (fun t ↦ (WithLp.toLp 2 fun j : Fin d ↦
          (W1p.gradient (Wkp.derivW1pL 0 φ.length 2 (φ.wkpCoord hL hH2 j)) : ℝ → ℝ) t) i)
          (volume.restrict (Ioo 0 φ.length)) :=
        (Lp.aestronglyMeasurable _).aemeasurable.aestronglyMeasurable
      exact hmeas.congr (by
        filter_upwards [(φ.curvatureVec_ae_eq_weakSecondDeriv hL hH2).symm] with t ht
        exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) ht)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  refine (φ.integrableOn_curvatureVec_sq hH2).mono' (haesm.norm.pow 2)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (φ.curvatureVec t) i) 2

private theorem memLp_two_split_Ioo {f : ℝ → ℝ} {a b c : ℝ} (ha : a ≤ c) (hc : c ≤ b)
    (h1 : a < c → MemLp f 2 (volume.restrict (Ioo a c)))
    (h2 : c < b → MemLp f 2 (volume.restrict (Ioo c b))) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  rcases eq_or_lt_of_le ha with rfl | hac <;> rcases eq_or_lt_of_le hc with rfl | hcb
  · simp
  · exact h2 hcb
  · exact h1 hac
  · have hae : (Ioo a b : Set ℝ) =ᵐ[volume] Ioo a c ∪ Ioo c b := by
      rw [Set.Ioo_union_Ioo_eq_Ioo_sdiff_singleton ha hc]
      exact (sdiff_ae_eq_self.2 (by simp [measure_inter_null_of_null_right])).symm
    rw [Measure.restrict_congr_set hae]; have m1 := h1 hac; have m2 := h2 hcb
    exact (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_union_iff.2 ⟨m1.aestronglyMeasurable, m2.aestronglyMeasurable⟩)).2
      (IntegrableOn.union ((memLp_two_iff_integrable_sq_norm m1.aestronglyMeasurable).1 m1)
        ((memLp_two_iff_integrable_sq_norm m2.aestronglyMeasurable).1 m2))

private theorem hasWeakLineDerivOn_glue_both {a b c L : ℝ} (hac : a ≤ c) (hcb : c < b)
    (hL : b ≤ L) {v g : ℝ → ℝ} (hv : ContinuousOn v (Icc a L))
    (hg : IntegrableOn g (Ioo a L) volume)
    (h_mid : HasWeakLineDerivOn volume ⟨Ioo c b, isOpen_Ioo⟩ v g 1)
    (h_left : a < c → HasWeakLineDerivOn volume ⟨Ioo a c, isOpen_Ioo⟩ v g 1)
    (h_right : b < L → HasWeakLineDerivOn volume ⟨Ioo b L, isOpen_Ioo⟩ v g 1) :
    HasWeakLineDerivOn volume ⟨Ioo a L, isOpen_Ioo⟩ v g 1 := by
  have h_ac : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v g 1 := by
    rcases eq_or_lt_of_le hac with rfl | hlt
    · exact h_mid
    · exact hasWeakLineDerivOn_glue hlt hcb (hv.mono (Icc_subset_Icc le_rfl hL))
        (hg.mono_set (Ioo_subset_Ioo le_rfl hL)) (h_left hlt) h_mid
  rcases eq_or_lt_of_le hL with rfl | hltL
  · exact h_ac
  · exact hasWeakLineDerivOn_glue (hac.trans_lt hcb) hltL hv hg h_ac (h_right hltL)

/-- `H²` regularity of `homothetyCompetitor`. -/
theorem homothetyCompetitor_memH2 {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) :
    (homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt).MemH2 := by
  set ψ := homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt
  set Δ := t₁ - t₀; set Lψ := φ.length + Δ
  have hΔ : 0 < Δ := sub_pos.2 hlt; have hb2 : t₀ + 2 * Δ ≤ Lψ := by linarith
  let T : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    if t ≤ t₀ then φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le t)
    else if t ≤ t₀ + 2 * Δ then φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le ((t₀ + t) / 2))
    else φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (t - Δ))
  have hc : ∀ (g : ℝ → ℝ), Continuous g →
      Continuous (fun t ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (g t))) := fun g hg ↦
    (φ.tangentMap hL hH2).continuous.comp ((continuous_projIcc (h := hL.le)).comp hg)
  have hT_cont : Continuous T := Continuous.if_le (hc _ continuous_id)
    (Continuous.if_le (hc _ ((continuous_const.add continuous_id).div_const 2))
      (hc _ (continuous_id.sub continuous_const)) continuous_id continuous_const fun s hs ↦ by
        rw [hs, show (t₀ + (t₀ + 2 * Δ)) / 2 = t₁ by ring, show t₀ + 2 * Δ - Δ = t₁ by ring])
    continuous_id continuous_const fun s hs ↦ by
      rw [hs, ite_eq_left_iff.mpr fun h ↦ (h (by linarith)).elim, show (t₀ + t₀) / 2 = t₀ by ring]
  let K : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    if t < t₀ then φ.curvatureVec t
    else if t < t₀ + 2 * Δ then (1 / 2 : ℝ) • φ.curvatureVec ((t₀ + t) / 2)
    else φ.curvatureVec (t - Δ)
  rw [ArcLengthCurve.memH2_def, homothetyCompetitor_length]; intro _ i
  have : IsFiniteMeasure (volume.restrict (Ioo 0 Lψ)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  have hm0 : MemLp (fun t ↦ ψ t i) 2 (volume.restrict (Ioo 0 Lψ)) :=
    memLp_of_continuousOn_Icc ((EuclideanSpace.proj i).continuous.comp ψ.continuous).continuousOn 2
  have hm1 : MemLp (fun t ↦ T t i) 2 (volume.restrict (Ioo 0 Lψ)) :=
    memLp_of_continuousOn_Icc ((EuclideanSpace.proj i).continuous.comp hT_cont).continuousOn 2
  have hK_orig := memLp_two_curvatureVec_coord φ hH2 i
  have hm2_mid_aff : MemLp (fun t ↦ (1 / 2 : ℝ) * φ.curvatureVec ((1 / 2 : ℝ) * t + t₀ / 2) i)
      2 (volume.restrict (Ioo t₀ (t₀ + 2 * Δ))) :=
    (memLp_two_comp_affine_Ioo (a := 1 / 2) (b := t₀ / 2) (c := t₀) (d := t₀ + 2 * Δ)
      (c' := 0) (d' := φ.length) (by norm_num) (by linarith) hL.le
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2, ht₁]⟩)
      hK_orig).const_mul (1 / 2)
  have hm2_right_aff : ∀ (hb : t₀ + 2 * Δ < Lψ),
      MemLp (fun t ↦ φ.curvatureVec (1 * t + (-Δ)) i) 2
        (volume.restrict (Ioo (t₀ + 2 * Δ) Lψ)) := fun hb ↦
    memLp_two_comp_affine_Ioo (a := 1) (b := -Δ) (c := t₀ + 2 * Δ) (d := Lψ)
      (c' := 0) (d' := φ.length) one_ne_zero hb.le hL.le
      (by rintro _ ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hK_orig
  have hK_mid_eq : (fun t ↦ (1 / 2 : ℝ) * φ.curvatureVec ((1 / 2 : ℝ) * t + t₀ / 2) i)
      =ᵐ[volume.restrict (Ioo t₀ (t₀ + 2 * Δ))] fun t ↦ K t i :=
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
      simp only [K, not_lt.2 ht.1.le, ht.2, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
      rw [show (1 / 2 : ℝ) * t + t₀ / 2 = (t₀ + t) / 2 by ring])
  have hK_right_eq : ∀ hb : t₀ + 2 * Δ < Lψ,
      (fun t ↦ (1 : ℝ) * φ.curvatureVec (1 * t + (-Δ)) i)
        =ᵐ[volume.restrict (Ioo (t₀ + 2 * Δ) Lψ)] fun t ↦ K t i := fun _ ↦
    (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
      simp only [K, not_lt.2 (by linarith [ht.1] : t₀ ≤ t), not_lt.2 ht.1.le, ↓reduceIte, one_mul]
      rw [← sub_eq_add_neg])
  have hm2 : MemLp (fun t ↦ K t i) 2 (volume.restrict (Ioo 0 Lψ)) := by
    refine memLp_two_split_Ioo (by linarith : 0 ≤ t₀ + 2 * Δ) hb2 (fun _ ↦ ?_)
      (fun hb ↦ ((hm2_right_aff hb).const_mul 1).ae_eq (hK_right_eq hb))
    refine memLp_two_split_Ioo ht₀ (by linarith : t₀ ≤ t₀ + 2 * Δ) (fun _ ↦ ?_)
      (fun _ ↦ hm2_mid_aff.ae_eq hK_mid_eq)
    exact (hK_orig.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (hlt.le.trans ht₁))
      le_rfl)).ae_eq ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ by simp [K, ht.2]))
  have hm0_loc := IntegrableOn.locallyIntegrableOn (hm0.integrable one_le_two)
  have hm1_loc := IntegrableOn.locallyIntegrableOn (hm1.integrable one_le_two)
  have hT_mid : ∀ t ∈ Ioo t₀ (t₀ + 2 * Δ),
      T t = φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le ((1 / 2 : ℝ) * t + t₀ / 2)) :=
    fun t ht ↦ by
      simp only [T]; rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht.1 h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ht.2.le).elim,
        show (t₀ + t) / 2 = (1 / 2 : ℝ) * t + t₀ / 2 by ring]
  have hT_right : ∀ t, t₀ + 2 * Δ < t →
      T t = φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (1 * t + -Δ)) := fun t ht ↦ by
    simp only [T]; rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 (by linarith : t₀ < t) h).elim,
      ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht h).elim, show t - Δ = 1 * t + -Δ by ring]
  have hd1_sub : ∀ {a b : ℝ}, 0 ≤ a → b ≤ Lψ →
      (∀ t ∈ Ioo a b, HasDerivAt (homothetyRaw φ t₀ t₁) (T t) t) →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ (fun t ↦ ψ t i) (fun t ↦ T t i) 1 :=
    fun {a b} ha hb hd ↦ hasWeakLineDerivOn_of_hasDerivAt_coord
      (hm0_loc.mono_set (Ioo_subset_Ioo ha hb)) (hm1_loc.mono_set (Ioo_subset_Ioo ha hb))
      fun t ht ↦ by
        rw [show (fun s ↦ ψ s i) =
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ∘ homothetyRaw φ t₀ t₁ from
          funext fun s ↦ congrArg (fun f ↦ f s i) (homothetyCompetitor_coe φ hL hH2 ht₀ ht₁ hlt)]
        exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          t (hd t ht)
  have hd1 : HasWeakLineDerivOn volume ⟨Ioo 0 Lψ, isOpen_Ioo⟩
      (fun t ↦ ψ t i) (fun t ↦ T t i) 1 := by
    refine hasWeakLineDerivOn_glue_both ht₀ (by linarith : t₀ < t₀ + 2 * Δ) hb2
      ((EuclideanSpace.proj i).continuous.comp ψ.continuous).continuousOn
      (hm1.integrable one_le_two) ?_ (fun _ ↦ ?_) (fun _ ↦ ?_)
    · refine hd1_sub ht₀ hb2 fun t ht ↦ ?_
      rw [hT_mid t ht, show (1 / 2 : ℝ) * t + t₀ / 2 = (t₀ + t) / 2 by ring,
        projIcc_of_mem hL.le (Ioo_subset_Icc_self ⟨by linarith [ht.1], by linarith [ht.2, ht₁]⟩)]
      exact homothetyRaw_hasDerivAt_mid φ hL hH2 ht₀ ht₁ ht
    · refine hd1_sub le_rfl (by linarith) fun t ht ↦ ?_
      have hT : T t = φ.tangentMap hL hH2
          ⟨t, Ioo_subset_Icc_self ⟨ht.1, ht.2.trans_le (hlt.le.trans ht₁)⟩⟩ := by
        simp only [T]; rw [ite_eq_left_iff.mpr fun h ↦ (h ht.2.le).elim]
        congr 1; exact projIcc_of_mem hL.le
          (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans_le (hlt.le.trans ht₁)⟩)
      rw [hT]; exact homothetyRaw_hasDerivAt_left φ hL hH2 hlt ht₁ ht
    · refine hd1_sub (by linarith) le_rfl fun t ht ↦ ?_
      rw [hT_right t ht.1, show 1 * t + -Δ = t - Δ by ring,
        projIcc_of_mem hL.le (Ioo_subset_Icc_self ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      exact homothetyRaw_hasDerivAt_right φ hL hH2 ht₀ hlt ht
  have hT_orig := hasWeakLineDerivOn_tangentMap_coord φ hL hH2 i
  have haff_T : ∀ (a b : ℝ) (ha : a ≠ 0) {c d : ℝ},
      MapsTo (fun t : ℝ ↦ a * t + b) (Ioo c d) (Ioo 0 φ.length) →
      LocallyIntegrableOn (fun t ↦ a * φ.curvatureVec (a * t + b) i) (Ioo c d) volume →
      HasWeakLineDerivOn volume ⟨Ioo c d, isOpen_Ioo⟩
        (fun t ↦ φ.tangentMap hL hH2 (projIcc 0 φ.length hL.le (a * t + b)) i)
        (fun t ↦ a * φ.curvatureVec (a * t + b) i) 1 := fun a b ha c d hmaps hloc ↦
    hasWeakLineDerivOn_comp_affine ha hmaps hT_orig
      (((EuclideanSpace.proj i).continuous.comp (hc _ ((continuous_const.mul
        continuous_id).add continuous_const))).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      hloc
  have hd2_mid : HasWeakLineDerivOn volume ⟨Ioo t₀ (t₀ + 2 * Δ), isOpen_Ioo⟩
      (fun t ↦ T t i) (fun t ↦ K t i) 1 := by
    have haff := haff_T (1 / 2) (t₀ / 2) (by norm_num)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, ht₁]⟩)
      (IntegrableOn.locallyIntegrableOn (hm2_mid_aff.integrable one_le_two))
    exact (haff.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (Eventually.of_forall fun t ht ↦ congrArg (· i) (hT_mid t ht).symm))).congr_ae_deriv
      hK_mid_eq
  have hd2 : HasWeakLineDerivOn volume ⟨Ioo 0 Lψ, isOpen_Ioo⟩
      (fun t ↦ T t i) (fun t ↦ K t i) 1 := by
    refine hasWeakLineDerivOn_glue_both ht₀ (by linarith : t₀ < t₀ + 2 * Δ) hb2
      ((EuclideanSpace.proj i).continuous.comp hT_cont).continuousOn
      (hm2.integrable one_le_two) hd2_mid (fun _ ↦ ?_) (fun hbl ↦ ?_)
    · exact ((hT_orig.mono (Ω' := ⟨Ioo 0 t₀, isOpen_Ioo⟩)
        (Ioo_subset_Ioo le_rfl (hlt.le.trans ht₁))).congr_ae
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by
          simp [T, ht.2.le]))).congr_ae_deriv
        ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ by simp [K, ht.2]))
    · have haff := haff_T 1 (-Δ) one_ne_zero (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (IntegrableOn.locallyIntegrableOn (((hm2_right_aff hbl).const_mul 1).integrable one_le_two))
      exact (haff.congr_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ congrArg (· i) (hT_right t ht.1).symm))).congr_ae_deriv
        (hK_right_eq hbl)
  obtain ⟨w, hw, _, _⟩ := Wkp.exists_two_of_hasWeakLineDerivOn hm0 hm1 hm2 hd1 hd2
  exact ⟨w, hw⟩

/-- Squared-curvature gain of `homothetyCompetitor`:
`∫ |κ_ψ|² = ∫ |κ_φ|² - (1 / 2) ∫_{t₀}^{t₁} |κ_φ|²`. -/
theorem homothetyCompetitor_curvatureSqIntegral {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) :
    (homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt).curvatureSqIntegral =
      φ.curvatureSqIntegral - (1 / 2) * ∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖ ^ 2 := by
  set ψ := homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt
  set Δ := t₁ - t₀; set Lψ := φ.length + Δ
  have hψlen : ψ.length = Lψ := homothetyCompetitor_length φ hL hH2 ht₀ ht₁ hlt
  have hψL : 0 < ψ.length := by rw [hψlen]; linarith
  have hψH2 : ψ.MemH2 := homothetyCompetitor_memH2 φ hL hH2 ht₀ ht₁ hlt
  have hII_ψ : ∀ x y, 0 ≤ x → x ≤ y → y ≤ Lψ →
      IntervalIntegrable (fun s ↦ ‖ψ.curvatureVec s‖ ^ 2) volume x y := fun x y hx hxy hy ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2
      ((by rw [← hψlen]; exact ψ.integrableOn_curvatureVec_sq hψH2 :
        IntegrableOn (fun s ↦ ‖ψ.curvatureVec s‖ ^ 2) (Ioo 0 Lψ) volume).mono_set
        (Ioo_subset_Ioo hx hy))
  have hII_φ : ∀ x y, 0 ≤ x → x ≤ y → y ≤ φ.length →
      IntervalIntegrable (fun s ↦ ‖φ.curvatureVec s‖ ^ 2) volume x y := fun x y hx hxy hy ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hxy).2
      ((φ.integrableOn_curvatureVec_sq hH2).mono_set (Ioo_subset_Ioo hx hy))
  have h_left : ∫ s in (0 : ℝ)..t₀, ‖ψ.curvatureVec s‖ ^ 2 =
      ∫ s in (0 : ℝ)..t₀, ‖φ.curvatureVec s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht₀, intervalIntegral.integral_of_le ht₀,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hev : (ψ : ℝ → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 s] φ := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
      exact homothetyCompetitor_apply_left φ hL hH2 ht₀ ht₁ hlt hr.2.le
    rw [ψ.curvatureVec_eq_deriv_deriv hψL hψH2 (by rw [hψlen]; exact ⟨hs.1, by linarith [hs.2]⟩),
      φ.curvatureVec_eq_deriv_deriv hL hH2 ⟨hs.1, by linarith [hs.2]⟩, hev.deriv.deriv_eq]
  have h_mid : ∫ s in t₀..(t₀ + 2 * Δ), ‖ψ.curvatureVec s‖ ^ 2 =
      (1 / 2) * ∫ s in t₀..t₁, ‖φ.curvatureVec s‖ ^ 2 := by
    have hcongr : ∫ s in t₀..(t₀ + 2 * Δ), ‖ψ.curvatureVec s‖ ^ 2 =
        ∫ s in t₀..(t₀ + 2 * Δ),
          (1 / 4 : ℝ) * ‖φ.curvatureVec ((1 / 2 : ℝ) * s + t₀ / 2)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsψ : s ∈ Ioo 0 ψ.length := by rw [hψlen]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hm : (t₀ + s) / 2 ∈ Ioo 0 φ.length := ⟨by linarith [hs.1], by linarith [hs.2, ht₁]⟩
      have hderiv_ev : deriv ψ =ᶠ[𝓝 s] fun r ↦ deriv φ ((1 / 2 : ℝ) * r + t₀ / 2) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        have hmr : (t₀ + r) / 2 ∈ Ioo 0 φ.length := ⟨by linarith [hr.1], by linarith [hr.2, ht₁]⟩
        rw [homothetyCompetitor_coe, (homothetyRaw_hasDerivAt_mid φ hL hH2 ht₀ ht₁ hr).deriv,
          ← φ.deriv_of_memH2 hL hH2 hmr, show (t₀ + r) / 2 = (1 / 2 : ℝ) * r + t₀ / 2 by ring]
      rw [ψ.curvatureVec_eq_deriv_deriv hψL hψH2 hsψ, hderiv_ev.deriv_eq,
        deriv_comp_affine (deriv φ) (by norm_num : (1 / 2 : ℝ) ≠ 0) (t₀ / 2) s,
        show (1 / 2 : ℝ) * s + t₀ / 2 = (t₀ + s) / 2 by ring,
        ← φ.curvatureVec_eq_deriv_deriv hL hH2 hm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), mul_pow]; ring_nf
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun u ↦ ‖φ.curvatureVec u‖ ^ 2)
        (by norm_num) (t₀ / 2), show (1 / 2 : ℝ) * t₀ + t₀ / 2 = t₀ by ring,
      show (1 / 2 : ℝ) * (t₀ + 2 * Δ) + t₀ / 2 = t₁ by simp only [Δ]; ring,
      smul_eq_mul, inv_div]; ring
  have h_right : ∫ s in (t₀ + 2 * Δ)..Lψ, ‖ψ.curvatureVec s‖ ^ 2 =
      ∫ s in t₁..φ.length, ‖φ.curvatureVec s‖ ^ 2 := by
    have hcongr : ∫ s in (t₀ + 2 * Δ)..Lψ, ‖ψ.curvatureVec s‖ ^ 2 =
        ∫ s in (t₀ + 2 * Δ)..Lψ, ‖φ.curvatureVec (s - Δ)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsψ : s ∈ Ioo 0 ψ.length := by rw [hψlen]; exact ⟨by linarith [hs.1], hs.2⟩
      have hm : s - Δ ∈ Ioo 0 φ.length := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hderiv_ev : deriv ψ =ᶠ[𝓝 s] fun r ↦ deriv φ (1 * r + (-Δ)) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
        have hmr : r - Δ ∈ Ioo 0 φ.length := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        rw [homothetyCompetitor_coe, (homothetyRaw_hasDerivAt_right φ hL hH2 ht₀ hlt hr).deriv,
          ← φ.deriv_of_memH2 hL hH2 hmr, one_mul, ← sub_eq_add_neg]
      rw [ψ.curvatureVec_eq_deriv_deriv hψL hψH2 hsψ, hderiv_ev.deriv_eq,
        deriv_comp_affine (deriv φ) one_ne_zero (-Δ) s, one_smul, one_mul, ← sub_eq_add_neg,
        ← φ.curvatureVec_eq_deriv_deriv hL hH2 hm]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u ↦ ‖φ.curvatureVec u‖ ^ 2) Δ,
      show t₀ + 2 * Δ - Δ = t₁ by simp only [Δ]; ring,
      show Lψ - Δ = φ.length by simp only [Lψ]; ring]
  rw [ArcLengthCurve.curvatureSqIntegral_def, hψlen, ArcLengthCurve.curvatureSqIntegral_def,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le hL.le, ← intervalIntegral.integral_of_le hlt.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hII_ψ 0 (t₀ + 2 * Δ) le_rfl (by linarith) (by linarith))
      (hII_ψ (t₀ + 2 * Δ) Lψ (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hII_ψ 0 t₀ le_rfl ht₀ (by linarith)) (hII_ψ t₀ (t₀ + 2 * Δ) ht₀ (by linarith) (by linarith)),
    h_left, h_mid, h_right,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hII_φ 0 t₁ le_rfl (ht₀.trans hlt.le) ht₁) (hII_φ t₁ φ.length (ht₀.trans hlt.le) ht₁ le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hII_φ 0 t₀ le_rfl ht₀ (hlt.le.trans ht₁)) (hII_φ t₀ t₁ ht₀ hlt.le ht₁)]; ring

/-- Distance bound `d(x, Γ_ψ) ≤ d(x, Γ_φ) + (t₁ - t₀)` for every `x ∈ ℝ^d`. -/
theorem infDist_homothetyCompetitor_le {d : ℕ} (φ : ArcLengthCurve d)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) {t₀ t₁ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ φ.length) (hlt : t₀ < t₁) (x : EuclideanSpace ℝ (Fin d)) :
    infDist x (homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt).curveImage ≤
      infDist x φ.curveImage + (t₁ - t₀) := by
  set ψ := homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt; set Δ := t₁ - t₀
  have hψlen : ψ.length = φ.length + Δ := homothetyCompetitor_length φ hL hH2 ht₀ ht₁ hlt
  obtain ⟨y, hy_mem, hy_eq⟩ := φ.isCompact_curveImage.exists_infDist_eq_dist φ.curveImage_nonempty x
  rw [ArcLengthCurve.curveImage_def, ← φ.length_eq_domainLen] at hy_mem
  rcases hy_mem with ⟨s, hs, rfl⟩; have hΔ_nn : 0 ≤ Δ := sub_nonneg.2 hlt.le
  have hmem_of : ∀ u ∈ Icc 0 (φ.length + Δ), ψ u ∈ ψ.curveImage := fun u hu ↦ by
    rw [ArcLengthCurve.curveImage_def, ← ψ.length_eq_domainLen, hψlen]; exact ⟨u, hu, rfl⟩
  rcases le_total s t₀ with hs_le | hs_ge
  · have hmem := hmem_of s ⟨hs.1, hs.2.trans (by linarith)⟩
    rw [homothetyCompetitor_apply_left φ hL hH2 ht₀ ht₁ hlt hs_le] at hmem
    exact (infDist_le_dist_of_mem hmem).trans (by linarith [hy_eq])
  · rcases le_total s t₁ with hs_mid | hs_hi
    · have hmem := hmem_of t₀ ⟨ht₀, by linarith⟩
      rw [homothetyCompetitor_apply_left φ hL hH2 ht₀ ht₁ hlt le_rfl] at hmem
      have hdist : dist (φ s) (φ t₀) ≤ Δ := by
        rw [dist_eq_norm]; refine (φ.norm_apply_sub_le t₀ s).trans ?_
        rw [abs_of_nonneg (sub_nonneg.2 hs_ge)]; linarith
      exact (infDist_le_dist_of_mem hmem).trans
        ((dist_triangle x (φ s) (φ t₀)).trans (by linarith [hy_eq]))
    · have hmem := hmem_of (s + Δ) ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdist : dist (φ s) (ψ (s + Δ)) ≤ Δ := by
        rcases eq_or_lt_of_le hs_hi with hs_eq | hlt_hi
        · rw [← hs_eq, show t₁ + Δ = t₀ + 2 * Δ by simp only [Δ]; ring,
            homothetyCompetitor_apply_mid φ hL hH2 ht₀ ht₁ hlt (by linarith) le_rfl,
            show (t₀ + (t₀ + 2 * Δ)) / 2 = t₁ by simp only [Δ]; ring, dist_eq_norm,
            show φ t₁ - (φ t₀ + (2 : ℝ) • (φ t₁ - φ t₀)) = -(φ t₁ - φ t₀) by module, norm_neg]
          simpa [Δ, abs_of_nonneg hΔ_nn] using φ.norm_apply_sub_le t₀ t₁
        · rw [homothetyCompetitor_apply_right φ hL hH2 ht₀ ht₁ hlt (by simp only [Δ]; linarith),
            add_sub_cancel_right, dist_eq_norm,
            show φ s - (φ s + (φ t₁ - φ t₀)) = -(φ t₁ - φ t₀) by module, norm_neg]
          simpa [Δ, abs_of_nonneg hΔ_nn] using φ.norm_apply_sub_le t₀ t₁
      exact (infDist_le_dist_of_mem hmem).trans
        ((dist_triangle x (φ s) (ψ (s + Δ))).trans (by linarith [hy_eq]))

private theorem minimizer_derivWithin_sub_le_of_lt {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (hlt : t₀ < t₁) (ht₁ : t₁ ≤ φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
      Real.sqrt (2 * (2 * (p * (supportDoubleDiam μ + (t₁ - t₀)) ^ (p - 1) * μ.real univ) +
        lam) / eps) * (t₁ - t₀) := by
  have hL : 0 < φ.length := lt_of_le_of_lt ht₀ (hlt.trans_le ht₁)
  obtain ⟨hH2, -, -, -⟩ := minimizer_length_curvature_confinement_bounds hsupp hlam heps hp hmin
  set ψ := homothetyCompetitor φ hL hH2 ht₀ ht₁ hlt; set Δ := t₁ - t₀
  have hΔ : 0 < Δ := sub_pos.2 hlt; have hψH2 := homothetyCompetitor_memH2 φ hL hH2 ht₀ ht₁ hlt
  have hle := isMinOn_iff.1 hmin ψ (mem_univ ψ)
  rw [curvPenalizedEnergy_of_memH2 _ _ _ _ hH2, curvPenalizedEnergy_of_memH2 _ _ _ _ hψH2,
    EReal.coe_le_coe_iff, avgDistCurveEnergy_def, avgDistCurveEnergy_def,
    homothetyCompetitor_length, homothetyCompetitor_curvatureSqIntegral] at hle
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hC_nn : 0 ≤ supportDoubleDiam μ + Δ := by rw [supportDoubleDiam_def]; positivity
  have hintψ := integrable_infDist_rpow hsupp hp0 ψ.curveImage
  have hintφ := integrable_infDist_rpow hsupp hp0 φ.curveImage
  have hint_diff : (∫ x, infDist x ψ.curveImage ^ p ∂μ) -
      (∫ x, infDist x φ.curveImage ^ p ∂μ) ≤
      p * (supportDoubleDiam μ + Δ) ^ (p - 1) * μ.real univ * Δ := by
    rw [← integral_sub hintψ hintφ]
    refine (integral_mono_ae (hintψ.sub hintφ)
      (integrable_const (p * (supportDoubleDiam μ + Δ) ^ (p - 1) * Δ)) ?_).trans_eq
      (by rw [integral_const, smul_eq_mul]; ring)
    filter_upwards [μ.support_mem_ae] with x hx
    change infDist x ψ.curveImage ^ p - infDist x φ.curveImage ^ p ≤ _
    have hφx := infDist_le_supportDoubleDiam_of_mem_support hsupp hlam heps hp hmin hx
    have hψx := (infDist_homothetyCompetitor_le φ hL hH2 ht₀ ht₁ hlt x).trans
      (add_le_add hφx le_rfl)
    rcases le_total (infDist x ψ.curveImage) (infDist x φ.curveImage) with hle_x | hge_x
    · have := Real.rpow_le_rpow infDist_nonneg hle_x hp0
      linarith [mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hC_nn (p - 1))) hΔ.le]
    · have hmv := abs_rpow_sub_rpow_le hp infDist_nonneg hψx infDist_nonneg
        (hφx.trans (le_add_of_nonneg_right hΔ.le))
      have hdiff : |infDist x ψ.curveImage - infDist x φ.curveImage| ≤ Δ := by
        rw [abs_of_nonneg (sub_nonneg.2 hge_x)]
        linarith [infDist_homothetyCompetitor_le φ hL hH2 ht₀ ht₁ hlt x]
      have hnn : 0 ≤ p * (supportDoubleDiam μ + Δ) ^ (p - 1) :=
        mul_nonneg hp0 (Real.rpow_nonneg hC_nn _)
      nlinarith [(le_abs_self _).trans hmv]
  have hcurv_gain : eps / 2 * ∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖ ^ 2 ≤
      (2 * (p * (supportDoubleDiam μ + Δ) ^ (p - 1) * μ.real univ) + lam) * Δ := by
    have : 0 ≤ p * (supportDoubleDiam μ + Δ) ^ (p - 1) * μ.real univ * Δ := by positivity
    linarith
  have hcurv_bound : ∫ s in Ioo t₀ t₁, ‖φ.curvatureVec s‖ ^ 2 ≤
      (2 * (2 * (p * (supportDoubleDiam μ + Δ) ^ (p - 1) * μ.real univ) + lam) / eps) * Δ := by
    rw [← le_div_iff₀' (half_pos heps)] at hcurv_gain; exact hcurv_gain.trans_eq (by ring)
  have hsq : ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ^ 2 ≤
      (2 * (2 * (p * (supportDoubleDiam μ + Δ) ^ (p - 1) * μ.real univ) + lam) / eps) * Δ ^ 2 :=
    (φ.norm_derivWithin_sub_sq_le_mul_setIntegral hH2 ht₀ hlt.le ht₁).trans
      ((mul_le_mul_of_nonneg_left hcurv_bound hΔ.le).trans_eq (by ring))
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), Real.sqrt_sq hΔ.le] at hsqrt

/-- **Theorem 1.4 (`\label{1-1}`, repaired for general finite measures)**: For any compactly
supported finite measure `μ` and parameters `λ, ε > 0`, `p ≥ 1`, every minimizer `φ` of
`ℰ_μ^{λ,ε,p}` has Lipschitz-continuous derivative on `[0, L(φ)]` with Lipschitz constant at most
`derivLipschitzBound μ lam eps p`. -/
theorem minimizer_deriv_lipschitz {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 φ.length) (ht₁ : t₁ ∈ Icc 0 φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
      derivLipschitzBound μ lam eps p * |t₁ - t₀| := by
  wlog hle : t₀ ≤ t₁ generalizing t₀ t₁
  · rw [norm_sub_rev, abs_sub_comm]; exact this ht₁ ht₀ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  set Δ := t₁ - t₀; have hΔ : 0 < Δ := sub_pos.2 hlt; rw [abs_of_nonneg hΔ.le]
  let f : ℝ → ℝ := fun δ ↦
    Real.sqrt (2 * (2 * (p * (supportDoubleDiam μ + δ) ^ (p - 1) * μ.real univ) + lam) / eps) * Δ
  have hboundN : ∀ N : ℕ, ‖derivWithin φ (Icc 0 φ.length) t₁ -
      derivWithin φ (Icc 0 φ.length) t₀‖ ≤ f (Δ / (N + 1 : ℝ)) := fun N ↦ by
    let h : ℝ := Δ / (N + 1 : ℝ); have hh : 0 < h := by positivity
    let s : ℕ → ℝ := fun k ↦ t₀ + (k : ℝ) * h
    have hs_mem : ∀ k ≤ N + 1, s k ∈ Icc 0 φ.length := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (N + 1 : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) * h ≤ Δ := by
        rw [show h = Δ / (N + 1 : ℝ) from rfl, ← mul_div_assoc]
        exact div_le_of_le_mul₀ (by positivity) hΔ.le (by nlinarith)
      exact ⟨by linarith [ht₀.1, mul_nonneg (Nat.cast_nonneg k) hh.le], by linarith [ht₁.2]⟩
    have htele : derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀ =
        ∑ k ∈ Finset.range (N + 1), (derivWithin φ (Icc 0 φ.length) (s (k + 1)) -
          derivWithin φ (Icc 0 φ.length) (s k)) := by
      have hsum := Finset.sum_range_sub (fun k ↦ derivWithin φ (Icc 0 φ.length) (s k)) (N + 1)
      have hs0 : s 0 = t₀ := by simp [s]
      have hsN : s (N + 1) = t₁ := by
        simp only [s, h]; push_cast; have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]; ring
      rw [hs0, hsN] at hsum; exact hsum.symm
    have hstep : ∀ k ∈ Finset.range (N + 1), ‖derivWithin φ (Icc 0 φ.length) (s (k + 1)) -
        derivWithin φ (Icc 0 φ.length) (s k)‖ ≤ Real.sqrt (2 * (2 * (p * (supportDoubleDiam μ + h) ^
          (p - 1) * μ.real univ) + lam) / eps) * h := fun k hk ↦ by
      have hk_lt := Finset.mem_range.1 hk
      have hdiff_k : s (k + 1) - s k = h := by dsimp only [s]; push_cast; ring
      simpa only [hdiff_k] using minimizer_derivWithin_sub_le_of_lt hsupp hlam heps hp hmin
        (hs_mem k hk_lt.le).1 (by dsimp only [s]; push_cast; linarith) (hs_mem (k + 1) hk_lt).2
    refine (htele ▸ norm_sum_le _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm _ h, ← mul_assoc]
    dsimp only [f, h]; push_cast; have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hpos]
  have hf_lim : Tendsto (fun N : ℕ ↦ f (Δ / (N + 1 : ℝ))) atTop
      (𝓝 (derivLipschitzBound μ lam eps p * Δ)) := by
    rw [← show f 0 = derivLipschitzBound μ lam eps p * Δ by simp [f, derivLipschitzBound_def]]
    have hdiv_lim : Tendsto (fun N : ℕ ↦ Δ / (N + 1 : ℝ)) atTop (𝓝 0) := by
      rw [show (fun N : ℕ ↦ Δ / (N + 1 : ℝ)) = fun N : ℕ ↦ Δ * ((1 : ℝ) / (N + 1 : ℝ)) from
        funext fun N ↦ by ring]
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N + 1 : ℝ)) atTop (𝓝 0))
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · simp [f]
    · have hrpow : Continuous (fun δ : ℝ ↦ (supportDoubleDiam μ + δ) ^ (p - 1)) :=
        (continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr (sub_nonneg.2 hp_gt.le)
      exact (((((continuous_const.mul ((continuous_const.mul hrpow).mul
        continuous_const)).add continuous_const).const_mul 2 |>.div_const eps).sqrt.mul
        continuous_const).continuousAt.tendsto).comp hdiv_lim
  exact ge_of_tendsto hf_lim (Eventually.of_forall hboundN)

/-- Probability-measure specialization of `minimizer_deriv_lipschitz`, recovering the exact bound
`Y(diam supp μ, λ, p, ε)` from Theorem 1.4 (`\label{1-1}`, `\eqref{Y}`–`\eqref{cal2}`). -/
theorem paper_minimizer_deriv_lipschitz_of_isProbabilityMeasure {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 φ.length) (ht₁ : t₁ ∈ Icc 0 φ.length) :
    ‖derivWithin φ (Icc 0 φ.length) t₁ - derivWithin φ (Icc 0 φ.length) t₀‖ ≤
      paperDerivLipschitzBound μ lam eps p * |t₁ - t₀| := by
  rw [← derivLipschitzBound_eq_paper_of_isProbabilityMeasure μ lam eps p]
  exact minimizer_deriv_lipschitz hsupp hlam heps hp hmin ht₀ ht₁

/-- Bundled `LipschitzWith` regularity of the tangent map `φ.tangentMap` on `[0, L(φ)]` for any
positive-length minimizer `φ` of `ℰ_μ^{λ,ε,p}`. -/
theorem minimizer_lipschitzWith_tangentMap {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hsupp : IsCompact μ.support)
    {lam eps p : ℝ} (hlam : 0 < lam) (heps : 0 < eps) (hp : 1 ≤ p)
    {φ : ArcLengthCurve d} (hmin : IsMinOn (curvPenalizedEnergy μ lam eps p) univ φ)
    (hL : 0 < φ.length) (hH2 : φ.MemH2) :
    LipschitzWith (Real.toNNReal (derivLipschitzBound μ lam eps p)) (φ.tangentMap hL hH2) := by
  refine lipschitzWith_iff_dist_le_mul.2 fun s t ↦ ?_
  rw [Real.coe_toNNReal _ (by rw [derivLipschitzBound_def]; exact Real.sqrt_nonneg _),
    dist_eq_norm, Subtype.dist_eq, Real.dist_eq,
    ← φ.derivWithin_Icc_of_memH2 hL hH2 s.2, ← φ.derivWithin_Icc_of_memH2 hL hH2 t.2]
  exact minimizer_deriv_lipschitz hsupp hlam heps hp hmin t.2 s.2

end Papers.arxiv_2012_14532
