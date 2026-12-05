module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Dheyab Khalaf, Xiangjun Wang,
   "Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients",
   arXiv:2009.06449v1, https://arxiv.org/abs/2009.06449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2009_06449.Preparations

/-!
# Picard Successive Approximations Eq. (2)

Formalizes the Volterra Picard successive approximation operator Eq. (2) (`main.tex` lines
299–304) for Anas Dheyab Khalaf and Xiangjun Wang, *Stochastic Volterra integral equations with
jumps and non-Lipschitz coefficients* (`arXiv:2009.06449v1`).

## Main declarations

* `Papers.arxiv_2009_06449.picardStep`,
  `Papers.arxiv_2009_06449.isStronglyProgressive_picardStep`,
  `Papers.arxiv_2009_06449.picardStep_ae_eq_and_memLp`:
  one step of the jump Volterra Picard operator Eq. (2), returning a globally strongly
  `ℱ`-progressive process with fixed-time `L²(P)` estimate.
* `Papers.arxiv_2009_06449.picardIterate`,
  `Papers.arxiv_2009_06449.picardIterate_zero`,
  `Papers.arxiv_2009_06449.picardIterate_succ`,
  `Papers.arxiv_2009_06449.isStronglyProgressive_picardIterate`,
  `Papers.arxiv_2009_06449.memLp_picardIterate`,
  `Papers.arxiv_2009_06449.memLp_prod_picardIterate`,
  `Papers.arxiv_2009_06449.picardIterate_succ_ae_eq`:
  the successive approximations `x^0 = φ`, `x^{k+1} = 𝒯(x^k)` of Eq. (2).

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Eq. (2) (lines 299–304): `picardStep`, `picardIterate`, `picardIterate_succ_ae_eq`.
  * Eq. (4) (line 318): `norm_add_four_sq_le`, `norm_add_three_sq_le`.

## Formalization notes

None in Eq. (2) itself; see `Papers.arxiv_2009_06449.PicardBounds`,
`Papers.arxiv_2009_06449.ErrataCounterexamples`, and `README.md` (`## Formalization Notes`) for
Section 3 bounds and counterexamples.
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

section PicardScheme

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
  {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {N : Ω → Measure (ℝ≥0 × JumpSpace n)}
  {ν : Measure (JumpSpace n)} [SigmaFinite ν] {P : Measure Ω}

/-! ### Picard successive approximations Eq. (2) (`main.tex` lines 299–304) -/

/-- One step of the Volterra Picard operator
`𝒯(X)(t) = φ(t) + ∫_0^t f(t, s, X(s)) ds + ∫_0^t g(t, s, X_pred(s)) dW_s
  + ∫_0^t ∫_{R₀} h(t, s, X_pred(s), ξ) Ñ(ds, dξ)` on `[0, T]` (`main.tex` Eq. (2)),
returning a globally strongly `ℱ`-progressive process. -/
def picardStep (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hX_prog : IsStronglyProgressive ℱ X)
    (hX_lp : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure T).prod P)) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
  let _ := hN.isProbabilityMeasure
  let V := (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose
  have hV_pred : IsStronglyPredictable ℱ V :=
    (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.1
  have hV_ae : Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry X :=
    (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.2 T
  have hV_lp : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hX_lp.ae_eq hV_ae.symm
  fun t ω ↦
    φ t ω +
      (∫ s in Set.Ioc 0 t,
        (if t ≤ T then coef.f t s (X s ω) else 0) ∂TauCeti.nnvolume) +
      volterraItoIntegral hW hc (brownianKernel coef T V)
        (stronglyMeasurable_brownianKernel coef T hV_pred)
        (euclideanBrownianIntegrable_brownianKernel hH1 hV_pred hV_lp) t ω +
      volterraCompensatedPoissonIntegral hN (poissonKernel coef T V)
        (stronglyMeasurable_poissonKernel coef T hV_pred)
        (isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hV_pred hV_lp) t ω

/-- `picardStep` produces a globally strongly `ℱ`-progressive process whenever `φ` and `X` are
strongly `ℱ`-progressive. -/
theorem isStronglyProgressive_picardStep (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    {φ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hX_prog : IsStronglyProgressive ℱ X)
    (hX_lp : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure T).prod P)) :
    IsStronglyProgressive ℱ (picardStep hW hc hN hH1 φ X hX_prog hX_lp) := by
  have := hN.isProbabilityMeasure
  let V := (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose
  have hV_pred : IsStronglyPredictable ℱ V :=
    (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.1
  have hV_ae : Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry X :=
    (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.2 T
  have hV_lp : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hX_lp.ae_eq hV_ae.symm
  have hdrift : IsStronglyProgressive ℱ (fun t ω ↦
      ∫ s in Set.Ioc 0 t, (if t ≤ T then coef.f t s (X s ω) else 0) ∂TauCeti.nnvolume) :=
    isStronglyProgressive_volterraBochnerIntegral
      (stronglyMeasurable_driftKernel_on_Iic coef T hX_prog)
  have hito := isStronglyProgressive_volterraItoIntegral hW hc (brownianKernel coef T V)
    (stronglyMeasurable_brownianKernel coef T hV_pred)
    (euclideanBrownianIntegrable_brownianKernel hH1 hV_pred hV_lp)
  have hpois := isStronglyProgressive_volterraCompensatedPoissonIntegral hN
    (poissonKernel coef T V)
    (stronglyMeasurable_poissonKernel coef T hV_pred)
    (isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hV_pred hV_lp)
  intro S
  exact (((hφ_prog S).add (hdrift S)).add (hito S)).add (hpois S)

/-- Pointwise four-term norm-square inequality
`‖a₁ + a₂ + a₃ + a₄‖² ≤ 4 (‖a₁‖² + ‖a₂‖² + ‖a₃‖² + ‖a₄‖²)` (`main.tex` Eq. (4) for `m = 4`). -/
lemma norm_add_four_sq_le {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ a₄ : E) :
    ‖a₁ + a₂ + a₃ + a₄‖ ^ 2 ≤ 4 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2) := by
  have h1 : ‖a₁ + a₂ + a₃ + a₄‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ := by
    linarith [norm_add_le (a₁ + a₂ + a₃) a₄, norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
  have h2 : (‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖) ^ 2 ≤
      4 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2 + ‖a₄‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖), sq_nonneg (‖a₁‖ - ‖a₃‖), sq_nonneg (‖a₁‖ - ‖a₄‖),
      sq_nonneg (‖a₂‖ - ‖a₃‖), sq_nonneg (‖a₂‖ - ‖a₄‖), sq_nonneg (‖a₃‖ - ‖a₄‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Pointwise three-term norm-square inequality
`‖a₁ + a₂ + a₃‖² ≤ 3 (‖a₁‖² + ‖a₂‖² + ‖a₃‖²)` (`main.tex` Eq. (4) for `m = 3`). -/
lemma norm_add_three_sq_le {E : Type*} [SeminormedAddCommGroup E] (a₁ a₂ a₃ : E) :
    ‖a₁ + a₂ + a₃‖ ^ 2 ≤ 3 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2) := by
  have h1 : ‖a₁ + a₂ + a₃‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖a₃‖ := by
    linarith [norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
  have h2 : (‖a₁‖ + ‖a₂‖ + ‖a₃‖) ^ 2 ≤ 3 * (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₃‖ ^ 2) := by
    nlinarith [sq_nonneg (‖a₁‖ - ‖a₂‖), sq_nonneg (‖a₁‖ - ‖a₃‖), sq_nonneg (‖a₂‖ - ‖a₃‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Cauchy–Schwarz on `(0, t]` with respect to `TauCeti.nnvolume`:
`‖∫_{s ∈ (0, t]} u(s) ds‖² ≤ t * ∫_{s ∈ (0, t]} ‖u(s)‖² ds` whenever `‖u‖²` is integrable on
`timeMeasure t`. -/
lemma norm_integral_Ioc_sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ≥0} {u : ℝ≥0 → E}
    (hu_sq : Integrable (fun s ↦ ‖u s‖ ^ 2) (TauCeti.Probability.timeMeasure t)) :
    ‖∫ s in Set.Ioc 0 t, u s ∂TauCeti.nnvolume‖ ^ 2 ≤
      (t : ℝ) * ∫ s, ‖u s‖ ^ 2 ∂(TauCeti.Probability.timeMeasure t) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with rfl | ht_pos
  · simp
  · have htm_eq : TauCeti.nnvolume.restrict (Set.Ioc 0 t) = TauCeti.Probability.timeMeasure t := by
      rw [TauCeti.nnvolume_def, timeMeasure_def]
    rw [htm_eq]
    have hmeas_real : (TauCeti.Probability.timeMeasure t).real Set.univ = (t : ℝ) := by
      rw [Measure.real, timeMeasure_def, Measure.restrict_apply MeasurableSet.univ,
        Set.univ_inter, ← TauCeti.nnvolume_def, TauCeti.nnvolume_Ioc, tsub_zero,
        ENNReal.coe_toReal]
    have hu_int : Integrable (fun s ↦ ‖u s‖) (TauCeti.Probability.timeMeasure t) := by
      have hdom : Integrable (fun s ↦ 1 + ‖u s‖ ^ 2) (TauCeti.Probability.timeMeasure t) :=
        (integrable_const (1 : ℝ)).add hu_sq
      have hm : AEStronglyMeasurable (fun s ↦ ‖u s‖) (TauCeti.Probability.timeMeasure t) := by
        have hsqrt : (fun s ↦ ‖u s‖) = fun s ↦ Real.sqrt (‖u s‖ ^ 2) := by
          ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
        rw [hsqrt]
        exact Real.continuous_sqrt.comp_aestronglyMeasurable hu_sq.aestronglyMeasurable
      refine Integrable.mono' hdom hm (.of_forall fun s ↦ ?_)
      rw [Real.norm_eq_abs, abs_norm]
      nlinarith [sq_nonneg (‖u s‖ - 1)]
    have hnorm_le : ‖∫ s, u s ∂(TauCeti.Probability.timeMeasure t)‖ ≤
        ∫ s, ‖u s‖ ∂(TauCeti.Probability.timeMeasure t) := norm_integral_le_integral_norm u
    have hcs : (∫ s, ‖u s‖ ∂(TauCeti.Probability.timeMeasure t)) ^ 2 ≤
        (t : ℝ) * ∫ s, ‖u s‖ ^ 2 ∂(TauCeti.Probability.timeMeasure t) := by
      let c : ℝ := (∫ s, ‖u s‖ ∂(TauCeti.Probability.timeMeasure t)) / (t : ℝ)
      have h0 : 0 ≤ ∫ s, (‖u s‖ - c) ^ 2 ∂(TauCeti.Probability.timeMeasure t) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexp : (fun s ↦ (‖u s‖ - c) ^ 2) =
          fun s ↦ ‖u s‖ ^ 2 + (-(2 * c) * ‖u s‖ + c ^ 2) := by ext s; ring
      have hc1 : Integrable (fun s ↦ -(2 * c) * ‖u s‖) (TauCeti.Probability.timeMeasure t) :=
        hu_int.const_mul (-(2 * c))
      have hc2 : Integrable (fun _ : ℝ≥0 ↦ c ^ 2) (TauCeti.Probability.timeMeasure t) :=
        integrable_const (c ^ 2)
      have hc12 : Integrable (fun s ↦ -(2 * c) * ‖u s‖ + c ^ 2)
          (TauCeti.Probability.timeMeasure t) := hc1.add hc2
      rw [hexp, integral_add hu_sq hc12, integral_add hc1 hc2,
        integral_const_mul, integral_const, hmeas_real, smul_eq_mul] at h0
      have ht_ne : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht_pos.ne'
      have hmul : (t : ℝ) * (∫ s, ‖u s‖ ^ 2 ∂(TauCeti.Probability.timeMeasure t) +
          (-(2 * c) * ∫ s, ‖u s‖ ∂(TauCeti.Probability.timeMeasure t) + (t : ℝ) * c ^ 2)) =
          (t : ℝ) * ∫ s, ‖u s‖ ^ 2 ∂(TauCeti.Probability.timeMeasure t) -
            (∫ s, ‖u s‖ ∂(TauCeti.Probability.timeMeasure t)) ^ 2 := by
        dsimp [c]; field_simp [ht_ne]; ring
      have hprod := mul_nonneg (NNReal.coe_nonneg t) h0
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- Fixed-time almost-sure Volterra representation and `L²(P)` estimate for `picardStep` on
`[0, T]`:
`E‖𝒯(X)(t)‖² ≤ 4 E‖φ(t)‖² + 12 C T̃ ∫_{(0, t] × Ω} (1 + ‖X(s, ω)‖²) d(s, ω)`. -/
theorem picardStep_ae_eq_and_memLp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    {φ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    (hX_prog : IsStronglyProgressive ℱ X)
    (hX_lp : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure T).prod P))
    {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hv_pred : IsStronglyPredictable ℱ v)
    (hv_ae : Function.uncurry v =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry X)
    {t : ℝ≥0} (ht : t ≤ T) :
    (picardStep hW hc hN hH1 φ X hX_prog hX_lp t =ᵐ[P] fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω) ∧
      MemLp (picardStep hW hc hN hH1 φ X hX_prog hX_lp t) 2 P ∧
      ∫ ω, ‖picardStep hW hc hN hH1 φ X hX_prog hX_lp t ω‖ ^ 2 ∂P ≤
        4 * ∫ ω, ‖φ t ω‖ ^ 2 ∂P +
          12 * C * tildeT T *
            ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) := by
  have := hN.isProbabilityMeasure
  let V := (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose
  have hV_pred : IsStronglyPredictable ℱ V :=
    (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.1
  have hV_ae : Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry X :=
    (hX_prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.2 T
  have hV_lp : MemLp (Function.uncurry V) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hX_lp.ae_eq hV_ae.symm
  have hv_lp : MemLp (Function.uncurry v) 2 ((TauCeti.Probability.timeMeasure T).prod P) :=
    hX_lp.ae_eq hv_ae.symm
  have hito_vol := volterraItoIntegral_ae_eq hW hc (brownianKernel coef T V)
    (stronglyMeasurable_brownianKernel coef T hV_pred)
    (euclideanBrownianIntegrable_brownianKernel hH1 hV_pred hV_lp) t
  have hpois_vol := volterraCompensatedPoissonIntegral_ae_eq hN (poissonKernel coef T V)
    (stronglyMeasurable_poissonKernel coef T hV_pred)
    (isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hV_pred hV_lp) t
  simp only [brownianKernel_of_le coef ht] at hito_vol
  simp only [poissonKernel_of_le coef ht] at hpois_vol
  have hle_meas := timeMeasure_prod_mono P ht
  have hV_eq_v : Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
      Function.uncurry v := ae_mono hle_meas (hV_ae.trans hv_ae.symm)
  have hbi_V := euclideanBrownianIntegrable_brownianKernel hH1 hV_pred hV_lp t
  have hbi_v := euclideanBrownianIntegrable_brownianKernel hH1 hv_pred hv_lp t
  have hpi_V := isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hV_pred hV_lp t
  have hpi_v := isEuclideanCompensatedPoissonIntegrable_poissonKernel hH1 hv_pred hv_lp t
  simp only [brownianKernel_of_le coef ht] at hbi_V hbi_v
  simp only [poissonKernel_of_le coef ht] at hpi_V hpi_v
  obtain ⟨hito_Vv, hpois_Vv⟩ := stochasticVolterra_congr_of_ae_eq hW hc hN coef hv_pred
    hbi_V hpi_V hV_eq_v
  have hae_rep : picardStep hW hc hN hH1 φ X hX_prog hX_lp t =ᵐ[P] fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω := by
    filter_upwards [hito_vol, hpois_vol, hito_Vv, hpois_Vv] with ω h1 h2 h3 h4
    dsimp [picardStep]
    have hint_eq : (∫ s in Set.Ioc 0 t,
        (if t ≤ T then coef.f t s (X s ω) else 0) ∂TauCeti.nnvolume) =
        ∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume := by
      simp [ht]
    rw [hint_eq, h1, h2, h3, h4]
  have hX_t : MemLp (Function.uncurry X) 2 ((TauCeti.Probability.timeMeasure t).prod P) :=
    hX_lp.mono_measure hle_meas
  have hs_le := ae_fst_le_timeMeasure_prod (P := P) t
  have hdom_X : Integrable (fun p : ℝ≥0 × Ω ↦ C * (1 + ‖X p.1 p.2‖ ^ 2))
      ((TauCeti.Probability.timeMeasure t).prod P) :=
    ((integrable_const (1 : ℝ)).add hX_t.norm.integrable_sq).const_mul C
  have hf_asm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (X p.1 p.2))
      ((TauCeti.Probability.timeMeasure t).prod P) := by
    have hV_sm : StronglyMeasurable (Function.uncurry V) :=
      (hV_pred.mono ℱ.predictable_le_prod)
    have hfV_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ coef.f t p.1 (V p.1 p.2)) :=
      coef.measurable_f.comp_measurable
        ((@measurable_const ℝ≥0 (ℝ≥0 × Ω) inferInstance inferInstance t).prodMk
          (measurable_fst.prodMk hV_sm.measurable))
    have hV_ae_t : Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
        Function.uncurry X := ae_mono hle_meas hV_ae
    refine hfV_sm.aestronglyMeasurable.congr ?_
    exact hV_ae_t.mono fun ⟨s, ω⟩ h ↦ by
      simp only [Function.uncurry_apply_pair] at h; simp [h]
  have hf_sq_int : Integrable (fun p : ℝ≥0 × Ω ↦ ‖coef.f t p.1 (X p.1 p.2)‖ ^ 2)
      ((TauCeti.Probability.timeMeasure t).prod P) := by
    refine Integrable.mono' hdom_X (hf_asm.norm.pow 2) ?_
    filter_upwards [hs_le] with ⟨s, ω⟩ hst
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hH1.norm_f_sq_le hst ht (X s ω)
  have hdr_prog : IsStronglyProgressive ℱ (fun t' ω ↦
      ∫ s in Set.Ioc 0 t', (if t' ≤ T then coef.f t' s (X s ω) else 0) ∂TauCeti.nnvolume) :=
    isStronglyProgressive_volterraBochnerIntegral
      (stronglyMeasurable_driftKernel_on_Iic coef T hX_prog)
  have hdr_sm_t : StronglyMeasurable (fun ω ↦
      ∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) := by
    have hsm := (hdr_prog.stronglyAdapted t).mono (ℱ.le t)
    simpa [ht] using hsm
  have hdr_ae_slice : ∀ᵐ ω ∂P,
      Integrable (fun s ↦ ‖coef.f t s (X s ω)‖ ^ 2) (TauCeti.Probability.timeMeasure t) :=
    hf_sq_int.prod_left_ae
  have hdr_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hdr_sm_t.aestronglyMeasurable]
    have hdom_dr : Integrable
        (fun ω ↦ (t : ℝ) * ∫ s, ‖coef.f t s (X s ω)‖ ^ 2 ∂(TauCeti.Probability.timeMeasure t)) P :=
      hf_sq_int.integral_prod_right.const_mul (t : ℝ)
    refine Integrable.mono' hdom_dr (hdr_sm_t.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [hdr_ae_slice] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_integral_Ioc_sq_le hω
  have hito_lp : MemLp (euclideanItoIntegral hW
      (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t) 2 P :=
    memLp_euclideanItoIntegral hW hc hbi_v t
  have hpois_lp : MemLp (euclideanCompensatedPoissonIntegral ℱ N ν P
      (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t) 2 P :=
    memLp_euclideanCompensatedPoissonIntegral hN hpi_v t
  have hsum_lp : MemLp (fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω) 2 P :=
    (((hφ_lp t ht).add hdr_lp).add hito_lp).add hpois_lp
  have hstep_lp : MemLp (picardStep hW hc hN hH1 φ X hX_prog hX_lp t) 2 P :=
    hsum_lp.ae_eq hae_rep.symm
  refine ⟨hae_rep, hstep_lp, ?_⟩
  have h1_int : Integrable (fun ω ↦ ‖φ t ω‖ ^ 2) P := (hφ_lp t ht).norm.integrable_sq
  have h2_int : Integrable (fun ω ↦ ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2)
      P := hdr_lp.norm.integrable_sq
  have h3_int : Integrable (fun ω ↦ ‖euclideanItoIntegral hW
      (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω‖ ^ 2) P :=
    hito_lp.norm.integrable_sq
  have h4_int : Integrable (fun ω ↦ ‖euclideanCompensatedPoissonIntegral ℱ N ν P
      (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω‖ ^ 2) P :=
    hpois_lp.norm.integrable_sq
  have hnorm_eq : ∫ ω, ‖picardStep hW hc hN hH1 φ X hX_prog hX_lp t ω‖ ^ 2 ∂P =
      ∫ ω, ‖φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω‖ ^ 2 ∂P :=
    integral_congr_ae (hae_rep.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have h4_le : ∫ ω, ‖φ t ω +
        (∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω‖ ^ 2 ∂P ≤
      4 * (∫ ω, ‖φ t ω‖ ^ 2 ∂P +
        ∫ ω, ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2 ∂P +
        ∫ ω, ‖euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω‖ ^ 2 ∂P +
        ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω‖ ^ 2 ∂P) := by
    have h12_int : Integrable (fun ω ↦ ‖φ t ω‖ ^ 2 +
        ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2) P := h1_int.add h2_int
    have h123_int : Integrable (fun ω ↦ ‖φ t ω‖ ^ 2 +
        ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2 +
        ‖euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω‖ ^ 2) P := h12_int.add h3_int
    have h1234_int : Integrable (fun ω ↦ ‖φ t ω‖ ^ 2 +
        ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2 +
        ‖euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω‖ ^ 2 +
        ‖euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω‖ ^ 2) P :=
      h123_int.add h4_int
    have hle := integral_mono hsum_lp.norm.integrable_sq (h1234_int.const_mul 4)
      fun ω ↦ norm_add_four_sq_le _ _ _ _
    rw [integral_const_mul, integral_add h123_int h4_int, integral_add h12_int h3_int,
      integral_add h1_int h2_int] at hle
    exact hle
  have hv_eq_X_t : Function.uncurry v =ᵐ[(TauCeti.Probability.timeMeasure t).prod P]
      Function.uncurry X := ae_mono hle_meas hv_ae
  have hv_t : MemLp (Function.uncurry v) 2 ((TauCeti.Probability.timeMeasure t).prod P) :=
    hX_t.ae_eq hv_eq_X_t.symm
  have hdom_v : Integrable (fun p : ℝ≥0 × Ω ↦ C * (1 + ‖v p.1 p.2‖ ^ 2))
      ((TauCeti.Probability.timeMeasure t).prod P) :=
    ((integrable_const (1 : ℝ)).add hv_t.norm.integrable_sq).const_mul C
  have hdom_v_eq_X : ∫ p, C * (1 + ‖v p.1 p.2‖ ^ 2)
      ∂((TauCeti.Probability.timeMeasure t).prod P) =
      C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hv_eq_X_t.mono fun ⟨s, ω⟩ h ↦ by
      simp only [Function.uncurry_apply_pair] at h; simp [h])
  have hdr_bound : ∫ ω, ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2 ∂P ≤
      tildeT T *
        (C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P)) := by
    have hcs_int : ∫ ω, ‖∫ s in Set.Ioc 0 t, coef.f t s (X s ω) ∂TauCeti.nnvolume‖ ^ 2 ∂P ≤
        (t : ℝ) * ∫ p, ‖coef.f t p.1 (X p.1 p.2)‖ ^ 2
          ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      have h1 := integral_mono_ae h2_int (hf_sq_int.integral_prod_right.const_mul (t : ℝ))
        (hdr_ae_slice.mono fun ω hω ↦ norm_integral_Ioc_sq_le hω)
      rwa [integral_const_mul, ← integral_prod_symm _ hf_sq_int] at h1
    have hf_le : ∫ p, ‖coef.f t p.1 (X p.1 p.2)‖ ^ 2
        ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
        C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      rw [← integral_const_mul]
      exact integral_mono_ae hf_sq_int hdom_X
        (hs_le.mono fun ⟨s, ω⟩ hst ↦ hH1.norm_f_sq_le hst ht (X s ω))
    have hnn_int : 0 ≤ C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P) :=
      mul_nonneg hH1.C_pos.le (integral_nonneg fun _ ↦ by positivity)
    exact hcs_int.trans ((mul_le_mul_of_nonneg_left hf_le (NNReal.coe_nonneg t)).trans
      (mul_le_mul_of_nonneg_right ((NNReal.coe_le_coe.mpr ht).trans (coe_le_tildeT T)) hnn_int))
  have hito_bound : ∫ ω, ‖euclideanItoIntegral hW
      (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω‖ ^ 2 ∂P ≤
      tildeT T *
        (C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P)) := by
    rw [integral_norm_sq_euclideanItoIntegral hW hc hbi_v t]
    have h1 : ∫ p, ‖if p.1 ≤ t then coef.g t p.1 (v p.1 p.2) else 0‖ ^ 2
        ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
        C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      rw [← hdom_v_eq_X]
      refine integral_mono_ae ?_ hdom_v (hs_le.mono fun ⟨s, ω⟩ hst ↦ ?_)
      · exact ((euclideanBrownianIntegrable_iff_memLp.mp hbi_v).2 t).norm.integrable_sq
      · simp only [hst, ↓reduceIte]
        exact hH1.norm_g_sq_le hst ht (v s ω)
    have hnn_int : 0 ≤ C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P) :=
      mul_nonneg hH1.C_pos.le (integral_nonneg fun _ ↦ by positivity)
    exact h1.trans (le_mul_of_one_le_left hnn_int (one_le_tildeT T))
  have hpois_bound : ∫ ω, ‖euclideanCompensatedPoissonIntegral ℱ N ν P
      (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω‖ ^ 2 ∂P ≤
      tildeT T *
        (C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P)) := by
    rw [integral_norm_sq_euclideanCompensatedPoissonIntegral hN hpi_v t]
    have hp_int : Integrable (fun p : (ℝ≥0 × Ω) × JumpSpace n ↦
        ‖if p.1.1 ≤ t then coef.h t p.1.1 (v p.1.1 p.1.2) p.2 else 0‖ ^ 2)
        (((TauCeti.Probability.timeMeasure t).prod P).prod ν) :=
      ((isEuclideanCompensatedPoissonIntegrable_iff_memLp.mp hpi_v).2 t).norm.integrable_sq
    have h1 : ∫ p : (ℝ≥0 × Ω) × JumpSpace n,
        ‖if p.1.1 ≤ t then coef.h t p.1.1 (v p.1.1 p.1.2) p.2 else 0‖ ^ 2
        ∂(((TauCeti.Probability.timeMeasure t).prod P).prod ν) ≤
        C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure t).prod P) := by
      rw [integral_prod _ hp_int, ← hdom_v_eq_X]
      refine integral_mono_ae hp_int.integral_prod_left hdom_v (hs_le.mono fun ⟨s, ω⟩ hst ↦ ?_)
      simp only [hst, ↓reduceIte]
      exact hH1.integral_h_sq_le hst ht (v s ω)
    have hnn_int : 0 ≤ C * ∫ p, (1 + ‖X p.1 p.2‖ ^ 2)
        ∂((TauCeti.Probability.timeMeasure t).prod P) :=
      mul_nonneg hH1.C_pos.le (integral_nonneg fun _ ↦ by positivity)
    exact h1.trans (le_mul_of_one_le_left hnn_int (one_le_tildeT T))
  rw [hnorm_eq]
  linarith [h4_le, hdr_bound, hito_bound, hpois_bound]

/-- Bundled Picard iterate carrying strong progressiveness, fixed-time `L²(P)` membership, a
uniform second-moment bound on `[0, T]`, and `L²((timeMeasure T).prod P)` membership. -/
private structure PicardIterateBundle (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)) where
  val : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)
  prog : IsStronglyProgressive ℱ val
  memLp_eval : ∀ t ≤ T, MemLp (val t) 2 P
  bdd_eval : ∃ M : ℝ, ∀ t ≤ T, ∫ ω, ‖val t ω‖ ^ 2 ∂P ≤ M
  memLp_prod : MemLp (Function.uncurry val) 2 ((TauCeti.Probability.timeMeasure T).prod P)

private def picardIterateBundle (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ) :
    ℕ → PicardIterateBundle hW hc hN hH1 φ
  | 0 =>
    let _ := hN.isProbabilityMeasure
    { val := φ
      prog := hφ_prog
      memLp_eval := hφ_lp
      bdd_eval := ⟨Mφ, hφ_bdd⟩
      memLp_prod := memLp_prod_of_progressive_bdd hφ_prog hφ_lp hφ_bdd }
  | k + 1 =>
    let _ := hN.isProbabilityMeasure
    let prev := picardIterateBundle hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k
    let next := picardStep hW hc hN hH1 φ prev.val prev.prog prev.memLp_prod
    have hnext_prog : IsStronglyProgressive ℱ next :=
      isStronglyProgressive_picardStep hW hc hN hH1 hφ_prog prev.prog prev.memLp_prod
    let V := (prev.prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose
    have hV_pred : IsStronglyPredictable ℱ V :=
      (prev.prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.1
    have hV_ae : Function.uncurry V =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
        Function.uncurry prev.val :=
      (prev.prog.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)).choose_spec.2 T
    have hstep (t : ℝ≥0) (ht : t ≤ T) :=
      picardStep_ae_eq_and_memLp hW hc hN hH1 hφ_lp prev.prog prev.memLp_prod hV_pred hV_ae ht
    have hnext_lp : ∀ t ≤ T, MemLp (next t) 2 P := fun t ht ↦ (hstep t ht).2.1
    have hnext_bdd : ∃ M' : ℝ, ∀ t ≤ T, ∫ ω, ‖next t ω‖ ^ 2 ∂P ≤ M' := by
      refine ⟨4 * max Mφ 0 + 12 * C * tildeT T *
        ∫ p, (1 + ‖prev.val p.1 p.2‖ ^ 2) ∂((TauCeti.Probability.timeMeasure T).prod P),
        fun t ht ↦ ?_⟩
      have h1 := (hstep t ht).2.2
      have hφ_le : ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ max Mφ 0 := (hφ_bdd t ht).trans (le_max_left Mφ 0)
      have hint_T : Integrable (fun p : ℝ≥0 × Ω ↦ 1 + ‖prev.val p.1 p.2‖ ^ 2)
          ((TauCeti.Probability.timeMeasure T).prod P) :=
        (integrable_const (1 : ℝ)).add prev.memLp_prod.norm.integrable_sq
      have hint_mono : ∫ p, (1 + ‖prev.val p.1 p.2‖ ^ 2)
          ∂((TauCeti.Probability.timeMeasure t).prod P) ≤
          ∫ p, (1 + ‖prev.val p.1 p.2‖ ^ 2)
            ∂((TauCeti.Probability.timeMeasure T).prod P) :=
        integral_mono_measure (timeMeasure_prod_mono P ht) (.of_forall fun _ ↦ by positivity) hint_T
      have hcoef_nn : 0 ≤ 12 * C * tildeT T :=
        mul_nonneg (mul_nonneg (by norm_num) hH1.C_pos.le) (tildeT_pos T).le
      nlinarith [mul_le_mul_of_nonneg_left hint_mono hcoef_nn]
    { val := next
      prog := hnext_prog
      memLp_eval := hnext_lp
      bdd_eval := hnext_bdd
      memLp_prod := memLp_prod_of_progressive_bdd hnext_prog hnext_lp hnext_bdd.choose_spec }

/-- **Picard successive approximations Eq. (2)** (`main.tex` lines 299–304):
`x^0 = φ` and `x^{k+1} = 𝒯(x^k)`. -/
def picardIterate (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ)
    (k : ℕ) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n) :=
  (picardIterateBundle hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k).val

/-- Base step `x^0 = φ` of Eq. (2). -/
@[simp]
theorem picardIterate_zero (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ) :
    picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd 0 = φ := by
  rfl

/-- Every Picard iterate `x^k` is globally strongly `ℱ`-progressive. -/
theorem isStronglyProgressive_picardIterate (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ) (k : ℕ) :
    IsStronglyProgressive ℱ (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k) :=
  (picardIterateBundle hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k).prog

/-- Every Picard iterate `x^k(t)` belongs to `L²(P)` for all `t ≤ T`. -/
theorem memLp_picardIterate (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ)
    (k : ℕ) {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k t) 2 P :=
  (picardIterateBundle hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k).memLp_eval t ht

/-- Every Picard iterate `x^k` belongs to `L²((timeMeasure T).prod P)`. -/
theorem memLp_prod_picardIterate (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ) (k : ℕ) :
    MemLp (Function.uncurry (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k)) 2
      ((TauCeti.Probability.timeMeasure T).prod P) :=
  (picardIterateBundle hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k).memLp_prod

/-- Successor step `x^{k+1} = picardStep ... x^k` of Eq. (2). -/
theorem picardIterate_succ (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ) (k : ℕ) :
    picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd (k + 1) =
      picardStep hW hc hN hH1 φ
        (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k)
        (isStronglyProgressive_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k)
        (memLp_prod_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k) := by
  rfl

/-- Recursive `P`-almost-sure Volterra representation Eq. (2) (`main.tex` lines 300–304) and
recursive `L²(P)` step inequality for `x^{k+1}(t)` at every `t ∈ [0, T]`. -/
theorem picardIterate_succ_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hN : IsFilteredPoissonRandomMeasure ℱ N ν P)
    {coef : SVIECoefficients n} {T : ℝ≥0} {C : ℝ} (hH1 : AssumptionsH1 coef ν T C)
    (φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hφ_prog : IsStronglyProgressive ℱ φ)
    (hφ_lp : ∀ t ≤ T, MemLp (φ t) 2 P)
    {Mφ : ℝ} (hφ_bdd : ∀ t ≤ T, ∫ ω, ‖φ t ω‖ ^ 2 ∂P ≤ Mφ)
    (k : ℕ) {v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} (hv_pred : IsStronglyPredictable ℱ v)
    (hv_ae : Function.uncurry v =ᵐ[(TauCeti.Probability.timeMeasure T).prod P]
      Function.uncurry (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k))
    {t : ℝ≥0} (ht : t ≤ T) :
    (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd (k + 1) t =ᵐ[P] fun ω ↦
      φ t ω +
        (∫ s in Set.Ioc 0 t,
          coef.f t s (picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k s ω)
          ∂TauCeti.nnvolume) +
        euclideanItoIntegral hW
          (fun s ω' ↦ if s ≤ t then coef.g t s (v s ω') else 0) t ω +
        euclideanCompensatedPoissonIntegral ℱ N ν P
          (fun s ω' ξ ↦ if s ≤ t then coef.h t s (v s ω') ξ else 0) t ω) ∧
      ∫ ω, ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd (k + 1) t ω‖ ^ 2 ∂P ≤
        4 * ∫ ω, ‖φ t ω‖ ^ 2 ∂P +
          12 * C * tildeT T *
            ∫ p, (1 + ‖picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k p.1 p.2‖ ^ 2)
              ∂((TauCeti.Probability.timeMeasure t).prod P) := by
  have h := picardStep_ae_eq_and_memLp hW hc hN hH1 hφ_lp
    (isStronglyProgressive_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k)
    (memLp_prod_picardIterate hW hc hN hH1 φ hφ_prog hφ_lp hφ_bdd k)
    hv_pred hv_ae ht
  exact ⟨h.1, h.2.2⟩

end PicardScheme

end

end

end arxiv_2009_06449

end Papers
