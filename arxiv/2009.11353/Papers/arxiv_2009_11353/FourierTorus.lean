module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

import all Papers.arxiv_2009_11353.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Monomial

/-!
# Torus Fourier Analysis and Convolution Identities

Establishes the basic Fourier analysis and convolution identities on the flat unit torus
`Torus d = (ℝ / ℤ)^d` for `arXiv:2009.11353`:

* Symmetry of `torusSupNorm` and `IsValidConnectivity` for SBM, GBM, and WBM kernels.
* Reality of Fourier coefficients of even functions, `L²` summability (Parseval), decay at
  infinity, and linearity of `torusFourierCoeff`.
* Commutativity, associativity, preservation of validity, and Fourier multiplicativity for
  `torusConv` and `torusIterConv`.
* Lemma 2 (Appendix A.2, `appendix:lemma_convolution_m_times`): iterated convolution at `0` as a
  cyclic integral over `(𝕋^d)^m`, binomial expansion of the mean-sum and mean-difference
  convolutions, and the Parseval representation in terms of Fourier modes.
* Lemma 3 (Appendix A.3, `lemma:computation_fourier_transform_square_signal`): exact Fourier
  transform and edge density `(2 * r)^d` of the `d`-dimensional Geometric Block Model indicator
  `1(‖x‖ ≤ r)` for `0 < r < 1 / 2` (correcting the missing parentheses in the paper's `2r^d`).
* Section 5.2 specializations of the Waxman Block Model to SBM (`s = 0`) and GBM (`s → ∞`).

## Source correspondence

* Section 2.1 (`section:model_definition`, `hosc_main_text_modified_after_reviews.tex:58-67`):
  `torusFourierCoeffC_eq_ofReal_of_even`, `abs_torusFourierCoeff_le_one`,
  `summable_sq_torusFourierCoeff`, `tendsto_torusFourierCoeff_cofinite_zero`, `torusConv_comm`,
  `torusConv_assoc`, `isValidConnectivity_torusConv`, `torusFourierCoeff_torusConv`,
  `torusFourierCoeff_torusIterConv`.
* Proof of Theorem 1 (`hosc_main_text_modified_after_reviews.tex:217-265`) & Lemma 2
  (Appendix A.2, `appendix:lemma_convolution_m_times`, `hosc_appendix.tex:36-65`):
  `torusListConv_zero_eq_integral`, `torusIterConv_zero_eq_integral`, `binomial_torusIterConv_zero`,
  `iterConv_zero_eq_tsum_fourier`.
* Lemma 3 (Appendix A.3, `lemma:computation_fourier_transform_square_signal`,
  `hosc_appendix.tex:71-109`): `gbm_fourierCoeff`, `gbm_edgeDensity`.
* Section 5.2 (`hosc_main_text_modified_after_reviews.tex:825-834`):
  `wbmConnectivity_zero_slope`, `wbmConnectivity_tendsto_gbm`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

/-! ### Symmetry of `torusSupNorm` and `IsValidConnectivity` helpers -/

private lemma abs_circleCoord_neg (u : UnitAddCircle) :
    |circleCoord (-u)| = |circleCoord u| := by
  set t : ℝ := circleCoord u
  have ht : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := circleCoord_mem_Ioc u
  have hu : (t : UnitAddCircle) = u := by
    apply (AddCircle.equivIoc (1 : ℝ) (-(1 / 2))).injective
    ext1
    exact circleCoord_coe_of_mem_Ioc ht
  rcases eq_or_lt_of_le ht.2 with hhalf | hlt
  · have hneg : -u = u := by
      rw [← hu, hhalf]
      have hsub : -((1 / 2 : ℝ) : UnitAddCircle) = ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) := rfl
      rw [hsub]
      have hper : ((-(1 / 2 : ℝ) : ℝ) : UnitAddCircle) =
          ((-(1 / 2 : ℝ) + (1 : ℝ) : ℝ) : UnitAddCircle) :=
        (AddCircle.coe_add_period (1 : ℝ) (-(1 / 2 : ℝ))).symm
      rw [hper]
      norm_num
    rw [hneg]
  · rw [← hu, circleCoord_neg_of_mem_Ioo ⟨ht.1, hlt⟩, abs_neg]

/-- The induced `ℓ_∞` norm on `𝕋^d` is symmetric: `‖-x‖ = ‖x‖`. -/
@[simp]
theorem torusSupNorm_neg {d : ℕ} (x : Torus d) : torusSupNorm (-x) = torusSupNorm x := by
  refine le_antisymm ?_ ?_
  · rw [torusSupNorm_le_iff _ (torusSupNorm_nonneg x)]
    intro j
    rw [Pi.neg_apply, abs_circleCoord_neg]
    exact (torusSupNorm_le_iff x (torusSupNorm_nonneg x)).mp le_rfl j
  · rw [torusSupNorm_le_iff _ (torusSupNorm_nonneg (-x))]
    intro j
    rw [← abs_circleCoord_neg (x j), ← Pi.neg_apply]
    exact (torusSupNorm_le_iff (-x) (torusSupNorm_nonneg (-x))).mp le_rfl j

theorem IsValidConnectivity.measurable {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) : Measurable F := ((isValidConnectivity_iff F).mp hF).1

theorem IsValidConnectivity.mem_Icc {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (x : Torus d) : F x ∈ Icc (0 : ℝ) 1 :=
  ((isValidConnectivity_iff F).mp hF).2.1 x

theorem IsValidConnectivity.nonneg {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (x : Torus d) : 0 ≤ F x := (hF.mem_Icc x).1

theorem IsValidConnectivity.le_one {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (x : Torus d) : F x ≤ 1 := (hF.mem_Icc x).2

theorem IsValidConnectivity.abs_le_one {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (x : Torus d) : |F x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hF.nonneg x], hF.le_one x⟩

theorem IsValidConnectivity.even {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (x : Torus d) : F (-x) = F x :=
  ((isValidConnectivity_iff F).mp hF).2.2 x

theorem IsValidConnectivity.integrable {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) : Integrable F :=
  Integrable.of_mem_Icc 0 1 hF.measurable.aemeasurable (Filter.Eventually.of_forall hF.mem_Icc)

/-- Equivalence lemma for `HasFourierSeriesAtZero`. -/
theorem hasFourierSeriesAtZero_iff {d : ℕ} (F : Torus d → ℝ) :
    HasFourierSeriesAtZero F ↔ HasSum (torusFourierCoeff F) (F 0) := Iff.rfl

theorem isValidConnectivity_const_one (d : ℕ) :
    IsValidConnectivity (fun _ : Torus d ↦ (1 : ℝ)) :=
  (isValidConnectivity_iff _).mpr ⟨measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ ↦ rfl⟩

theorem isValidConnectivity_sbm (d : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsValidConnectivity (sbmConnectivity (d := d) p) := by
  refine (isValidConnectivity_iff _).mpr ⟨?_, ?_, ?_⟩
  · have h : sbmConnectivity (d := d) p = fun _ ↦ p := funext (sbmConnectivity_apply p)
    rw [h]
    exact measurable_const
  · intro x; simpa [sbmConnectivity_apply] using hp
  · intro x; simp [sbmConnectivity_apply]

theorem isValidConnectivity_gbm (d : ℕ) (r : ℝ) :
    IsValidConnectivity (gbmConnectivity (d := d) r) := by
  refine (isValidConnectivity_iff _).mpr ⟨?_, ?_, ?_⟩
  · have h : gbmConnectivity (d := d) r = fun x ↦ if torusSupNorm x ≤ r then 1 else 0 :=
      funext (gbmConnectivity_apply r)
    rw [h]
    exact Measurable.ite
      (measurable_torusSupNorm measurableSet_Iic) measurable_const measurable_const
  · intro x; simp only [gbmConnectivity_apply]; split_ifs <;> norm_num
  · intro x; simp only [gbmConnectivity_apply, torusSupNorm_neg]

theorem isValidConnectivity_wbm (d : ℕ) {q s : ℝ} (hq : 0 ≤ q) :
    IsValidConnectivity (wbmConnectivity (d := d) q s) := by
  refine (isValidConnectivity_iff _).mpr ⟨?_, ?_, ?_⟩
  · have h : wbmConnectivity (d := d) q s =
        fun x ↦ min 1 (q * Real.exp (-s * torusSupNorm x)) := funext (wbmConnectivity_apply q s)
    rw [h]
    exact measurable_const.min
      (measurable_const.mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_torusSupNorm)))
  · intro x
    simp only [wbmConnectivity_apply]
    exact ⟨le_min zero_le_one (mul_nonneg hq (Real.exp_pos _).le), min_le_left _ _⟩
  · intro x; simp only [wbmConnectivity_apply, torusSupNorm_neg]

theorem isValidConnectivity_mean_add {d : ℕ} {FIn FOut : Torus d → ℝ}
    (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    IsValidConnectivity (fun x ↦ (FIn x + FOut x) / 2) := by
  refine (isValidConnectivity_iff _).mpr
    ⟨(hIn.measurable.add hOut.measurable).div_const 2, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ⟨by linarith [hIn.nonneg x, hOut.nonneg x], by linarith [hIn.le_one x, hOut.le_one x]⟩
  · simp [hIn.even x, hOut.even x]

/-! ### Basic torus Fourier coefficient properties -/

private lemma mFourier_eval_neg {d : ℕ} (k : Fin d → ℤ) (x : Torus d) :
    UnitAddTorus.mFourier k (-x) = star (UnitAddTorus.mFourier k x) := by
  rw [Complex.star_def, ← UnitAddTorus.mFourier_neg]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

/-- For an even real-valued function on `𝕋^d`, its complex Fourier coefficients are real. -/
theorem torusFourierCoeffC_eq_ofReal_of_even {d : ℕ} {F : Torus d → ℝ}
    (hFeven : ∀ x : Torus d, F (-x) = F x) (k : Fin d → ℤ) :
    torusFourierCoeffC F k = (torusFourierCoeff F k : ℂ) := by
  rw [torusFourierCoeff_def]
  symm
  rw [← Complex.conj_eq_iff_re, torusFourierCoeffC_def,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, ← integral_conj]
  rw [← integral_neg_eq_self (fun x : Torus d ↦ UnitAddTorus.mFourier (-k) x • (F x : ℂ))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, hFeven x]
  rw [← Complex.star_def, mFourier_eval_neg]

/-- Complex Fourier coefficients of a constant function on `𝕋^d`. -/
@[simp]
theorem torusFourierCoeffC_const {d : ℕ} (c : ℝ) (k : Fin d → ℤ) :
    torusFourierCoeffC (fun _ : Torus d ↦ c) k = if k = 0 then (c : ℂ) else 0 := by
  rw [torusFourierCoeffC_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have h1 : (∫ x : Torus d, UnitAddTorus.mFourier (-k) x • (c : ℂ)) =
      (∫ x : Torus d, UnitAddTorus.mFourier (-k) x) * (c : ℂ) := by
    simpa only [smul_eq_mul] using
      integral_mul_const (c : ℂ) (fun x : Torus d ↦ UnitAddTorus.mFourier (-k) x)
  have hint_m : Integrable (fun x : Torus d ↦ UnitAddTorus.mFourier (-k) x) :=
    Integrable.of_bound (UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ (UnitAddTorus.norm_mFourier_apply (-k) x).le)
  have hre : ∫ x : Torus d, (UnitAddTorus.mFourier (-k) x).re = if k = 0 then (1 : ℝ) else 0 := by
    simpa [UnitAddTorus.torusCosCoeff_def, smul_eq_mul, mul_one] using
      UnitAddTorus.torusCosCoeff_const (d := Fin d) (1 : ℝ) k
  have him : ∫ x : Torus d, (UnitAddTorus.mFourier (-k) x).im = 0 := by
    simpa [UnitAddTorus.torusSinCoeff_def, smul_eq_mul, mul_one] using
      UnitAddTorus.torusSinCoeff_const (d := Fin d) (1 : ℝ) k
  have hre_im : (∫ x : Torus d, UnitAddTorus.mFourier (-k) x) =
      if k = 0 then (1 : ℂ) else 0 := by
    have hre' : (∫ x : Torus d, UnitAddTorus.mFourier (-k) x).re =
        ∫ x : Torus d, (UnitAddTorus.mFourier (-k) x).re := (integral_re hint_m).symm
    have him' : (∫ x : Torus d, UnitAddTorus.mFourier (-k) x).im =
        ∫ x : Torus d, (UnitAddTorus.mFourier (-k) x).im := (integral_im hint_m).symm
    apply Complex.ext
    · rw [hre', hre]; split_ifs <;> simp
    · rw [him', him]; split_ifs <;> simp
  rw [h1, hre_im]
  split_ifs <;> simp

/-- Real Fourier coefficients of a constant function on `𝕋^d`. -/
@[simp]
theorem torusFourierCoeff_const {d : ℕ} (c : ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff (fun _ : Torus d ↦ c) k = if k = 0 then c else 0 := by
  rw [torusFourierCoeff_def, torusFourierCoeffC_const]
  split_ifs <;> simp

theorem norm_torusFourierCoeffC_le {d : ℕ} {F : Torus d → ℝ} {C : ℝ}
    (hC : ∀ x : Torus d, |F x| ≤ C) (k : Fin d → ℤ) : ‖torusFourierCoeffC F k‖ ≤ C := by
  rw [torusFourierCoeffC_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hbound : ∀ x : Torus d, ‖UnitAddTorus.mFourier (-k) x • (F x : ℂ)‖ ≤ C := fun x ↦ by
    rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact hC x
  simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (Torus d)))
    (Filter.Eventually.of_forall hbound)

theorem abs_torusFourierCoeff_le {d : ℕ} {F : Torus d → ℝ} {C : ℝ}
    (hC : ∀ x : Torus d, |F x| ≤ C) (k : Fin d → ℤ) : |torusFourierCoeff F k| ≤ C := by
  rw [torusFourierCoeff_def]
  exact (Complex.abs_re_le_norm _).trans (norm_torusFourierCoeffC_le hC k)

theorem norm_torusFourierCoeffC_le_one {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (k : Fin d → ℤ) : ‖torusFourierCoeffC F k‖ ≤ 1 :=
  norm_torusFourierCoeffC_le hF.abs_le_one k

theorem abs_torusFourierCoeff_le_one {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) (k : Fin d → ℤ) : |torusFourierCoeff F k| ≤ 1 :=
  abs_torusFourierCoeff_le hF.abs_le_one k

private lemma integrable_mFourier_smul_ofReal {d : ℕ} {F : Torus d → ℝ}
    (hF : Integrable F) (k : Fin d → ℤ) :
    Integrable (fun x : Torus d ↦ UnitAddTorus.mFourier (-k) x • (F x : ℂ)) := by
  refine hF.norm.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · exact ((UnitAddTorus.mFourier (-k)).continuous.aestronglyMeasurable.smul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hF.aestronglyMeasurable))
  · rw [smul_eq_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_real]

theorem torusFourierCoeffC_add {d : ℕ} {F G : Torus d → ℝ}
    (hF : Integrable F) (hG : Integrable G) (k : Fin d → ℤ) :
    torusFourierCoeffC (fun x ↦ F x + G x) k = torusFourierCoeffC F k + torusFourierCoeffC G k := by
  simp only [torusFourierCoeffC_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    Complex.ofReal_add, smul_add]
  exact integral_add (integrable_mFourier_smul_ofReal hF k) (integrable_mFourier_smul_ofReal hG k)

theorem torusFourierCoeff_add {d : ℕ} {F G : Torus d → ℝ}
    (hF : Integrable F) (hG : Integrable G) (k : Fin d → ℤ) :
    torusFourierCoeff (fun x ↦ F x + G x) k = torusFourierCoeff F k + torusFourierCoeff G k := by
  simp only [torusFourierCoeff_def, torusFourierCoeffC_add hF hG k, Complex.add_re]

theorem torusFourierCoeffC_sub {d : ℕ} {F G : Torus d → ℝ}
    (hF : Integrable F) (hG : Integrable G) (k : Fin d → ℤ) :
    torusFourierCoeffC (fun x ↦ F x - G x) k = torusFourierCoeffC F k - torusFourierCoeffC G k := by
  simp only [torusFourierCoeffC_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    Complex.ofReal_sub, smul_sub]
  exact integral_sub (integrable_mFourier_smul_ofReal hF k) (integrable_mFourier_smul_ofReal hG k)

theorem torusFourierCoeff_sub {d : ℕ} {F G : Torus d → ℝ}
    (hF : Integrable F) (hG : Integrable G) (k : Fin d → ℤ) :
    torusFourierCoeff (fun x ↦ F x - G x) k = torusFourierCoeff F k - torusFourierCoeff G k := by
  simp only [torusFourierCoeff_def, torusFourierCoeffC_sub hF hG k, Complex.sub_re]

theorem torusFourierCoeffC_smul {d : ℕ} (c : ℝ) (F : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeffC (fun x ↦ c * F x) k = (c : ℂ) * torusFourierCoeffC F k := by
  simp only [torusFourierCoeffC_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    Complex.ofReal_mul, smul_eq_mul]
  calc (∫ x : Torus d, UnitAddTorus.mFourier (-k) x * ((c : ℂ) * (F x : ℂ)))
      = ∫ x : Torus d, (c : ℂ) * (UnitAddTorus.mFourier (-k) x * (F x : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    _ = (c : ℂ) * ∫ x : Torus d, UnitAddTorus.mFourier (-k) x * (F x : ℂ) :=
        integral_const_mul _ _

theorem torusFourierCoeff_smul {d : ℕ} (c : ℝ) (F : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff (fun x ↦ c * F x) k = c * torusFourierCoeff F k := by
  simp only [torusFourierCoeff_def, torusFourierCoeffC_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private def lpCastMeasure {d : ℕ} {μ₁ μ₂ : Measure (Torus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (Torus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private theorem integral_conj_mul_lpCastMeasure {d : ℕ}
    {μ₁ μ₂ : Measure (Torus d)} (h : μ₁ = μ₂) (f g : Lp ℂ 2 μ₁) :
    ∫ t, conj ((lpCastMeasure h f) t) * (lpCastMeasure h g) t ∂μ₂ =
      ∫ t, conj (f t) * g t ∂μ₁ := by
  subst h; rfl

private theorem hasSum_prod_mFourierCoeff_vol {d : ℕ}
    (f g : Lp ℂ 2 (volume : Measure (Torus d))) :
    HasSum (fun k ↦ conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k)
      (∫ t, conj (f t) * g t) := by
  let e := lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d))
  have hL :
      (fun k ↦ conj (UnitAddTorus.mFourierCoeff (e f) k) * UnitAddTorus.mFourierCoeff (e g) k) =
      fun k ↦ conj (UnitAddTorus.mFourierCoeff f k) * UnitAddTorus.mFourierCoeff g k :=
    funext fun k ↦ by rw [mFourierCoeff_lpCastMeasure, mFourierCoeff_lpCastMeasure]
  have hR := integral_conj_mul_lpCastMeasure
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin d)) f g
  exact hL ▸ hR ▸ UnitAddTorus.hasSum_prod_mFourierCoeff (e f) (e g)

private lemma memLp_ofReal_of_bdd {d : ℕ} {F : Torus d → ℝ} (hFm : Measurable F)
    {C : ℝ} (hFb : ∀ x : Torus d, |F x| ≤ C) : MemLp (fun x : Torus d ↦ (F x : ℂ)) 2 volume :=
  MemLp.of_bound (Complex.continuous_ofReal.measurable.comp hFm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by simpa [Complex.norm_real, Real.norm_eq_abs] using hFb x)

private lemma mFourierCoeff_toLp_of_bdd {d : ℕ} {F : Torus d → ℝ}
    (hMem : MemLp (fun x : Torus d ↦ (F x : ℂ)) 2 volume) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (hMem.toLp (fun x : Torus d ↦ (F x : ℂ))) k =
      torusFourierCoeffC F k := by
  rw [torusFourierCoeffC_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  refine integral_congr_ae ?_
  filter_upwards [hMem.coeFn_toLp] with x hx
  rw [hx]

/-- Parseval's identity for bounded measurable functions on `𝕋^d`. -/
theorem hasSum_sq_norm_torusFourierCoeffC_of_bdd {d : ℕ} {F : Torus d → ℝ}
    (hFm : Measurable F) {C : ℝ} (hFb : ∀ x : Torus d, |F x| ≤ C) :
    HasSum (fun k : Fin d → ℤ ↦ ‖torusFourierCoeffC F k‖ ^ 2) (∫ x : Torus d, (F x) ^ 2) := by
  have hMem := memLp_ofReal_of_bdd hFm hFb
  let fLp := hMem.toLp (fun x : Torus d ↦ (F x : ℂ))
  have hParseval := Complex.reCLM.hasSum (hasSum_prod_mFourierCoeff_vol fLp fLp)
  have hfun : (fun k ↦ Complex.reCLM
      (conj (UnitAddTorus.mFourierCoeff fLp k) * UnitAddTorus.mFourierCoeff fLp k)) =
      fun k ↦ ‖torusFourierCoeffC F k‖ ^ 2 := funext fun k ↦ by
    rw [mFourierCoeff_toLp_of_bdd hMem k, Complex.reCLM_apply, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint : Complex.reCLM (∫ x : Torus d, conj (fLp x) * fLp x) =
      ∫ x : Torus d, (F x) ^ 2 := by
    have hae : (fun x : Torus d ↦ conj (fLp x) * fLp x) =ᵐ[volume]
        fun x : Torus d ↦ ((F x ^ 2 : ℝ) : ℂ) := by
      filter_upwards [hMem.coeFn_toLp] with x hx
      rw [show fLp x = (F x : ℂ) from hx, Complex.conj_ofReal, Complex.ofReal_pow, sq]
    rw [integral_congr_ae hae,
      show (∫ x : Torus d, ((F x ^ 2 : ℝ) : ℂ)) = ((∫ x : Torus d, (F x) ^ 2 : ℝ) : ℂ) from
        integral_ofReal,
      Complex.reCLM_apply, Complex.ofReal_re]
  rwa [hfun, hint] at hParseval

theorem summable_sq_torusFourierCoeff_of_bdd {d : ℕ} {F : Torus d → ℝ}
    (hFm : Measurable F) {C : ℝ} (hFb : ∀ x : Torus d, |F x| ≤ C) :
    Summable (fun k : Fin d → ℤ ↦ (torusFourierCoeff F k) ^ 2) := by
  refine (hasSum_sq_norm_torusFourierCoeffC_of_bdd hFm hFb).summable.of_nonneg_of_le
    (fun k ↦ sq_nonneg _) fun k ↦ ?_
  rw [torusFourierCoeff_def, ← sq_abs (torusFourierCoeffC F k).re]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem summable_sq_torusFourierCoeff {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) : Summable (fun k : Fin d → ℤ ↦ (torusFourierCoeff F k) ^ 2) :=
  summable_sq_torusFourierCoeff_of_bdd hF.measurable hF.abs_le_one

theorem tendsto_torusFourierCoeff_cofinite_zero_of_bdd {d : ℕ} {F : Torus d → ℝ}
    (hFm : Measurable F) {C : ℝ} (hFb : ∀ x : Torus d, |F x| ≤ C) :
    Tendsto (torusFourierCoeff F) cofinite (𝓝 0) := by
  have hsq := (summable_sq_torusFourierCoeff_of_bdd hFm hFb).tendsto_cofinite_zero
  have hsqrt : Tendsto (fun k : Fin d → ℤ ↦ Real.sqrt ((torusFourierCoeff F k) ^ 2))
      cofinite (𝓝 0) := by
    have hcomp : Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘
        fun k : Fin d → ℤ ↦ (torusFourierCoeff F k) ^ 2) cofinite (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Function.comp_def, Real.sqrt_zero] using hcomp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa only [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs] using hsqrt

theorem tendsto_torusFourierCoeff_cofinite_zero {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) : Tendsto (torusFourierCoeff F) cofinite (𝓝 0) :=
  tendsto_torusFourierCoeff_cofinite_zero_of_bdd hF.measurable hF.abs_le_one

/-! ### Basic convolution properties and Fourier multiplicativity -/

theorem torusConv_comm {d : ℕ} (F G : Torus d → ℝ) : torusConv F G = torusConv G F := by
  funext y
  have h := congrArg Complex.re
    (congrFun (UnitAddTorus.torusConv_comm (fun x ↦ (F x : ℂ)) (fun x ↦ (G x : ℂ))) y)
  simpa only [← torusConv_ofReal_eq_unitAddTorus, Complex.ofReal_re] using h

theorem torusConv_nonneg {d : ℕ} {F G : Torus d → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) (y : Torus d) : 0 ≤ torusConv F G y := by
  rw [torusConv_def]
  exact integral_nonneg fun x ↦ mul_nonneg (hF _) (hG _)

theorem torusConv_le_one {d : ℕ} {F G : Torus d → ℝ}
    (hF : ∀ x, F x ∈ Icc (0 : ℝ) 1) (hG : ∀ x, G x ∈ Icc (0 : ℝ) 1) (y : Torus d) :
    torusConv F G y ≤ 1 := by
  rw [torusConv_def]
  by_cases hInt : Integrable (fun x : Torus d ↦ F (y - x) * G x)
  · refine (integral_mono hInt (integrable_const (1 : ℝ)) fun x ↦ ?_).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_right (hF _).2 (hG _).1).trans (by simpa using (hG _).2)
  · rw [integral_undef hInt]; exact zero_le_one

theorem abs_torusConv_le {d : ℕ} {F G : Torus d → ℝ} {CF CG : ℝ}
    (hCF : ∀ x, |F x| ≤ CF) (hCG : ∀ x, |G x| ≤ CG) (y : Torus d) :
    |torusConv F G y| ≤ CF * CG := by
  rw [torusConv_def]
  have hbound : ∀ x : Torus d, ‖F (y - x) * G x‖ ≤ CF * CG := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCF _) (hCG _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCF 0))
  simpa [Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := (volume : Measure (Torus d)))
      (Filter.Eventually.of_forall hbound)

theorem torusConv_even {d : ℕ} {F G : Torus d → ℝ}
    (hFeven : ∀ x, F (-x) = F x) (hGeven : ∀ x, G (-x) = G x) (y : Torus d) :
    torusConv F G (-y) = torusConv F G y := by
  simp only [torusConv_def]
  rw [← integral_neg_eq_self (fun x : Torus d ↦ F (-y - x) * G x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hsub : -y - -x = -(y - x) := by abel
  rw [hsub, hFeven, hGeven]

theorem measurable_torusConv {d : ℕ} {F G : Torus d → ℝ}
    (hF : Measurable F) (hG : Measurable G) : Measurable (torusConv F G) := by
  have hsm : StronglyMeasurable (fun p : Torus d × Torus d ↦ F (p.1 - p.2) * G p.2) :=
    ((hF.comp (measurable_fst.sub measurable_snd)).mul (hG.comp measurable_snd)).stronglyMeasurable
  have hfun : torusConv F G = fun y ↦ ∫ x : Torus d, F (y - x) * G x := funext (torusConv_def F G)
  rw [hfun]
  exact hsm.integral_prod_right.measurable

theorem isValidConnectivity_torusConv {d : ℕ} {F G : Torus d → ℝ}
    (hF : IsValidConnectivity F) (hG : IsValidConnectivity G) :
    IsValidConnectivity (torusConv F G) :=
  (isValidConnectivity_iff _).mpr
    ⟨measurable_torusConv hF.measurable hG.measurable,
     fun y ↦ ⟨torusConv_nonneg hF.nonneg hG.nonneg y, torusConv_le_one hF.mem_Icc hG.mem_Icc y⟩,
     torusConv_even hF.even hG.even⟩

private lemma integrable_of_measurable_of_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    {f : α → E} (hf : AEStronglyMeasurable f μ) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf C (Filter.Eventually.of_forall hb)

theorem torusConv_add_left {d : ℕ} {F₁ F₂ G : Torus d → ℝ}
    (hF₁m : Measurable F₁) (hF₁b : ∃ C : ℝ, ∀ x, |F₁ x| ≤ C)
    (hF₂m : Measurable F₂) (hF₂b : ∃ C : ℝ, ∀ x, |F₂ x| ≤ C)
    (hGm : Measurable G) (hGb : ∃ C : ℝ, ∀ x, |G x| ≤ C) :
    torusConv (fun x ↦ F₁ x + F₂ x) G = fun y ↦ torusConv F₁ G y + torusConv F₂ G y := by
  obtain ⟨C₁, hC₁⟩ := hF₁b
  obtain ⟨C₂, hC₂⟩ := hF₂b
  obtain ⟨CG, hCG⟩ := hGb
  funext y
  simp only [torusConv_def, add_mul]
  refine integral_add ?_ ?_
  · refine integrable_of_measurable_of_bdd
      (((hF₁m.comp (measurable_const.sub measurable_id)).mul hGm).aestronglyMeasurable)
      (C₁ * CG) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC₁ _) (hCG _) (abs_nonneg _) (le_trans (abs_nonneg _) (hC₁ 0))
  · refine integrable_of_measurable_of_bdd
      (((hF₂m.comp (measurable_const.sub measurable_id)).mul hGm).aestronglyMeasurable)
      (C₂ * CG) fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC₂ _) (hCG _) (abs_nonneg _) (le_trans (abs_nonneg _) (hC₂ 0))

theorem torusConv_add_right {d : ℕ} {F G₁ G₂ : Torus d → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C)
    (hG₁m : Measurable G₁) (hG₁b : ∃ C : ℝ, ∀ x, |G₁ x| ≤ C)
    (hG₂m : Measurable G₂) (hG₂b : ∃ C : ℝ, ∀ x, |G₂ x| ≤ C) :
    torusConv F (fun x ↦ G₁ x + G₂ x) = fun y ↦ torusConv F G₁ y + torusConv F G₂ y := by
  rw [torusConv_comm, torusConv_add_left hG₁m hG₁b hG₂m hG₂b hFm hFb]
  funext y; rw [torusConv_comm G₁ F, torusConv_comm G₂ F]

theorem torusConv_smul_left {d : ℕ} (c : ℝ) (F G : Torus d → ℝ) :
    torusConv (fun x ↦ c * F x) G = fun y ↦ c * torusConv F G y := by
  funext y; simp only [torusConv_def, mul_assoc]; exact integral_const_mul c _

theorem torusConv_smul_right {d : ℕ} (c : ℝ) (F G : Torus d → ℝ) :
    torusConv F (fun x ↦ c * G x) = fun y ↦ c * torusConv F G y := by
  rw [torusConv_comm, torusConv_smul_left, torusConv_comm]

theorem torusConv_assoc {d : ℕ} {F G H : Torus d → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C)
    (hGm : Measurable G) (hGb : ∃ C : ℝ, ∀ x, |G x| ≤ C)
    (hHm : Measurable H) (hHb : ∃ C : ℝ, ∀ x, |H x| ≤ C) :
    torusConv (torusConv F G) H = torusConv F (torusConv G H) := by
  obtain ⟨CF, hCF⟩ := hFb
  obtain ⟨CG, hCG⟩ := hGb
  obtain ⟨CH, hCH⟩ := hHb
  funext z
  have hCF0 : 0 ≤ CF := le_trans (abs_nonneg _) (hCF 0)
  have hCG0 : 0 ≤ CG := le_trans (abs_nonneg _) (hCG 0)
  have hInt1 : Integrable (Function.uncurry fun x u : Torus d ↦ F (z - x - u) * G u * H x)
      (volume : Measure (Torus d × Torus d)) := by
    refine integrable_of_measurable_of_bdd (Measurable.aestronglyMeasurable ?_)
      (CF * CG * CH) fun ⟨x, u⟩ ↦ ?_
    · exact (((hFm.comp ((measurable_const.sub measurable_fst).sub measurable_snd)).mul
        (hGm.comp measurable_snd)).mul (hHm.comp measurable_fst))
    · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul (hCF _) (hCG _) (abs_nonneg _) hCF0) (hCH _)
        (abs_nonneg _) (mul_nonneg hCF0 hCG0)
  have hInt2 : Integrable (Function.uncurry fun y u : Torus d ↦ F (z - y) * G u * H (y - u))
      (volume : Measure (Torus d × Torus d)) := by
    refine integrable_of_measurable_of_bdd (Measurable.aestronglyMeasurable ?_)
      (CF * CG * CH) fun ⟨y, u⟩ ↦ ?_
    · exact (((hFm.comp (measurable_const.sub measurable_fst)).mul
        (hGm.comp measurable_snd)).mul (hHm.comp (measurable_fst.sub measurable_snd)))
    · simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (mul_le_mul (hCF _) (hCG _) (abs_nonneg _) hCF0) (hCH _)
        (abs_nonneg _) (mul_nonneg hCF0 hCG0)
  calc torusConv (torusConv F G) H z
      = ∫ x : Torus d, (∫ u : Torus d, F (z - x - u) * G u) * H x := by
          simp_rw [torusConv_def]
    _ = ∫ x : Torus d, ∫ u : Torus d, F (z - x - u) * G u * H x :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (integral_mul_const (H x) _).symm)
    _ = ∫ u : Torus d, ∫ x : Torus d, F (z - x - u) * G u * H x := integral_integral_swap hInt1
    _ = ∫ u : Torus d, ∫ y : Torus d, F (z - y) * G u * H (y - u) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only
        symm
        rw [← integral_add_right_eq_self (fun y : Torus d ↦ F (z - y) * G u * H (y - u)) u]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        have hsub1 : z - (x + u) = z - x - u := by abel
        dsimp only
        rw [hsub1, add_sub_cancel_right]
    _ = ∫ y : Torus d, ∫ u : Torus d, F (z - y) * G u * H (y - u) :=
        (integral_integral_swap hInt2).symm
    _ = ∫ y : Torus d, F (z - y) * (∫ u : Torus d, G u * H (y - u)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [mul_assoc]
        exact integral_const_mul (F (z - y)) _
    _ = ∫ y : Torus d, F (z - y) * torusConv G H y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [torusConv_comm G H, torusConv_def]
        simp_rw [mul_comm]
    _ = torusConv F (torusConv G H) z := (torusConv_def F (torusConv G H) z).symm

theorem torusFourierCoeffC_torusConv_of_integrable {d : ℕ} {F G : Torus d → ℝ}
    (hF : Integrable F) (hG : Integrable G) (k : Fin d → ℤ) :
    torusFourierCoeffC (torusConv F G) k = torusFourierCoeffC F k * torusFourierCoeffC G k := by
  have hFc : Integrable (fun x : Torus d ↦ (F x : ℂ)) := Complex.ofRealCLM.integrable_comp hF
  have hGc : Integrable (fun x : Torus d ↦ (G x : ℂ)) := Complex.ofRealCLM.integrable_comp hG
  simp only [torusFourierCoeffC_def, torusConv_ofReal_eq_unitAddTorus]
  exact UnitAddTorus.mFourierCoeff_torusConv hFc hGc k

theorem torusFourierCoeffC_torusConv {d : ℕ} {F G : Torus d → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C)
    (hGm : Measurable G) (hGb : ∃ C : ℝ, ∀ x, |G x| ≤ C) (k : Fin d → ℤ) :
    torusFourierCoeffC (torusConv F G) k = torusFourierCoeffC F k * torusFourierCoeffC G k := by
  obtain ⟨CF, hCF⟩ := hFb
  obtain ⟨CG, hCG⟩ := hGb
  exact torusFourierCoeffC_torusConv_of_integrable
    (integrable_of_measurable_of_bdd hFm.aestronglyMeasurable CF fun x ↦ by
      simpa [Real.norm_eq_abs] using hCF x)
    (integrable_of_measurable_of_bdd hGm.aestronglyMeasurable CG fun x ↦ by
      simpa [Real.norm_eq_abs] using hCG x) k

theorem torusFourierCoeff_torusConv {d : ℕ} {F G : Torus d → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C) (hFeven : ∀ x, F (-x) = F x)
    (hGm : Measurable G) (hGb : ∃ C : ℝ, ∀ x, |G x| ≤ C) (hGeven : ∀ x, G (-x) = G x)
    (k : Fin d → ℤ) :
    torusFourierCoeff (torusConv F G) k = torusFourierCoeff F k * torusFourierCoeff G k := by
  rw [torusFourierCoeff_def, torusFourierCoeffC_torusConv hFm hFb hGm hGb k,
    torusFourierCoeffC_eq_ofReal_of_even hFeven k, torusFourierCoeffC_eq_ofReal_of_even hGeven k,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem measurable_torusIterConv {d : ℕ} {F : Torus d → ℝ} (hF : Measurable F) :
    ∀ m : ℕ, Measurable (torusIterConv F m)
  | 0 => by simp [torusIterConv_zero]
  | 1 => by simpa [torusIterConv_one] using hF
  | m + 2 => by
      rw [torusIterConv_succ F (by omega : 1 ≤ m + 1)]
      exact measurable_torusConv hF (measurable_torusIterConv hF (m + 1))

theorem bdd_torusIterConv {d : ℕ} {F : Torus d → ℝ} {C : ℝ} (hF : ∀ x, |F x| ≤ C) :
    ∀ m : ℕ, ∀ x, |torusIterConv F m x| ≤ max 1 C ^ m
  | 0, x => by simp [torusIterConv_zero]
  | 1, x => by simpa [torusIterConv_one] using (hF x).trans (le_max_right 1 C)
  | m + 2, x => by
      rw [torusIterConv_succ F (by omega : 1 ≤ m + 1)]
      have h1 := abs_torusConv_le
        (fun y ↦ (hF y).trans (le_max_right 1 C)) (bdd_torusIterConv hF (m + 1)) x
      simpa [pow_succ'] using h1

theorem torusIterConv_even {d : ℕ} {F : Torus d → ℝ} (hFeven : ∀ x, F (-x) = F x) :
    ∀ m : ℕ, ∀ x, torusIterConv F m (-x) = torusIterConv F m x
  | 0, x => by simp [torusIterConv_zero]
  | 1, x => by simpa [torusIterConv_one] using hFeven x
  | m + 2, x => by
      rw [torusIterConv_succ F (by omega : 1 ≤ m + 1)]
      exact torusConv_even hFeven (torusIterConv_even hFeven (m + 1)) x

theorem isValidConnectivity_torusIterConv {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) : ∀ m : ℕ, IsValidConnectivity (torusIterConv F m)
  | 0 => by simpa [torusIterConv_zero] using isValidConnectivity_const_one d
  | 1 => by simpa [torusIterConv_one] using hF
  | m + 2 => by
      rw [torusIterConv_succ F (by omega : 1 ≤ m + 1)]
      exact isValidConnectivity_torusConv hF (isValidConnectivity_torusIterConv hF (m + 1))

theorem torusIterConv_smul {d : ℕ} (c : ℝ) (F : Torus d → ℝ) :
    ∀ m : ℕ, 1 ≤ m → torusIterConv (fun x ↦ c * F x) m = fun x ↦ c ^ m * torusIterConv F m x
  | 0, hm => by omega
  | 1, _ => by simp [torusIterConv_one]
  | m + 2, _ => by
      rw [torusIterConv_succ _ (by omega : 1 ≤ m + 1), torusIterConv_succ _ (by omega : 1 ≤ m + 1),
        torusIterConv_smul c F (m + 1) (by omega), torusConv_smul_left, torusConv_smul_right]
      funext y; rw [pow_succ']; ring

theorem torusFourierCoeff_torusIterConv_of_bdd {d : ℕ} {F : Torus d → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C) (hFeven : ∀ x, F (-x) = F x)
    (k : Fin d → ℤ) :
    ∀ m : ℕ, 1 ≤ m → torusFourierCoeff (torusIterConv F m) k = (torusFourierCoeff F k) ^ m
  | 0, hm => by omega
  | 1, _ => by simp [torusIterConv_one]
  | m + 2, _ => by
      obtain ⟨C, hC⟩ := hFb
      rw [torusIterConv_succ F (by omega : 1 ≤ m + 1),
        torusFourierCoeff_torusConv hFm ⟨C, hC⟩ hFeven
          (measurable_torusIterConv hFm (m + 1)) ⟨max 1 C ^ (m + 1), bdd_torusIterConv hC (m + 1)⟩
          (torusIterConv_even hFeven (m + 1)) k,
        torusFourierCoeff_torusIterConv_of_bdd hFm ⟨C, hC⟩ hFeven k (m + 1) (by omega), ← pow_succ']

theorem torusFourierCoeff_torusIterConv {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) {m : ℕ} (hm : 1 ≤ m) (k : Fin d → ℤ) :
    torusFourierCoeff (torusIterConv F m) k = (torusFourierCoeff F k) ^ m :=
  torusFourierCoeff_torusIterConv_of_bdd hF.measurable ⟨1, hF.abs_le_one⟩ hF.even k m hm

theorem torusIterConv_add_of_bdd {d : ℕ} {F : Torus d → ℝ}
    (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      torusConv (torusIterConv F a) (torusIterConv F b) = torusIterConv F (a + b)
  | 0, _, ha, _ => by omega
  | 1, b, _, hb => by rw [torusIterConv_one, add_comm 1 b, torusIterConv_succ F hb]
  | a + 2, b, _, hb => by
      obtain ⟨C, hC⟩ := hFb
      rw [torusIterConv_succ F (by omega : 1 ≤ a + 1),
        torusConv_assoc hFm ⟨C, hC⟩
          (measurable_torusIterConv hFm (a + 1)) ⟨max 1 C ^ (a + 1), bdd_torusIterConv hC (a + 1)⟩
          (measurable_torusIterConv hFm b) ⟨max 1 C ^ b, bdd_torusIterConv hC b⟩,
        torusIterConv_add_of_bdd hFm ⟨C, hC⟩ (a + 1) b (by omega) hb,
        show a + 2 + b = (a + 1 + b) + 1 by omega, torusIterConv_succ F (by omega : 1 ≤ a + 1 + b)]

theorem torusIterConv_add {d : ℕ} {F : Torus d → ℝ}
    (hF : IsValidConnectivity F) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    torusConv (torusIterConv F a) (torusIterConv F b) = torusIterConv F (a + b) :=
  torusIterConv_add_of_bdd hF.measurable ⟨1, hF.abs_le_one⟩ a b ha hb

/-! ### Lemma 2 (Appendix A.2): List convolution, cyclic integral, and Parseval -/

/-- Convolution of a list of real-valued functions on `𝕋^d` (`[] ↦ 1`, `[F] ↦ F`,
`F :: G :: rest ↦ F * (G * ...)`). -/
@[expose] def torusListConv {d : ℕ} : List (Torus d → ℝ) → Torus d → ℝ
  | [] => fun _ ↦ 1
  | [F] => F
  | F :: G :: rest => torusConv F (torusListConv (G :: rest))

@[simp]
theorem torusListConv_nil {d : ℕ} : torusListConv ([] : List (Torus d → ℝ)) = fun _ ↦ 1 := rfl

@[simp]
theorem torusListConv_singleton {d : ℕ} (F : Torus d → ℝ) : torusListConv [F] = F := rfl

@[simp]
theorem torusListConv_cons_cons {d : ℕ} (F G : Torus d → ℝ) (rest : List (Torus d → ℝ)) :
    torusListConv (F :: G :: rest) = torusConv F (torusListConv (G :: rest)) := rfl

theorem torusListConv_cons_of_ne_nil {d : ℕ} (F : Torus d → ℝ) {l : List (Torus d → ℝ)}
    (hl : l ≠ []) : torusListConv (F :: l) = torusConv F (torusListConv l) := by
  cases l with | nil => contradiction | cons _ _ => rfl

theorem torusListConv_append_pair {d : ℕ} (l : List (Torus d → ℝ)) (A B : Torus d → ℝ) :
    torusListConv (l ++ [A, B]) = torusListConv (l ++ [torusConv A B]) := by
  induction l with
  | nil => simp
  | cons C rest ih =>
      cases rest with
      | nil => simp
      | cons D tail =>
          simp only [List.cons_append, torusListConv_cons_cons]
          exact congrArg (torusConv C) ih

theorem torusListConv_replicate {d : ℕ} (m : ℕ) (F : Torus d → ℝ) :
    torusListConv (List.replicate m F) = torusIterConv F m := by
  match m with
  | 0 => simp [torusIterConv_zero]
  | 1 => simp [torusIterConv_one]
  | m + 2 =>
      simp only [List.replicate_succ, torusListConv_cons_cons]
      rw [← List.replicate_succ, torusListConv_replicate (m + 1) F,
        torusIterConv_succ F (by omega : 1 ≤ m + 1)]

private lemma measurable_torusListConv {d : ℕ} :
    ∀ l : List (Torus d → ℝ), (∀ F ∈ l, Measurable F) → Measurable (torusListConv l)
  | [], _ => measurable_const
  | [F], h => h F (by simp)
  | F :: G :: rest, h => by
      rw [torusListConv_cons_cons]
      exact measurable_torusConv (h F (by simp))
        (measurable_torusListConv (G :: rest) fun H hH ↦ h H (by simp [hH]))

private lemma bdd_torusListConv {d : ℕ} :
    ∀ l : List (Torus d → ℝ), (∀ F ∈ l, ∃ C : ℝ, ∀ x, |F x| ≤ C) →
      ∃ C : ℝ, ∀ x, |torusListConv l x| ≤ C
  | [], _ => ⟨1, fun _ ↦ by simp⟩
  | [F], h => h F (by simp)
  | F :: G :: rest, h => by
      obtain ⟨CF, hCF⟩ := h F (by simp)
      obtain ⟨CR, hCR⟩ := bdd_torusListConv (G :: rest) fun H hH ↦ h H (by simp [hH])
      exact ⟨CF * CR, fun x ↦ abs_torusConv_le hCF hCR x⟩

theorem torusListConv_perm {d : ℕ} {l₁ l₂ : List (Torus d → ℝ)} (hp : l₁.Perm l₂)
    (hm : ∀ F ∈ l₁, Measurable F) (hb : ∀ F ∈ l₁, ∃ C : ℝ, ∀ x, |F x| ≤ C) :
    torusListConv l₁ = torusListConv l₂ := by
  induction hp with
  | nil => rfl
  | @cons x l₁' l₂' h ih =>
      have hm' : ∀ F ∈ l₁', Measurable F := fun F hF ↦ hm F (by simp [hF])
      have hb' : ∀ F ∈ l₁', ∃ C : ℝ, ∀ y, |F y| ≤ C := fun F hF ↦ hb F (by simp [hF])
      by_cases hl : l₁' = []
      · have hlen := h.length_eq
        rw [hl, List.length_nil] at hlen
        have hl2 : l₂' = [] := List.length_eq_zero_iff.mp hlen.symm
        rw [hl, hl2]
      · have hl2 : l₂' ≠ [] := fun he ↦ by
          have hlen := h.length_eq
          rw [he, List.length_nil] at hlen
          exact hl (List.length_eq_zero_iff.mp hlen)
        rw [torusListConv_cons_of_ne_nil x hl, torusListConv_cons_of_ne_nil x hl2, ih hm' hb']
  | swap x y l =>
      cases l with
      | nil => exact torusConv_comm y x
      | cons z rest =>
          have hx_m : Measurable x := hm x (by simp)
          have hy_m : Measurable y := hm y (by simp)
          have hx_b : ∃ C : ℝ, ∀ w, |x w| ≤ C := hb x (by simp)
          have hy_b : ∃ C : ℝ, ∀ w, |y w| ≤ C := hb y (by simp)
          have hz_m : Measurable (torusListConv (z :: rest)) :=
            measurable_torusListConv (z :: rest) fun F hF ↦ hm F (by simp [hF])
          have hz_b : ∃ C : ℝ, ∀ w, |torusListConv (z :: rest) w| ≤ C :=
            bdd_torusListConv (z :: rest) fun F hF ↦ hb F (by simp [hF])
          simp only [torusListConv_cons_cons]
          rw [← torusConv_assoc hy_m hy_b hx_m hx_b hz_m hz_b, torusConv_comm y x,
            torusConv_assoc hx_m hx_b hy_m hy_b hz_m hz_b]
  | trans h₁₂ _ ih₁₂ ih₂₃ =>
      exact (ih₁₂ hm hb).trans
        (ih₂₃ (fun F hF ↦ hm F (h₁₂.mem_iff.mpr hF)) (fun F hF ↦ hb F (h₁₂.mem_iff.mpr hF)))

private lemma torusListConv_zero_eq_integral_aux :
    ∀ (n : ℕ) {d : ℕ} (Fs : Fin (n + 1) → Torus d → ℝ),
      (∀ j, Measurable (Fs j)) → (∀ j, ∃ C : ℝ, ∀ x, |Fs j x| ≤ C) →
      torusListConv (List.ofFn Fs) 0 =
        ∫ z : Fin (n + 1) → Torus d,
          ∏ j : Fin (n + 1), Fs j (z j - z ⟨(j.1 + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
  | 0, d, Fs, _, _ => by
      simp only [List.ofFn_succ, Fin.isValue, List.ofFn_zero, torusListConv_singleton]
      have hconst : (fun z : Fin 1 → Torus d ↦
          ∏ j : Fin 1, Fs j (z j - z ⟨(j.1 + 1) % 1, Nat.mod_lt _ Nat.one_pos⟩)) =
          fun _ ↦ Fs 0 0 := by funext z; simp
      rw [hconst, integral_const]; simp
  | k + 1, d, Fs, hFm, hFb => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ Torus d) (Fin.last (k + 1))
      rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ Torus d)
        (Fin.last (k + 1))).symm.integral_comp']
      choose C hC using hFb
      have hm_prod : Measurable (fun p : Torus d × (Fin (k + 1) → Torus d) ↦
          ∏ j : Fin (k + 2), Fs j (e.symm p j -
            e.symm p ⟨(j.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩)) :=
        Finset.measurable_prod (Finset.univ : Finset (Fin (k + 2))) fun j _ ↦
          (hFm j).comp (((measurable_pi_apply j).comp e.symm.measurable).sub
            ((measurable_pi_apply _).comp e.symm.measurable))
      have hInt : Integrable (fun p : Torus d × (Fin (k + 1) → Torus d) ↦
          ∏ j : Fin (k + 2), Fs j (e.symm p j -
            e.symm p ⟨(j.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩))
          (volume : Measure (Torus d × (Fin (k + 1) → Torus d))) := by
        refine integrable_of_measurable_of_bdd hm_prod.aestronglyMeasurable
          (∏ j : Fin (k + 2), C j) fun p ↦ ?_
        rw [Real.norm_eq_abs, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun j _ ↦ abs_nonneg _) (fun j _ ↦ hC j _)
      have heq_integrand : ∀ p : Torus d × (Fin (k + 1) → Torus d),
          (∏ j : Fin (k + 2), Fs j (e.symm p j -
            e.symm p ⟨(j.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩)) =
            (∏ j : Fin k, Fs j.castSucc.castSucc (p.2 j.castSucc - p.2 j.succ)) *
              (Fs (Fin.last k).castSucc (p.2 (Fin.last k) - p.1) *
                Fs (Fin.last (k + 1)) (p.1 - p.2 0)) := by
        intro ⟨w, z'⟩
        let v : Fin (k + 2) → Torus d := e.symm (w, z')
        have hv_eq : v = (Fin.last (k + 1)).insertNth w z' := by
          dsimp [v, e]
          rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
        have hv_last : v (Fin.last (k + 1)) = w := by
          rw [hv_eq]
          exact Fin.insertNth_apply_same (α := fun _ : Fin (k + 2) ↦ Torus d)
            (Fin.last (k + 1)) w z'
        have hv_cast : ∀ i : Fin (k + 1), v i.castSucc = z' i := fun i ↦ by
          rw [hv_eq, ← congrFun Fin.succAbove_last i]
          exact Fin.insertNth_apply_succAbove (α := fun _ : Fin (k + 2) ↦ Torus d)
            (Fin.last (k + 1)) w z' i
        change (∏ j : Fin (k + 2),
            Fs j (v j - v ⟨(j.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩)) = _
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hlast1 : (⟨((Fin.last (k + 1)).1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩ :
            Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := by ext; simp
        have hlast0 : (⟨((Fin.last k).castSucc.1 + 1) % (k + 2),
            Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩ : Fin (k + 2)) = Fin.last (k + 1) := by
          ext; simp [Nat.mod_eq_of_lt (by omega : k + 1 < k + 2)]
        have hmid : (∏ j : Fin k, Fs j.castSucc.castSucc
            (v j.castSucc.castSucc -
              v ⟨(j.castSucc.castSucc.1 + 1) % (k + 2), Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩)) =
            ∏ j : Fin k, Fs j.castSucc.castSucc (z' j.castSucc - z' j.succ) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have hj1 : (⟨(j.castSucc.castSucc.1 + 1) % (k + 2),
              Nat.mod_lt _ (Nat.succ_pos (k + 1))⟩ : Fin (k + 2)) = j.succ.castSucc := by
            ext; simp [Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 2)]
          rw [hj1, hv_cast, hv_cast]
        rw [hmid, hv_cast, hlast0, hv_last, hlast1, hv_cast, mul_assoc]
      rw [integral_congr_ae (Filter.Eventually.of_forall heq_integrand)]
      have hFubini :
          (∫ p : Torus d × (Fin (k + 1) → Torus d),
            (∏ j : Fin k, Fs j.castSucc.castSucc (p.2 j.castSucc - p.2 j.succ)) *
              (Fs (Fin.last k).castSucc (p.2 (Fin.last k) - p.1) *
                Fs (Fin.last (k + 1)) (p.1 - p.2 0))) =
            ∫ z' : Fin (k + 1) → Torus d, ∫ w : Torus d,
              (∏ j : Fin k, Fs j.castSucc.castSucc (z' j.castSucc - z' j.succ)) *
                (Fs (Fin.last k).castSucc (z' (Fin.last k) - w) *
                  Fs (Fin.last (k + 1)) (w - z' 0)) :=
        integral_prod_symm _ (hInt.congr (Filter.Eventually.of_forall heq_integrand))
      rw [hFubini]
      let Fs' : Fin (k + 1) → Torus d → ℝ :=
        Fin.snoc (fun j : Fin k ↦ Fs j.castSucc.castSucc)
          (torusConv (Fs (Fin.last k).castSucc) (Fs (Fin.last (k + 1))))
      have hFs'_eq : ∀ z' : Fin (k + 1) → Torus d,
          (∫ w : Torus d,
            (∏ j : Fin k, Fs j.castSucc.castSucc (z' j.castSucc - z' j.succ)) *
              (Fs (Fin.last k).castSucc (z' (Fin.last k) - w) *
                Fs (Fin.last (k + 1)) (w - z' 0))) =
            ∏ j : Fin (k + 1),
              Fs' j (z' j - z' ⟨(j.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
        intro z'
        rw [integral_const_mul]
        have hconv : (∫ w : Torus d,
            Fs (Fin.last k).castSucc (z' (Fin.last k) - w) *
              Fs (Fin.last (k + 1)) (w - z' 0)) =
            torusConv (Fs (Fin.last k).castSucc) (Fs (Fin.last (k + 1)))
              (z' (Fin.last k) - z' 0) := by
          rw [← integral_add_right_eq_self
            (fun u : Torus d ↦
              Fs (Fin.last k).castSucc (z' (Fin.last k) - u) * Fs (Fin.last (k + 1)) (u - z' 0))
            (z' 0)]
          simp only [torusConv_def]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [add_sub_cancel_right]
          have hsub : z' (Fin.last k) - (u + z' 0) = (z' (Fin.last k) - z' 0) - u := by abel
          rw [hsub]
        rw [hconv, Fin.prod_univ_castSucc]
        have hlast' : (⟨((Fin.last k).1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
            Fin (k + 1)) = 0 := by ext; simp
        rw [hlast']
        dsimp only [Fs']
        rw [Fin.snoc_last]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj' : (⟨(j.castSucc.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
            Fin (k + 1)) = j.succ := by
          ext; simp [Nat.mod_eq_of_lt (by omega : j.1 + 1 < k + 1)]
        rw [hj']
        simp [Fin.snoc_castSucc]
      simp_rw [hFs'_eq]
      have hFs'_m : ∀ j : Fin (k + 1), Measurable (Fs' j) := fun j ↦
        Fin.lastCases
          (by simpa [Fs', Fin.snoc_last] using
            measurable_torusConv (hFm (Fin.last k).castSucc) (hFm (Fin.last (k + 1))))
          (fun i ↦ by simpa [Fs', Fin.snoc_castSucc] using hFm i.castSucc.castSucc) j
      have hFs'_b : ∀ j : Fin (k + 1), ∃ C' : ℝ, ∀ x, |Fs' j x| ≤ C' := fun j ↦
        Fin.lastCases
          ⟨C (Fin.last k).castSucc * C (Fin.last (k + 1)), fun x ↦ by
            simpa [Fs', Fin.snoc_last] using
              abs_torusConv_le (hC (Fin.last k).castSucc) (hC (Fin.last (k + 1))) x⟩
          (fun i ↦ ⟨C i.castSucc.castSucc, fun x ↦ by
            simpa [Fs', Fin.snoc_castSucc] using hC i.castSucc.castSucc x⟩) j
      rw [← torusListConv_zero_eq_integral_aux k Fs' hFs'_m hFs'_b]
      have hlist1 : List.ofFn Fs =
          (List.ofFn fun j : Fin k ↦ Fs j.castSucc.castSucc) ++
            [Fs (Fin.last k).castSucc, Fs (Fin.last (k + 1))] := by
        rw [List.ofFn_succ' Fs, List.ofFn_succ' (fun j : Fin (k + 1) ↦ Fs j.castSucc)]
        simp [List.append_assoc]
      have hlist2 : List.ofFn Fs' =
          (List.ofFn fun j : Fin k ↦ Fs j.castSucc.castSucc) ++
            [torusConv (Fs (Fin.last k).castSucc) (Fs (Fin.last (k + 1)))] := by
        rw [List.ofFn_succ' Fs']
        simp [Fs', Fin.snoc_castSucc, Fin.snoc_last]
      rw [hlist1, hlist2, torusListConv_append_pair]

/-- Lemma 2 (Appendix A.2, `appendix:lemma_convolution_m_times`): the `m`-fold convolution of `Fs`
evaluated at `0` equals the cyclic integral over `(𝕋^d)^m`.
Note: strengthens the paper's bare integrability hypothesis with uniform boundedness (satisfied
by SGBM `[0, 1]` connectivity kernels), since general `L^1` functions need not have integrable
cyclic products (see `erratum_lemma2_l1_nonintegrable_counterexample`). -/
theorem torusListConv_zero_eq_integral {d m : ℕ} (hm : 1 ≤ m)
    {Fs : Fin m → Torus d → ℝ} (hFm : ∀ j, Measurable (Fs j))
    (hFb : ∀ j, ∃ C : ℝ, ∀ x, |Fs j x| ≤ C) :
    torusListConv (List.ofFn Fs) 0 =
      ∫ z : Fin m → Torus d, ∏ j : Fin m, Fs j (z j - z ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact torusListConv_zero_eq_integral_aux n Fs hFm hFb

theorem torusIterConv_zero_eq_integral_of_bdd {d m : ℕ} (hm : 1 ≤ m)
    {F : Torus d → ℝ} (hFm : Measurable F) (hFb : ∃ C : ℝ, ∀ x, |F x| ≤ C) :
    torusIterConv F m 0 =
      ∫ z : Fin m → Torus d, ∏ j : Fin m, F (z j - z ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  have hrep : List.ofFn (fun _ : Fin m ↦ F) = List.replicate m F := by simp
  rw [← torusListConv_replicate m F, ← hrep]
  exact torusListConv_zero_eq_integral hm (fun _ ↦ hFm) (fun _ ↦ hFb)

theorem torusIterConv_zero_eq_integral {d m : ℕ} (hm : 1 ≤ m)
    {F : Torus d → ℝ} (hF : IsValidConnectivity F) :
    torusIterConv F m 0 =
      ∫ z : Fin m → Torus d, ∏ j : Fin m, F (z j - z ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩) :=
  torusIterConv_zero_eq_integral_of_bdd hm hF.measurable ⟨1, hF.abs_le_one⟩

/-- Mixed iterated convolution `(F_in^{*p} * F_out^{*(m-p)})`, handling the boundary cases `p = 0`
(`F_out^{*m}`) and `p = m` (`F_in^{*m}`) cleanly. -/
@[expose] def mixedIterConv {d : ℕ} (FIn FOut : Torus d → ℝ) (m p : ℕ) : Torus d → ℝ :=
  if p = 0 then torusIterConv FOut m
  else if p = m then torusIterConv FIn m
  else torusConv (torusIterConv FIn p) (torusIterConv FOut (m - p))

/-- Value at `0` of the mixed iterated convolution `F_in^{*p} * F_out^{*(m-p)}(0)`. -/
@[expose] def mixedIterConvZero {d : ℕ} (FIn FOut : Torus d → ℝ) (m p : ℕ) : ℝ :=
  mixedIterConv FIn FOut m p 0

theorem mixedIterConvZero_def {d : ℕ} (FIn FOut : Torus d → ℝ) (m p : ℕ) :
    mixedIterConvZero FIn FOut m p = mixedIterConv FIn FOut m p 0 := rfl

@[simp]
theorem mixedIterConv_zero {d : ℕ} (FIn FOut : Torus d → ℝ) (m : ℕ) :
    mixedIterConv FIn FOut m 0 = torusIterConv FOut m := by simp [mixedIterConv]

@[simp]
theorem mixedIterConvZero_zero {d : ℕ} (FIn FOut : Torus d → ℝ) (m : ℕ) :
    mixedIterConvZero FIn FOut m 0 = torusIterConv FOut m 0 := by simp [mixedIterConvZero]

@[simp]
theorem mixedIterConv_self {d : ℕ} (FIn FOut : Torus d → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    mixedIterConv FIn FOut m m = torusIterConv FIn m := by
  have hm0 : m ≠ 0 := by omega
  simp [mixedIterConv, hm0]

@[simp]
theorem mixedIterConvZero_self {d : ℕ} (FIn FOut : Torus d → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    mixedIterConvZero FIn FOut m m = torusIterConv FIn m 0 := by simp [mixedIterConvZero, hm]

theorem mixedIterConv_interior {d : ℕ} (FIn FOut : Torus d → ℝ) {m p : ℕ}
    (hp0 : 0 < p) (hpm : p < m) :
    mixedIterConv FIn FOut m p = torusConv (torusIterConv FIn p) (torusIterConv FOut (m - p)) := by
  simp [mixedIterConv, hp0.ne', hpm.ne]

theorem mixedIterConvZero_interior {d : ℕ} (FIn FOut : Torus d → ℝ) {m p : ℕ}
    (hp0 : 0 < p) (hpm : p < m) :
    mixedIterConvZero FIn FOut m p =
      torusConv (torusIterConv FIn p) (torusIterConv FOut (m - p)) 0 := by
  simp [mixedIterConvZero, mixedIterConv_interior FIn FOut hp0 hpm]

private lemma torusConv_mixedIterConv_left {d : ℕ} {A B : Torus d → ℝ}
    (hAm : Measurable A) (hAb : ∃ C : ℝ, ∀ x, |A x| ≤ C)
    (hBm : Measurable B) (hBb : ∃ C : ℝ, ∀ x, |B x| ≤ C)
    {m p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) :
    torusConv A (mixedIterConv A B m p) = mixedIterConv A B (m + 1) (p + 1) := by
  obtain ⟨CA, hCA⟩ := hAb
  obtain ⟨CB, hCB⟩ := hBb
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp0
  · rw [mixedIterConv_zero, mixedIterConv_interior A B Nat.zero_lt_one (by omega)]
    simp [torusIterConv_one]
  · rcases eq_or_lt_of_le hp with rfl | hpm
    · rw [mixedIterConv_self A B hm, mixedIterConv_self A B (by omega : 1 ≤ p + 1),
        ← torusIterConv_succ A hm]
    · rw [mixedIterConv_interior A B hp0 hpm,
        mixedIterConv_interior A B (by omega : 0 < p + 1) (by omega : p + 1 < m + 1),
        ← torusConv_assoc hAm ⟨CA, hCA⟩ (measurable_torusIterConv hAm p)
          ⟨max 1 CA ^ p, bdd_torusIterConv hCA p⟩ (measurable_torusIterConv hBm (m - p))
          ⟨max 1 CB ^ (m - p), bdd_torusIterConv hCB (m - p)⟩,
        ← torusIterConv_succ A hp0, show m + 1 - (p + 1) = m - p by omega]

private lemma torusConv_mixedIterConv_right {d : ℕ} {A B : Torus d → ℝ}
    (hAm : Measurable A) (hAb : ∃ C : ℝ, ∀ x, |A x| ≤ C)
    (hBm : Measurable B) (hBb : ∃ C : ℝ, ∀ x, |B x| ≤ C)
    {m p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) :
    torusConv B (mixedIterConv A B m p) = mixedIterConv A B (m + 1) p := by
  obtain ⟨CA, hCA⟩ := hAb
  obtain ⟨CB, hCB⟩ := hBb
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp0
  · rw [mixedIterConv_zero, mixedIterConv_zero, ← torusIterConv_succ B hm]
  · rcases eq_or_lt_of_le hp with rfl | hpm
    · rw [mixedIterConv_self A B hm, mixedIterConv_interior A B hp0 (Nat.lt_succ_self p),
        show p.succ - p = 1 by omega, torusIterConv_one]
      exact torusConv_comm B (torusIterConv A p)
    · rw [mixedIterConv_interior A B hp0 hpm,
        mixedIterConv_interior A B hp0 (by omega : p < m + 1),
        ← torusConv_assoc hBm ⟨CB, hCB⟩ (measurable_torusIterConv hAm p)
          ⟨max 1 CA ^ p, bdd_torusIterConv hCA p⟩ (measurable_torusIterConv hBm (m - p))
          ⟨max 1 CB ^ (m - p), bdd_torusIterConv hCB (m - p)⟩,
        torusConv_comm B (torusIterConv A p),
        torusConv_assoc (measurable_torusIterConv hAm p) ⟨max 1 CA ^ p, bdd_torusIterConv hCA p⟩
          hBm ⟨CB, hCB⟩ (measurable_torusIterConv hBm (m - p))
          ⟨max 1 CB ^ (m - p), bdd_torusIterConv hCB (m - p)⟩,
        ← torusIterConv_succ B (by omega : 1 ≤ m - p), show m + 1 - p = m - p + 1 by omega]

private lemma mixedIterConv_neg_right {d : ℕ} (A B : Torus d → ℝ) :
    ∀ m p : ℕ, p ≤ m →
      mixedIterConv A (fun x ↦ -B x) m p = fun y ↦ (-1 : ℝ) ^ (m - p) * mixedIterConv A B m p y
  | m, p, hp => by
      rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp0
      · rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp [mixedIterConv, torusIterConv_zero]
        · simp only [mixedIterConv_zero, Nat.sub_zero]
          simpa only [neg_one_mul] using torusIterConv_smul (-1 : ℝ) B m hm0
      · rcases eq_or_lt_of_le hp with rfl | hpm
        · simp [mixedIterConv_self A _ hp0]
        · simp only [mixedIterConv_interior A _ hp0 hpm]
          have h := torusIterConv_smul (-1 : ℝ) B (m - p) (by omega)
          simp only [neg_one_mul] at h
          rw [h, torusConv_smul_right]

private lemma torusIterConv_add_eq_sum {d : ℕ} {A B : Torus d → ℝ}
    (hAm : Measurable A) (hAb : ∃ C : ℝ, ∀ x, |A x| ≤ C)
    (hBm : Measurable B) (hBb : ∃ C : ℝ, ∀ x, |B x| ≤ C) :
    ∀ m : ℕ, 1 ≤ m →
      torusIterConv (fun x ↦ A x + B x) m =
        fun x ↦ ∑ p ∈ Finset.range (m + 1), (m.choose p : ℝ) * mixedIterConv A B m p x
  | 0, hm => by omega
  | 1, _ => by funext x; simp [torusIterConv_one, Finset.sum_range_succ, add_comm]
  | m + 2, _ => by
      obtain ⟨CA, hCA⟩ := hAb
      obtain ⟨CB, hCB⟩ := hBb
      have hm1 : 1 ≤ m + 1 := by omega
      have hABm : Measurable (fun x ↦ A x + B x) := hAm.add hBm
      have hABb : ∀ x, |A x + B x| ≤ CA + CB :=
        fun x ↦ (abs_add_le _ _).trans (add_le_add (hCA x) (hCB x))
      have hih := torusIterConv_add_eq_sum hAm ⟨CA, hCA⟩ hBm ⟨CB, hCB⟩ (m + 1) hm1
      rw [torusIterConv_succ _ hm1, hih]
      have hsum_m : Measurable (fun x ↦ ∑ p ∈ Finset.range (m + 2),
          ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 1) p x) := by
        rw [← hih]; exact measurable_torusIterConv hABm (m + 1)
      have hsum_b : ∃ C : ℝ, ∀ x, |∑ p ∈ Finset.range (m + 2),
          ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 1) p x| ≤ C := by
        have hb0 : ∃ C : ℝ, ∀ x, |torusIterConv (fun x ↦ A x + B x) (m + 1) x| ≤ C :=
          ⟨max 1 (CA + CB) ^ (m + 1), bdd_torusIterConv hABb (m + 1)⟩
        rw [hih] at hb0; exact hb0
      rw [torusConv_add_left hAm ⟨CA, hCA⟩ hBm ⟨CB, hCB⟩ hsum_m hsum_b]
      have hsplit : ∀ H : Torus d → ℝ, Measurable H → (∃ C : ℝ, ∀ x, |H x| ≤ C) →
          ∀ y, torusConv H (fun x ↦ ∑ p ∈ Finset.range (m + 2),
            ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 1) p x) y =
            ∑ p ∈ Finset.range (m + 2),
              ((m + 1).choose p : ℝ) * torusConv H (mixedIterConv A B (m + 1) p) y := by
        intro H hHm ⟨CH, hCH⟩ y
        have hCH0 : 0 ≤ CH := le_trans (abs_nonneg _) (hCH 0)
        simp only [torusConv_def, Finset.mul_sum]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          have hmul : (fun x : Torus d ↦ H (y - x) * (((m + 1).choose p : ℝ) *
              mixedIterConv A B (m + 1) p x)) =
              fun x ↦ ((m + 1).choose p : ℝ) * (H (y - x) * mixedIterConv A B (m + 1) p x) := by
            funext x; ring
          rw [hmul, integral_const_mul]
        · intro p _
          have hpm : Measurable (mixedIterConv A B (m + 1) p) := by
            by_cases hp0 : p = 0
            · simp [hp0, measurable_torusIterConv hBm]
            · by_cases hpe : p = m + 1
              · simp [hpe, measurable_torusIterConv hAm]
              · simp only [mixedIterConv, hp0, hpe, ↓reduceIte]
                exact measurable_torusConv (measurable_torusIterConv hAm p)
                  (measurable_torusIterConv hBm (m + 1 - p))
          have hpb : ∃ C' : ℝ, ∀ x, |mixedIterConv A B (m + 1) p x| ≤ C' := by
            by_cases hp0 : p = 0
            · exact ⟨max 1 CB ^ (m + 1), fun x ↦ by simp [hp0, bdd_torusIterConv hCB (m + 1) x]⟩
            · by_cases hpe : p = m + 1
              · exact ⟨max 1 CA ^ (m + 1), fun x ↦ by simp [hpe, bdd_torusIterConv hCA (m + 1) x]⟩
              · exact ⟨max 1 CA ^ p * max 1 CB ^ (m + 1 - p), fun x ↦ by
                  simp only [mixedIterConv, hp0, hpe, ↓reduceIte]
                  exact abs_torusConv_le (bdd_torusIterConv hCA p)
                    (bdd_torusIterConv hCB (m + 1 - p)) x⟩
          obtain ⟨Cp, hCp⟩ := hpb
          refine integrable_of_measurable_of_bdd
            (((hHm.comp (measurable_const.sub measurable_id)).mul
              (measurable_const.mul hpm)).aestronglyMeasurable)
            (CH * (((m + 1).choose p : ℝ) * Cp)) fun x ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul (hCH _)
            (mul_le_mul (le_of_eq (abs_of_nonneg (Nat.cast_nonneg _))) (hCp _)
              (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hCH0
      funext y
      rw [hsplit A hAm ⟨CA, hCA⟩ y, hsplit B hBm ⟨CB, hCB⟩ y]
      have hL : (∑ p ∈ Finset.range (m + 2),
          ((m + 1).choose p : ℝ) * torusConv A (mixedIterConv A B (m + 1) p) y) =
          ∑ p ∈ Finset.range (m + 2),
            ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 2) (p + 1) y :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [torusConv_mixedIterConv_left hAm ⟨CA, hCA⟩ hBm ⟨CB, hCB⟩ hm1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]
      have hR : (∑ p ∈ Finset.range (m + 2),
          ((m + 1).choose p : ℝ) * torusConv B (mixedIterConv A B (m + 1) p) y) =
          ∑ p ∈ Finset.range (m + 2),
            ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 2) p y :=
        Finset.sum_congr rfl fun p hp ↦ by
          rw [torusConv_mixedIterConv_right hAm ⟨CA, hCA⟩ hBm ⟨CB, hCB⟩ hm1
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]
      rw [hL, hR]
      have hS1 : (∑ p ∈ Finset.range (m + 2),
          ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 2) (p + 1) y) =
          ∑ p ∈ Finset.range (m + 3),
            (if p = 0 then (0 : ℝ) else ((m + 1).choose (p - 1) : ℝ)) *
              mixedIterConv A B (m + 2) p y := by
        rw [Finset.sum_range_succ' _ (m + 2)]; simp [add_comm]
      have hS2 : (∑ p ∈ Finset.range (m + 2),
          ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 2) p y) =
          ∑ p ∈ Finset.range (m + 3),
            ((m + 1).choose p : ℝ) * mixedIterConv A B (m + 2) p y := by
        rw [Finset.sum_range_succ _ (m + 2)]; simp
      rw [hS1, hS2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← add_mul]
      congr 1
      cases p with | zero => simp | succ q => simp [Nat.choose_succ_succ, add_comm]

/-- Binomial identity connecting `(F_in ± F_out)/2` iterated convolutions at `0` with mixed
iterated convolutions (`hosc_main_text_modified_after_reviews.tex`, lines 251–253 in the proof of
Theorem 1). -/
theorem binomial_torusIterConv_zero {d m : ℕ} (hm : 1 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    (1 / 2 : ℝ) ^ m * ∑ p ∈ Finset.range (m + 1),
        (m.choose p : ℝ) * (1 + (-1 : ℝ) ^ (m - p)) * mixedIterConvZero FIn FOut m p =
      torusIterConv (fun x ↦ (FIn x + FOut x) / 2) m 0 +
        torusIterConv (fun x ↦ (FIn x - FOut x) / 2) m 0 := by
  have h1 : (fun x ↦ (FIn x + FOut x) / 2) = fun x ↦ (1 / 2 : ℝ) * (FIn x + FOut x) := by
    funext x; ring
  have h2 : (fun x ↦ (FIn x - FOut x) / 2) = fun x ↦ (1 / 2 : ℝ) * (FIn x + (-FOut x)) := by
    funext x; ring
  rw [h1, h2, torusIterConv_smul (1 / 2) _ m hm, torusIterConv_smul (1 / 2) _ m hm]
  have hAdd := congrFun (torusIterConv_add_eq_sum hIn.measurable ⟨1, hIn.abs_le_one⟩
    hOut.measurable ⟨1, hOut.abs_le_one⟩ m hm) 0
  have hmneg : Measurable (fun x : Torus d ↦ -FOut x) := hOut.measurable.neg
  have hSub := congrFun (torusIterConv_add_eq_sum hIn.measurable ⟨1, hIn.abs_le_one⟩
    hmneg ⟨1, fun x ↦ by simpa using hOut.abs_le_one x⟩ m hm) 0
  dsimp only
  rw [hAdd, hSub, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hneg := congrFun (mixedIterConv_neg_right FIn FOut m p hp_le) 0
  rw [hneg, ← mixedIterConvZero_def]
  ring

private lemma count_ofFn_eq_card_filter {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (f : Fin m → α) (a : α),
      (List.ofFn f).count a = (Finset.univ.filter fun j : Fin m ↦ f j = a).card
  | 0, f, a => by simp
  | m + 1, f, a => by
      rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card_filter (fun j : Fin m ↦ f j.succ) a,
        Fin.univ_succ, Finset.filter_cons]
      by_cases h0 : f 0 = a <;>
        simp [h0, Finset.filter_map, Finset.card_map, add_comm]

theorem torusListConv_ite_zero {d m : ℕ} (hm : 1 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (s : Finset (Fin m)) :
    torusListConv (List.ofFn fun j : Fin m ↦ if j ∈ s then FIn else FOut) 0 =
      mixedIterConvZero FIn FOut m s.card := by
  let Fs : Fin m → Torus d → ℝ := fun j ↦ if j ∈ s then FIn else FOut
  have hm_list : ∀ F ∈ List.ofFn Fs, Measurable F := by
    intro F hF; rw [List.mem_ofFn] at hF; obtain ⟨j, rfl⟩ := hF
    by_cases hj : j ∈ s <;> simp [Fs, hj, hIn.measurable, hOut.measurable]
  have hb_list : ∀ F ∈ List.ofFn Fs, ∃ C : ℝ, ∀ x, |F x| ≤ C := by
    intro F hF; rw [List.mem_ofFn] at hF; obtain ⟨j, rfl⟩ := hF
    by_cases hj : j ∈ s <;> simp only [Fs, hj, ↓reduceIte]
    · exact ⟨1, hIn.abs_le_one⟩
    · exact ⟨1, hOut.abs_le_one⟩
  have hperm : (List.ofFn Fs).Perm
      (List.replicate s.card FIn ++ List.replicate (m - s.card) FOut) := by
    classical
    rw [List.perm_iff_count]
    intro a
    rw [count_ofFn_eq_card_filter Fs a, List.count_append, List.count_replicate,
      List.count_replicate]
    have hcard_le : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Finset.card_fin m)
    by_cases ha1 : a = FIn <;> by_cases ha2 : a = FOut
    · have heq : (Finset.univ.filter fun j : Fin m ↦ Fs j = a) = Finset.univ := by
        ext j; by_cases hj : j ∈ s <;> simp [Fs, ← ha1, ← ha2]
      rw [heq, Finset.card_univ, Fintype.card_fin]
      simp [← ha1, ← ha2]
      omega
    · have heq : (Finset.univ.filter fun j : Fin m ↦ Fs j = a) = s := by
        ext j; by_cases hj : j ∈ s <;> simp [Fs, hj, ← ha1, Ne.symm ha2]
      rw [heq]; simp [← ha1, Ne.symm ha2]
    · have heq : (Finset.univ.filter fun j : Fin m ↦ Fs j = a) = sᶜ := by
        ext j; by_cases hj : j ∈ s <;> simp [Fs, hj, Ne.symm ha1, ← ha2]
      rw [heq, Finset.card_compl, Fintype.card_fin]; simp [Ne.symm ha1, ← ha2]
    · have heq : (Finset.univ.filter fun j : Fin m ↦ Fs j = a) = ∅ := by
        ext j; by_cases hj : j ∈ s <;> simp [Fs, hj, Ne.symm ha1, Ne.symm ha2]
      rw [heq, Finset.card_empty]; simp [Ne.symm ha1, Ne.symm ha2]
  rw [torusListConv_perm hperm hm_list hb_list]
  rcases Nat.eq_zero_or_pos s.card with hs0 | hs_pos
  · simp [hs0, torusListConv_replicate, mixedIterConvZero_zero]
  · have hcard_le : s.card ≤ m := (Finset.card_le_univ s).trans_eq (Finset.card_fin m)
    rcases eq_or_lt_of_le hcard_le with hsm | hsm
    · simp [hsm, torusListConv_replicate, mixedIterConvZero_self, hm]
    · have hconv_rep : ∀ (n1 n2 : ℕ) (A B : Torus d → ℝ),
          1 ≤ n1 → 1 ≤ n2 →
          Measurable A → (∃ C : ℝ, ∀ x, |A x| ≤ C) →
          Measurable B → (∃ C : ℝ, ∀ x, |B x| ≤ C) →
          torusListConv (List.replicate n1 A ++ List.replicate n2 B) =
            torusConv (torusIterConv A n1) (torusIterConv B n2) := by
        intro n1 n2 A B hn1 hn2 hAm hAb hBm hBb
        induction n1 with
        | zero => omega
        | succ k ih =>
            cases k with
            | zero =>
                have hne : List.replicate n2 B ≠ [] := by
                  intro he; have := congrArg List.length he; simp at this; omega
                rw [List.replicate_one, List.singleton_append,
                  torusListConv_cons_of_ne_nil A hne, torusListConv_replicate, torusIterConv_one]
            | succ k' =>
                obtain ⟨CA, hCA⟩ := hAb
                obtain ⟨CB, hCB⟩ := hBb
                rw [List.replicate_succ, List.cons_append]
                have hne : List.replicate (k' + 1) A ++ List.replicate n2 B ≠ [] := by simp
                rw [torusListConv_cons_of_ne_nil A hne, ih (by omega),
                  ← torusConv_assoc hAm ⟨CA, hCA⟩
                    (measurable_torusIterConv hAm (k' + 1))
                    ⟨max 1 CA ^ (k' + 1), bdd_torusIterConv hCA (k' + 1)⟩
                    (measurable_torusIterConv hBm n2) ⟨max 1 CB ^ n2, bdd_torusIterConv hCB n2⟩,
                  ← torusIterConv_succ A (by omega : 1 ≤ k' + 1)]
      rw [hconv_rep s.card (m - s.card) FIn FOut hs_pos (by omega)
        hIn.measurable ⟨1, hIn.abs_le_one⟩ hOut.measurable ⟨1, hOut.abs_le_one⟩,
        mixedIterConvZero_interior FIn FOut hs_pos hsm]

/-- For `m ≥ 2` and any bounded measurable even `H : 𝕋^d → ℝ`,
`(H^{*m})(0) = ∑' k, \widehat{H}(k)^m` by Parseval's identity (without requiring Fourier series
convergence at `0`). -/
theorem hasSum_pow_torusFourierCoeff_eq_torusIterConv_zero {d m : ℕ} (hm : 2 ≤ m)
    {H : Torus d → ℝ} (hHm : Measurable H) (hHb : ∃ C : ℝ, ∀ x, |H x| ≤ C)
    (hHeven : ∀ x : Torus d, H (-x) = H x) :
    HasSum (fun k : Fin d → ℤ ↦ (torusFourierCoeff H k) ^ m) (torusIterConv H m 0) := by
  obtain ⟨C, hC⟩ := hHb
  have hm1 : 1 ≤ m - 1 := by omega
  have hm_eq : (m - 1) + 1 = m := by omega
  have hMemH := memLp_ofReal_of_bdd hHm hC
  have hMemHm1 := memLp_ofReal_of_bdd (measurable_torusIterConv hHm (m - 1))
    (bdd_torusIterConv hC (m - 1))
  have hParseval := hasSum_prod_mFourierCoeff_vol
    (hMemH.toLp (fun x : Torus d ↦ (H x : ℂ)))
    (hMemHm1.toLp (fun x : Torus d ↦ (torusIterConv H (m - 1) x : ℂ)))
  have hfun : (fun k : Fin d → ℤ ↦
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (hMemH.toLp (fun x ↦ (H x : ℂ))) k) *
        UnitAddTorus.mFourierCoeff
          (hMemHm1.toLp (fun x ↦ (torusIterConv H (m - 1) x : ℂ))) k) =
      fun k ↦ ((torusFourierCoeff H k ^ m : ℝ) : ℂ) := by
    funext k
    rw [mFourierCoeff_toLp_of_bdd hMemH k, mFourierCoeff_toLp_of_bdd hMemHm1 k,
      torusFourierCoeffC_eq_ofReal_of_even hHeven k,
      torusFourierCoeffC_eq_ofReal_of_even (torusIterConv_even hHeven (m - 1)) k,
      torusFourierCoeff_torusIterConv_of_bdd hHm ⟨C, hC⟩ hHeven k (m - 1) hm1]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1; conv_rhs => rw [← hm_eq, pow_succ']
  have hint :
      (∫ t : Torus d,
        (starRingEnd ℂ) ((hMemH.toLp (fun x : Torus d ↦ (H x : ℂ))) t) *
          (hMemHm1.toLp (fun x : Torus d ↦ (torusIterConv H (m - 1) x : ℂ))) t) =
      ((torusIterConv H m 0 : ℝ) : ℂ) := by
    have hae : (fun t : Torus d ↦
        (starRingEnd ℂ) ((hMemH.toLp (fun x ↦ (H x : ℂ))) t) *
          (hMemHm1.toLp (fun x ↦ (torusIterConv H (m - 1) x : ℂ))) t) =ᵐ[volume]
        fun t : Torus d ↦ ((H t * torusIterConv H (m - 1) t : ℝ) : ℂ) := by
      filter_upwards [hMemH.coeFn_toLp, hMemHm1.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [integral_congr_ae hae]
    trans ((∫ t : Torus d, H t * torusIterConv H (m - 1) t : ℝ) : ℂ)
    · exact integral_ofReal
    · congr 1
      calc (∫ t : Torus d, H t * torusIterConv H (m - 1) t)
          = ∫ t : Torus d, H (0 - t) * torusIterConv H (m - 1) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
              dsimp only; rw [zero_sub, hHeven t])
        _ = torusConv H (torusIterConv H (m - 1)) 0 := (torusConv_def H _ 0).symm
        _ = torusIterConv H m 0 := by conv_rhs => rw [← hm_eq, torusIterConv_succ H hm1]
  rw [hfun, hint] at hParseval
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hParseval

/-- Parseval representation for the sum of `m`-fold convolutions at `0` of `(F_in ± F_out)/2`. -/
theorem iterConv_zero_eq_tsum_fourier {d m : ℕ} (hm : 1 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (hIn0 : HasFourierSeriesAtZero FIn) (hOut0 : HasFourierSeriesAtZero FOut) :
    torusIterConv (fun x ↦ (FIn x + FOut x) / 2) m 0 +
        torusIterConv (fun x ↦ (FIn x - FOut x) / 2) m 0 =
      ∑' k : Fin d → ℤ,
        (((torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2) ^ m +
          ((torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2) ^ m) := by
  let Hp : Torus d → ℝ := fun x ↦ (FIn x + FOut x) / 2
  let Hm : Torus d → ℝ := fun x ↦ (FIn x - FOut x) / 2
  have hHpm : Measurable Hp := (hIn.measurable.add hOut.measurable).div_const 2
  have hHmm : Measurable Hm := (hIn.measurable.sub hOut.measurable).div_const 2
  have hHpb : ∃ C : ℝ, ∀ x, |Hp x| ≤ C := ⟨1, fun x ↦ by
    dsimp [Hp]; rw [abs_le]
    exact ⟨by linarith [hIn.nonneg x, hOut.nonneg x], by linarith [hIn.le_one x, hOut.le_one x]⟩⟩
  have hHmb : ∃ C : ℝ, ∀ x, |Hm x| ≤ C := ⟨1, fun x ↦ by
    dsimp [Hm]; rw [abs_le]
    exact ⟨by linarith [hIn.nonneg x, hOut.le_one x], by linarith [hIn.le_one x, hOut.nonneg x]⟩⟩
  have hHpeven : ∀ x, Hp (-x) = Hp x := fun x ↦ by simp [Hp, hIn.even x, hOut.even x]
  have hHmeven : ∀ x, Hm (-x) = Hm x := fun x ↦ by simp [Hm, hIn.even x, hOut.even x]
  have hcoeff_p : ∀ k, torusFourierCoeff Hp k =
      (torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 := fun k ↦ by
    have hmul : Hp = fun x ↦ (1 / 2 : ℝ) * (FIn x + FOut x) := by funext x; simp [Hp]; ring
    rw [hmul, torusFourierCoeff_smul, torusFourierCoeff_add hIn.integrable hOut.integrable]; ring
  have hcoeff_m : ∀ k, torusFourierCoeff Hm k =
      (torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 := fun k ↦ by
    have hmul : Hm = fun x ↦ (1 / 2 : ℝ) * (FIn x - FOut x) := by funext x; simp [Hm]; ring
    rw [hmul, torusFourierCoeff_smul, torusFourierCoeff_sub hIn.integrable hOut.integrable]; ring
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hsIn := (hasFourierSeriesAtZero_iff FIn).mp hIn0
    have hsOut := (hasFourierSeriesAtZero_iff FOut).mp hOut0
    have hsp : HasSum (torusFourierCoeff Hp) (Hp 0) := by
      simpa only [← hcoeff_p] using (hsIn.add hsOut).div_const 2
    have hsm : HasSum (torusFourierCoeff Hm) (Hm 0) := by
      simpa only [← hcoeff_m] using (hsIn.sub hsOut).div_const 2
    simpa only [torusIterConv_one, pow_one, hcoeff_p, hcoeff_m] using (hsp.add hsm).tsum_eq.symm
  · have hsp := hasSum_pow_torusFourierCoeff_eq_torusIterConv_zero hm2 hHpm hHpb hHpeven
    have hsm := hasSum_pow_torusFourierCoeff_eq_torusIterConv_zero hm2 hHmm hHmb hHmeven
    simpa only [hcoeff_p, hcoeff_m] using (hsp.add hsm).tsum_eq.symm

/-! ### Lemma 3 (Appendix A.3): Fourier transform and edge density of the GBM indicator -/

private lemma integral_indicator_Icc_fourier (r : ℝ) (hr : 0 ≤ r) (n : ℤ) :
    ∫ t : ℝ, (Icc (-r) r).indicator (fun t : ℝ ↦ fourier (-n) (t : UnitAddCircle)) t =
      ((2 * r * Real.sinc (2 * Real.pi * (n : ℝ) * r) : ℝ) : ℂ) := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  by_cases hn : n = 0
  · subst hn
    simp only [neg_zero, fourier_zero, intervalIntegral.integral_const, Complex.real_smul,
      sub_neg_eq_add, Int.cast_zero, mul_zero, zero_mul, Real.sinc_zero, mul_one]
    push_cast; ring
  · set c : ℝ := 2 * Real.pi * (n : ℝ)
    have hc : c ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn)
    have hint_eq : (∫ t in -r..r, fourier (-n) (t : UnitAddCircle)) =
        ∫ t in -r..r, Complex.exp (((-t) * c : ℝ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [fourier_coe_apply]; congr 1; simp only [c]; push_cast; ring
    rw [hint_eq]
    have hneg : (∫ t in -r..r, Complex.exp (((-t) * c : ℝ) * Complex.I)) =
        ∫ t in -r..r, Complex.exp ((t * c : ℝ) * Complex.I) := by
      simpa only [neg_neg] using intervalIntegral.integral_comp_neg (a := -r) (b := r)
        (fun u : ℝ ↦ Complex.exp ((u * c : ℝ) * Complex.I))
    rw [hneg]
    have hmul := intervalIntegral.integral_comp_mul_right
      (fun u : ℝ ↦ Complex.exp (u * Complex.I)) hc (a := -r) (b := r)
    simp only [Complex.ofReal_mul] at hmul ⊢
    rw [hmul, neg_mul, integral_exp_mul_I_eq_sinc (r * c), Complex.real_smul, mul_comm r c]
    push_cast
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    field_simp

/-- Lemma 3 (Appendix A.3, `lemma:computation_fourier_transform_square_signal`): exact Fourier
transform of the `d`-dimensional Geometric Block Model indicator `1(‖x‖ ≤ r)` for `0 < r < 1 / 2`.
Note: corrects the missing parentheses in `hosc_appendix.tex` (unnumbered displays at lines 74 and
105), where the factor `(2r)^d = 2^d r^d` is printed as `2r^d`. -/
theorem gbm_fourierCoeff {d : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) (k : Fin d → ℤ) :
    torusFourierCoeff (gbmConnectivity r) k =
      (2 * r) ^ d * ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * r) := by
  have hC : torusFourierCoeffC (gbmConnectivity r) k =
      (((2 * r) ^ d * ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * r) : ℝ) : ℂ) := by
    rw [torusFourierCoeffC_def, UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ ↦ -(1 / 2 : ℝ))]
    have hbox : {x : Fin d → ℝ | ∀ i : Fin d, x i ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1)} =
        Set.univ.pi fun _ : Fin d ↦ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]; norm_num
    rw [hbox, ← integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
    have heq_ind : (fun x : Fin d → ℝ ↦
        (Set.univ.pi fun _ : Fin d ↦ Ioc (-(1 / 2 : ℝ)) (1 / 2)).indicator
          (fun x ↦ UnitAddTorus.mFourier (-k) (fun i ↦ (x i : UnitAddCircle)) •
            (gbmConnectivity r (fun i ↦ (x i : UnitAddCircle)) : ℂ)) x) =
        fun x : Fin d → ℝ ↦ ∏ j : Fin d,
          (Icc (-r) r).indicator (fun t : ℝ ↦ fourier (-k j) (t : UnitAddCircle)) (x j) := by
      funext x
      by_cases hx_box : ∀ j : Fin d, x j ∈ Icc (-r) r
      · have hx_pi : x ∈ Set.univ.pi fun _ : Fin d ↦ Ioc (-(1 / 2 : ℝ)) (1 / 2) :=
          fun j _ ↦ ⟨by linarith [(hx_box j).1], by linarith [(hx_box j).2]⟩
        rw [Set.indicator_of_mem hx_pi]
        have hnorm : torusSupNorm (fun i ↦ (x i : UnitAddCircle)) ≤ r := by
          rw [torusSupNorm_le_iff _ hr0.le]
          intro j
          rw [circleCoord_coe_of_mem_Ioc (hx_pi j (Set.mem_univ j)), abs_le]
          exact hx_box j
        simp only [gbmConnectivity_apply, hnorm, ↓reduceIte, Complex.ofReal_one, smul_eq_mul,
          mul_one, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        exact (Set.indicator_of_mem (hx_box j)
          (fun t : ℝ ↦ fourier (-k j) (t : UnitAddCircle))).symm
      · push Not at hx_box
        obtain ⟨j₀, hj₀⟩ := hx_box
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (Set.indicator_of_notMem hj₀ _)]
        by_cases hx_pi : x ∈ Set.univ.pi fun _ : Fin d ↦ Ioc (-(1 / 2 : ℝ)) (1 / 2)
        · rw [Set.indicator_of_mem hx_pi]
          have hnot : ¬ torusSupNorm (fun i ↦ (x i : UnitAddCircle)) ≤ r := by
            rw [torusSupNorm_le_iff _ hr0.le]; push Not
            refine ⟨j₀, ?_⟩
            rw [circleCoord_coe_of_mem_Ioc (hx_pi j₀ (Set.mem_univ j₀))]
            contrapose! hj₀; exact abs_le.mp hj₀
          simp [gbmConnectivity_apply, hnot]
        · exact Set.indicator_of_notMem hx_pi _
    rw [heq_ind, MeasureTheory.integral_fintype_prod_volume_eq_prod]
    simp_rw [integral_indicator_Icc_fourier r hr0.le]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [torusFourierCoeff_def, hC, Complex.ofReal_re]

/-- Edge density of the `d`-dimensional Geometric Block Model for `0 < r < 1 / 2`. -/
theorem gbm_edgeDensity {d : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    edgeDensity (d := d) (gbmConnectivity r) = (2 * r) ^ d := by
  rw [edgeDensity_eq_fourier_zero, gbm_fourierCoeff hr0 hr1 0]; simp

/-! ### Section 5.2: Waxman Block Model specializations -/

/-- WBM with zero decay slope `s = 0` reduces to the SBM with probability `min 1 q`. -/
theorem wbmConnectivity_zero_slope {d : ℕ} (q : ℝ) :
    wbmConnectivity (d := d) q 0 = sbmConnectivity (min 1 q) := by
  funext x; simp [wbmConnectivity_apply, sbmConnectivity_apply]

/-- As `s → ∞` with `q = exp(r * s)`, the WBM kernel converges pointwise everywhere on `𝕋^d` to
the GBM indicator `1(‖x‖ ≤ r)`. -/
theorem wbmConnectivity_tendsto_gbm {d : ℕ} (r : ℝ) (x : Torus d) :
    Tendsto (fun s : ℝ ↦ wbmConnectivity (Real.exp (r * s)) s x) atTop
      (𝓝 (gbmConnectivity r x)) := by
  have hfun : (fun s : ℝ ↦ wbmConnectivity (Real.exp (r * s)) s x) =
      fun s : ℝ ↦ min 1 (Real.exp (s * (r - torusSupNorm x))) := by
    funext s; rw [wbmConnectivity_apply, ← Real.exp_add]; congr 2; ring
  rw [hfun]
  rcases lt_trichotomy (torusSupNorm x) r with hlt | heq | hgt
  · have hpos : 0 < r - torusSupNorm x := sub_pos.mpr hlt
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (s * (r - torusSupNorm x))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hpos)
    have hev : (fun s : ℝ ↦ min 1 (Real.exp (s * (r - torusSupNorm x)))) =ᶠ[atTop] fun _ ↦ 1 := by
      filter_upwards [hexp.eventually_ge_atTop (1 : ℝ)] with s hs
      exact min_eq_left hs
    have hgbm : gbmConnectivity r x = 1 := by simp [gbmConnectivity_apply, hlt.le]
    rw [hgbm]
    exact tendsto_const_nhds.congr' hev.symm
  · simp [heq]
  · have hneg : r - torusSupNorm x < 0 := sub_neg.mpr hgt
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (s * (r - torusSupNorm x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hneg)
    have hmin : Tendsto (fun s : ℝ ↦ min 1 (Real.exp (s * (r - torusSupNorm x)))) atTop
        (𝓝 (min 1 0)) := tendsto_const_nhds.min hexp
    have hgbm : gbmConnectivity r x = 0 := by simp [gbmConnectivity_apply, hgt]
    rw [hgbm]; simpa using hmin

end Papers.arxiv_2009_11353
