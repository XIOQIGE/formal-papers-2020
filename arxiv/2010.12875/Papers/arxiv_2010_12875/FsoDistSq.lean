module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_12875.FsoGeometry
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Density

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# S-CH Squared-Distance Density, CDF, and Law (`arXiv:2010.12875v2`)

Formalizes the Jacobian determinant, radial integration limits, 3D Lebesgue sublevel-set measure,
PDF normalization, written outer-rim sub-unity mass, CDF identity, and pushforward law for the
satellite-to-cluster-head (S-CH) squared distance $d_k^2$ in Section II-A (Lemma 2, Eq. (8)) and
Appendix II (Eqs. (52)–(58)) of `arXiv:2010.12875v2`.

## Main declarations

* `fsoDistSq_jacobian_det`, `fsoDistSqPDF_eq_integral`, `fsoDistSqPDFTrue_eq_integral`:
  change-of-variables Jacobian and marginalization over $l_k$ (Lemma 2, Eq. (8), and Appendix II,
  Eqs. (53)–(55)).
* `fso_geom_support_bounds`, `fsoTau_bounds_of_mem`, `fsoTau_strict_lt_of_mem`,
  `integral_fsoDistSqPDF_eq_one`, `integral_fsoDistSqPDF_written_lt_one`: support ordering, radial
  limit bounds, normalization on the true geometric support, and strict sub-unity mass on the
  written outer-rim interval (Lemma 2, Eq. (8), and Appendix II, Eqs. (52), (56)–(57)).
* `volume_sphericalConeShell_distSq_le`, `uniform_sphericalConeShell_distSq_cdf`,
  `hasLaw_distSq_uniform_sphericalConeShell`: 3D Lebesgue sublevel measure, CDF identity, and
  explicit pushforward density law for a uniform point in $\mathcal{V}$ (Appendix II,
  Eq. (58)).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section II-A `\label{lemmapdfdk2}`, Lemma 2, Eq. (8),
  and Appendix II Eqs. (52)–(58)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Nat NNReal Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. Jacobian Determinant, Marginalization, and Support Ordering -/

/-- Magnitude of the Jacobian determinant of $(l_k, \xi_k) \mapsto
(l_k^2 + L^2 - 2 l_k L \cos\xi_k, l_k)$ equals $2 l_k L \sin\xi_k$ for $l_k > 0$, $L > 0$, and
$0 < \xi_k < \pi$ (Appendix II, Eq. (53)). -/
theorem fsoDistSq_jacobian_det {l_k L ξ_k : ℝ}
    (hl : 0 < l_k) (hL : 0 < L) (hξ₀ : 0 < ξ_k) (hξπ : ξ_k < Real.pi) :
    |((2 * l_k - 2 * L * Real.cos ξ_k) * 0 - (2 * l_k * L * Real.sin ξ_k) * 1)| =
      2 * l_k * L * Real.sin ξ_k := by
  have hsin : 0 < Real.sin ξ_k := Real.sin_pos_of_pos_of_lt_pi hξ₀ hξπ
  have hpos : 0 < 2 * l_k * L * Real.sin ξ_k := by positivity
  rw [show (2 * l_k - 2 * L * Real.cos ξ_k) * 0 - (2 * l_k * L * Real.sin ξ_k) * 1 =
      -(2 * l_k * L * Real.sin ξ_k) by ring, abs_neg, abs_of_pos hpos]

private lemma fso_tau_linear_integral (R H_U H_S ξ₀ x : ℝ) :
    (∫ y in (fsoTau1 R H_U H_S x)..(fsoTau2 R H_U H_S ξ₀ x),
      Real.pi * y / (sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S)) =
      Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
        ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2) := by
  have hrewrite :
      (∫ y in (fsoTau1 R H_U H_S x)..(fsoTau2 R H_U H_S ξ₀ x),
        Real.pi * y / (sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S)) =
      (Real.pi / (sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S)) *
        ∫ y in (fsoTau1 R H_U H_S x)..(fsoTau2 R H_U H_S ξ₀ x), y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hrewrite, integral_id]; ring

/-- Integrating the joint density $f_{d_k^2, l_k}(x, y) = \frac{\pi y}{VL}$ over
$y \in [\tau_1(x), \tau_2(x)]$ yields `fsoDistSqPDF R H_U H_S ξ₀ x` for
$d_{\min}^2 \le x \le d_{\max}^2$ (Lemma 2, Eq. (8), and Appendix II, Eq. (55)). -/
theorem fsoDistSqPDF_eq_integral {R H_U H_S ξ₀ x : ℝ}
    (hx₁ : (fsoMinDist H_S) ^ 2 ≤ x) (hx₂ : x ≤ (fsoMaxDist R H_U H_S ξ₀) ^ 2) :
    (∫ y in (fsoTau1 R H_U H_S x)..(fsoTau2 R H_U H_S ξ₀ x),
      Real.pi * y / (sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S)) =
      fsoDistSqPDF R H_U H_S ξ₀ x := by
  rw [fsoDistSqPDF_of_mem hx₁ hx₂, fso_tau_linear_integral]

/-- Integrating the joint density $f_{d_k^2, l_k}(x, y) = \frac{\pi y}{VL}$ over
$y \in [\tau_1(x), \tau_2(x)]$ yields `fsoDistSqPDFTrue R H_U H_S ξ₀ x` on the true geometric
support $[H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$ (repaired Lemma 2, Eq. (8)). -/
theorem fsoDistSqPDFTrue_eq_integral {R H_U H_S ξ₀ x : ℝ}
    (hx₁ : (fsoMinDist H_S) ^ 2 ≤ x) (hx₂ : x ≤ fsoTrueMaxDistSq R H_U H_S ξ₀) :
    (∫ y in (fsoTau1 R H_U H_S x)..(fsoTau2 R H_U H_S ξ₀ x),
      Real.pi * y / (sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S)) =
      fsoDistSqPDFTrue R H_U H_S ξ₀ x := by
  rw [fsoDistSqPDFTrue_of_mem hx₁ hx₂, fso_tau_linear_integral]

/-- Basic positivity and ordering bounds for the S-CH geometry when
$R + H_{\rm U} \le L\cos\xi_0$, showing in particular that the written outer-rim maximum
$d_{\max}^2$ is strictly smaller than the inner-rim maximum $R^2 + L^2 - 2RL\cos\xi_0$
(Lemma 2, Eq. (8), and Appendix II, Eq. (52)). -/
theorem fso_geom_support_bounds {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀) :
    let L := fsoAxisDistance R H_U H_S
    0 < L ∧ 0 < sphericalConeShellVolume R H_U ξ₀ ∧ Real.cos ξ₀ < 1 ∧
      (fsoMinDist H_S) ^ 2 < (fsoMaxDist R H_U H_S ξ₀) ^ 2 ∧
      (fsoMaxDist R H_U H_S ξ₀) ^ 2 =
        (R + H_U) ^ 2 + L ^ 2 - 2 * (R + H_U) * L * Real.cos ξ₀ ∧
      (fsoMaxDist R H_U H_S ξ₀) ^ 2 < R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀ := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith
  have hV_pos : 0 < sphericalConeShellVolume R H_U ξ₀ :=
    sphericalConeShellVolume_pos hR.le hHU hξ₀ (by linarith [Real.pi_pos])
  have hcos_lt : Real.cos ξ₀ < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hξ₀
  have h1mcos : 0 < 1 - Real.cos ξ₀ := sub_pos.mpr hcos_lt
  set bw : ℝ := (R + H_U) ^ 2 + L ^ 2 - 2 * (R + H_U) * L * Real.cos ξ₀
  have ha_bw : H_S ^ 2 < bw := by
    have ha_eq : H_S ^ 2 = (R + H_U) ^ 2 + L ^ 2 - 2 * (R + H_U) * L * 1 := by rw [hL_eq]; ring
    have hprod : 0 < 2 * (R + H_U) * L * (1 - Real.cos ξ₀) := by positivity
    dsimp [bw]; linarith
  have hbw_eq : (fsoMaxDist R H_U H_S ξ₀) ^ 2 = bw := by
    rw [fsoMaxDist_def]; exact Real.sq_sqrt (lt_trans (sq_pos_of_pos hHS) ha_bw).le
  have hbw_bt : bw < R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀ := by
    have hdiff : (R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀) - bw =
        H_U * (2 * L * Real.cos ξ₀ - 2 * R - H_U) := by dsimp [bw]; ring
    have hpos : 0 < H_U * (2 * L * Real.cos ξ₀ - 2 * R - H_U) := mul_pos hHU (by linarith)
    linarith
  exact ⟨hL_pos, hV_pos, hcos_lt, by rwa [fsoMinDist_def, hbw_eq], hbw_eq, by rwa [hbw_eq]⟩

private lemma fso_rad_nonneg {L H_S ξ₀ x : ℝ} (hL : 0 < L) (hξ₀ : 0 < ξ₀)
    (hξπ2 : ξ₀ < Real.pi / 2) (hsin : L * Real.sin ξ₀ ≤ H_S) (hx : H_S ^ 2 ≤ x) :
    0 ≤ x - L ^ 2 * Real.sin ξ₀ ^ 2 := by
  have hsin_nn : 0 ≤ Real.sin ξ₀ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hξ₀.le (by linarith [Real.pi_pos])
  have := pow_le_pow_left₀ (mul_nonneg hL.le hsin_nn) hsin 2
  nlinarith

/-- Ordering $R \le \tau_1(x) \le \tau_2(x) \le R + H_{\rm U}$ of the radial integration limits
for all $x \in [H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$ (Lemma 2, Eq. (8)). -/
theorem fsoTau_bounds_of_mem {R H_U H_S ξ₀ x : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hx₁ : H_S ^ 2 ≤ x)
    (hx₂ : x ≤ R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
      2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀) :
    R ≤ fsoTau1 R H_U H_S x ∧
      fsoTau1 R H_U H_S x ≤ fsoTau2 R H_U H_S ξ₀ x ∧
      fsoTau2 R H_U H_S ξ₀ x ≤ R + H_U := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith
  have hcos_lt : Real.cos ξ₀ < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hξ₀
  have hx_nn : 0 ≤ x := le_trans (sq_nonneg H_S) hx₁
  have hrad_nn : 0 ≤ x - L ^ 2 * Real.sin ξ₀ ^ 2 := fso_rad_nonneg hL_pos hξ₀ hξπ2 hsin hx₁
  have hsc : Real.sin ξ₀ ^ 2 + Real.cos ξ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ₀
  have h1 : L - Real.sqrt x ≤ R + H_U := by
    have : H_S ≤ Real.sqrt x := by rw [← Real.sqrt_sq hHS.le]; exact Real.sqrt_le_sqrt hx₁
    linarith
  have h2 : R ≤ L * Real.cos ξ₀ - Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) := by
    have : Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) ≤ L * Real.cos ξ₀ - R := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ L * Real.cos ξ₀ - R)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have h3 : L - Real.sqrt x ≤ L * Real.cos ξ₀ - Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) := by
    set A : ℝ := Real.sqrt x
    set B : ℝ := Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2)
    rcases le_or_gt ((L - R) ^ 2) x with hle_sq | hlt_sq
    · have : L - R ≤ A := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ L - R)]; exact Real.sqrt_le_sqrt hle_sq
      linarith
    · have hAB : 0 < A + B := by
        linarith [Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hHS) hx₁),
          Real.sqrt_nonneg (x - L ^ 2 * Real.sin ξ₀ ^ 2)]
      have hA_lt : A < L - R := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ L - R)]; exact Real.sqrt_lt_sqrt hx_nn hlt_sq
      have hdiff_sq : A ^ 2 - B ^ 2 = L * (1 - Real.cos ξ₀) * (L * (1 + Real.cos ξ₀)) := by
        rw [Real.sq_sqrt hx_nn, Real.sq_sqrt hrad_nn]; linear_combination L ^ 2 * hsc
      have hmul : L * (1 - Real.cos ξ₀) * (A + B) < (A - B) * (A + B) := by
        have := mul_lt_mul_of_pos_left (by linarith : A + B < L * (1 + Real.cos ξ₀))
          (mul_pos hL_pos (sub_pos.mpr hcos_lt))
        linarith
      linarith [lt_of_mul_lt_mul_right hmul hAB.le]
  rw [fsoTau1_def, fsoTau2_def]
  exact ⟨le_max_left _ _, max_le (le_min (by linarith) h2) (le_min h1 h3), min_le_left _ _⟩

private lemma fsoTau_mem_iff_geom {R H_U H_S ξ₀ x y : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hyR : R ≤ y) (hyU : y ≤ R + H_U) :
    (fsoTau1 R H_U H_S x ≤ y ∧ y ≤ fsoTau2 R H_U H_S ξ₀ x) ↔
      ((fsoAxisDistance R H_U H_S - y) ^ 2 ≤ x ∧
        x ≤ y ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
          2 * y * fsoAxisDistance R H_U H_S * Real.cos ξ₀) := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith
  have hsc : Real.sin ξ₀ ^ 2 + Real.cos ξ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ₀
  rw [fsoTau1_def, fsoTau2_def]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : L - Real.sqrt x ≤ y := le_trans (le_max_right _ _) h1
    have h2' : y ≤ L * Real.cos ξ₀ - Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) :=
      le_trans h2 (min_le_right _ _)
    have hx_low : (L - y) ^ 2 ≤ x := by
      have hx_nn : 0 ≤ x := by
        by_contra hlt; rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hlt)] at h1'; linarith
      calc (L - y) ^ 2 ≤ (Real.sqrt x) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = x := Real.sq_sqrt hx_nn
    have hrad : 0 ≤ x - L ^ 2 * Real.sin ξ₀ ^ 2 :=
      fso_rad_nonneg hL_pos hξ₀ hξπ2 hsin
        (le_trans (pow_le_pow_left₀ hHS.le (by linarith) 2) hx_low)
    have hsq2 : x - L ^ 2 * Real.sin ξ₀ ^ 2 ≤ (L * Real.cos ξ₀ - y) ^ 2 := by
      calc x - L ^ 2 * Real.sin ξ₀ ^ 2
          = (Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2)) ^ 2 := (Real.sq_sqrt hrad).symm
        _ ≤ (L * Real.cos ξ₀ - y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    exact ⟨hx_low, by nlinarith⟩
  · rintro ⟨hx_low, hx_high⟩
    refine ⟨max_le hyR ?_, le_min hyU ?_⟩
    · have : L - y ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ L - y)]; exact Real.sqrt_le_sqrt hx_low
      linarith
    · have : Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) ≤ L * Real.cos ξ₀ - y := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ L * Real.cos ξ₀ - y)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith

/-- Strict separation $\tau_1(x) < \tau_2(x)$ on the open interior
$(H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0)$ (Lemma 2, Eq. (8)). -/
theorem fsoTau_strict_lt_of_mem {R H_U H_S ξ₀ x : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hx₁ : H_S ^ 2 < x)
    (hx₂ : x < R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
      2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀) :
    fsoTau1 R H_U H_S x < fsoTau2 R H_U H_S ξ₀ x := by
  obtain ⟨hL_pos, _, hcos_lt, _, _, _⟩ := fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  set L : ℝ := fsoAxisDistance R H_U H_S
  obtain ⟨ht1R, ht12, ht2U⟩ := fsoTau_bounds_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hx₁.le hx₂.le
  refine lt_of_le_of_ne ht12 fun heq ↦ ?_
  set y : ℝ := fsoTau1 R H_U H_S x
  have hrad_nn : 0 ≤ x - L ^ 2 * Real.sin ξ₀ ^ 2 := fso_rad_nonneg hL_pos hξ₀ hξπ2 hsin hx₁.le
  have hsc : Real.sin ξ₀ ^ 2 + Real.cos ξ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ₀
  rcases eq_or_lt_of_le ht1R with hyR | hyR
  · have htau2R : fsoTau2 R H_U H_S ξ₀ x = R := heq.symm.trans hyR.symm
    rw [fsoTau2_def] at htau2R
    have hmin_eq : L * Real.cos ξ₀ - Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) = R := by
      rcases min_cases (R + H_U) (L * Real.cos ξ₀ - Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2)) with
        ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    have hsq_eq : x - L ^ 2 * Real.sin ξ₀ ^ 2 = (L * Real.cos ξ₀ - R) ^ 2 := by
      rw [← Real.sq_sqrt hrad_nn]; congr 1; linarith
    have hx_eq : x = R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀ := by
      linear_combination hsq_eq + L ^ 2 * hsc
    rw [hx_eq] at hx₂; exact lt_irrefl _ hx₂
  · have hyR' : R < L - Real.sqrt x := by
      dsimp [y] at hyR; rw [fsoTau1_def] at hyR
      exact (lt_max_iff.mp hyR).resolve_left (lt_irrefl R)
    have hy_def : y = L - Real.sqrt x := by
      dsimp [y]; rw [fsoTau1_def]; exact max_eq_right_of_lt hyR'
    have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
    have hx_eq : x = (L - y) ^ 2 := by
      have : Real.sqrt x = L - y := by linarith
      rw [← Real.sq_sqrt (le_trans (sq_nonneg _) hx₁.le), this]
    have hy_lt_RU : y < R + H_U := by
      refine lt_of_le_of_ne (le_trans ht12 ht2U) fun hyRU ↦ ?_
      have : x = H_S ^ 2 := by rw [hx_eq, hL_eq, hyRU]; ring
      linarith
    have hy_pos : 0 < y := lt_trans hR hyR
    have h1mcos : 0 < 1 - Real.cos ξ₀ := sub_pos.mpr hcos_lt
    have hrad_lt : x - L ^ 2 * Real.sin ξ₀ ^ 2 < (L * Real.cos ξ₀ - y) ^ 2 := by
      have hid : (L * Real.cos ξ₀ - y) ^ 2 - (x - L ^ 2 * Real.sin ξ₀ ^ 2) =
          2 * y * L * (1 - Real.cos ξ₀) - L ^ 2 * (1 - (Real.sin ξ₀ ^ 2 + Real.cos ξ₀ ^ 2)) := by
        rw [hx_eq]; ring
      have hpos : 0 < 2 * y * L * (1 - Real.cos ξ₀) := by positivity
      rw [← sub_pos, hid, hsc]; linarith
    have hrt_lt : Real.sqrt (x - L ^ 2 * Real.sin ξ₀ ^ 2) < L * Real.cos ξ₀ - y := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ L * Real.cos ξ₀ - y)]
      exact Real.sqrt_lt_sqrt hrad_nn hrad_lt
    have hy_lt : y < fsoTau2 R H_U H_S ξ₀ x := by
      rw [fsoTau2_def]; exact lt_min hy_lt_RU (by linarith)
    linarith [heq, hy_lt]

/-! ### 2. 3D Lebesgue Sublevel Measure and Normalization -/

private lemma ae_prod_Ioc (a₁ b₁ a₂ b₂ : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))),
      p ∈ Ioc a₁ b₁ ×ˢ Ioc a₂ b₂ := by
  simp only [Set.mem_prod]
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact ⟨hx, hy⟩

/-- For a satellite at $S = (0, 0, L)$ ($L = H_{\rm S} + H_{\rm U} + R$) and any
$t \in [H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$, the 3D Lebesgue measure of the sublevel set
$\{x \in \mathcal{V} \mid \mathrm{dist}(x, S)^2 \le t\}$ equals $V \int_{H_{\rm S}^2}^t
f_{d_k^2}^{\mathrm{true}}(u)\,du$ (Lemma 2, Eq. (8), and Appendix II, Eq. (58)). -/
theorem volume_sphericalConeShell_distSq_le {R H_U H_S ξ₀ t : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (ht₁ : (fsoMinDist H_S) ^ 2 ≤ t)
    (ht₂ : t ≤ fsoTrueMaxDistSq R H_U H_S ξ₀) :
    volume {x ∈ sphericalConeShell R H_U ξ₀ |
        dist x (EuclideanSpace.single 2 (fsoAxisDistance R H_U H_S)) ^ 2 ≤ t} =
      ENNReal.ofReal (sphericalConeShellVolume R H_U ξ₀ *
        ∫ u in (fsoMinDist H_S) ^ 2..t, fsoDistSqPDFTrue R H_U H_S ξ₀ u) := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith
  have hcos_pos : 0 < Real.cos ξ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hξπ2⟩
  let h : ℝ → ℝ := fun z ↦ t - (z - L) ^ 2
  have hh_cont : Continuous h := by dsimp [h]; fun_prop
  have hset :
      {x ∈ sphericalConeShell R H_U ξ₀ | dist x (EuclideanSpace.single 2 L) ^ 2 ≤ t} =
        {x : EuclideanSpace ℝ (Fin 3) |
          x ∈ sphericalConeShell R H_U ξ₀ ∧ ‖x‖ ^ 2 - (x 2) ^ 2 ≤ h (x 2)} := by
    ext x; simp only [mem_ofPred_eq, h, and_congr_right_iff]; intro _
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, Real.norm_eq_abs, sq_abs]
    norm_num; constructor <;> intro <;> linarith
  rw [hset, volume_cylindrical_slice hh_cont hR hHU hξ₀ hξπ2]; congr 1
  set T_rz : Set (ℝ × ℝ) :=
    {p | p.1 * Real.cos ξ₀ ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ^ 2 - p.2 ^ 2 ≤ h p.2}
  set S_ur : Set (ℝ × ℝ) :=
    {p | (L - p.2) ^ 2 ≤ p.1 ∧ p.1 ≤ p.2 ^ 2 + L ^ 2 - 2 * p.2 * L * Real.cos ξ₀}
  have hTrz_meas : MeasurableSet T_rz :=
    (measurableSet_le (measurable_fst.mul_const _) measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_fst).inter
        (measurableSet_le ((measurable_fst.pow_const 2).sub (measurable_snd.pow_const 2))
          (hh_cont.measurable.comp measurable_snd)))
  have hSur_meas : MeasurableSet S_ur :=
    (measurableSet_le ((measurable_const.sub measurable_snd).pow_const 2) measurable_fst).inter
      (measurableSet_le measurable_fst (((measurable_snd.pow_const 2).add measurable_const).sub
        (((measurable_const.mul measurable_snd).mul_const L).mul_const (Real.cos ξ₀))))
  let μZ : Measure ℝ := volume.restrict (Ioc 0 (R + H_U))
  let μR : Measure ℝ := volume.restrict (Ioc R (R + H_U))
  let μU : Measure ℝ := volume.restrict (Ioc ((fsoMinDist H_S) ^ 2) t)
  have hint_zr : Integrable (Function.uncurry fun z r : ℝ ↦ T_rz.indicator (fun p ↦ 2 * p.1) (r, z))
      (μZ.prod μR) := by
    refine Integrable.mono' (integrable_const (2 * (R + H_U)))
      (((continuous_const.mul continuous_snd).aestronglyMeasurable).indicator
        ((measurable_snd.prodMk measurable_fst) hTrz_meas)) ?_
    filter_upwards [ae_prod_Ioc 0 (R + H_U) R (R + H_U)] with q hq
    dsimp only [Function.uncurry]
    by_cases hqT : (q.2, q.1) ∈ T_rz
    · rw [indicator_of_mem hqT, Real.norm_of_nonneg (by linarith [hR, hq.2.1])]; linarith [hq.2.2]
    · rw [indicator_of_notMem hqT, norm_zero]; linarith
  have hint_ru :
      Integrable (Function.uncurry fun r u : ℝ ↦ S_ur.indicator (fun p ↦ p.2 / L) (u, r))
        (μR.prod μU) := by
    refine Integrable.mono' (integrable_const ((R + H_U) / L))
      (((continuous_fst.div_const L).aestronglyMeasurable).indicator
        ((measurable_snd.prodMk measurable_fst) hSur_meas)) ?_
    filter_upwards [ae_prod_Ioc R (R + H_U) ((fsoMinDist H_S) ^ 2) t] with q hq
    dsimp only [Function.uncurry]
    by_cases hqS : (q.2, q.1) ∈ S_ur
    · rw [indicator_of_mem hqS, Real.norm_of_nonneg (div_nonneg (by linarith [hR,
      hq.1.1]) hL_pos.le)]
      exact div_le_div_of_nonneg_right hq.1.2 hL_pos.le
    · rw [indicator_of_notMem hqS, norm_zero]; exact div_nonneg (by positivity) hL_pos.le
  have h1 :
      (∫ z in Ioc 0 (R + H_U),
        max 0 (min (min ((R + H_U) ^ 2 - z ^ 2) (z ^ 2 * Real.tan ξ₀ ^ 2)) (h z) -
          max 0 (R ^ 2 - z ^ 2))) =
      ∫ r in Ioc R (R + H_U), ∫ z in Ioc 0 (R + H_U),
        T_rz.indicator (fun p ↦ 2 * p.1) (r, z) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun z hz ↦ fso_slice_to_radial h hR hcos_pos hz)]
    exact MeasureTheory.integral_integral_swap hint_zr
  have h2 :
      (∫ r in Ioc R (R + H_U), ∫ z in Ioc 0 (R + H_U),
        T_rz.indicator (fun p ↦ 2 * p.1) (r, z)) =
      ∫ u in Ioc ((fsoMinDist H_S) ^ 2) t, ∫ r in Ioc R (R + H_U),
        S_ur.indicator (fun p ↦ p.2 / L) (u, r) := by
    rw [setIntegral_congr_fun measurableSet_Ioc
      (fun r hr ↦ fso_radial_slice_to_distSq hR hHS hcos_pos hr)]
    exact MeasureTheory.integral_integral_swap hint_ru
  have h3 : ∀ u ∈ Ioc ((fsoMinDist H_S) ^ 2) t,
      (∫ r in Ioc R (R + H_U), S_ur.indicator (fun p ↦ p.2 / L) (u, r)) =
        ((fsoTau2 R H_U H_S ξ₀ u) ^ 2 - (fsoTau1 R H_U H_S u) ^ 2) / (2 * L) := by
    intro u hu
    rw [fsoMinDist_def] at hu; rw [fsoTrueMaxDistSq_def] at ht₂
    obtain ⟨ht1R, ht12, ht2U⟩ :=
      fsoTau_bounds_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hu.1.le (le_trans hu.2 ht₂)
    have hinner :
        (∫ r in Ioc R (R + H_U), S_ur.indicator (fun p ↦ p.2 / L) (u, r)) =
          ∫ r in Ioc R (R + H_U),
            ({r | fsoTau1 R H_U H_S u ≤ r ∧ r ≤ fsoTau2 R H_U H_S ξ₀ u}).indicator
              (fun r ↦ r / L) r := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hiff := fsoTau_mem_iff_geom (x := u) (y := r) hR hHU hHS hξ₀ hξπ2 hcos hsin hr.1.le hr.2
      by_cases hS : (u, r) ∈ S_ur
      · rw [indicator_of_mem hS, indicator_of_mem (s := {r | _ ≤ r ∧ r ≤ _}) (hiff.mpr hS)]
      · rw [indicator_of_notMem hS,
          indicator_of_notMem (s := {r | _ ≤ r ∧ r ≤ _}) (fun htau ↦ hS (hiff.mp htau))]
    rw [hinner, integral_restrict_Ioc_indicator _ ht12 ht1R ht2U,
      intervalIntegral.integral_div, integral_id]; ring
  rw [h1, h2, setIntegral_congr_fun measurableSet_Ioc h3,
    ← intervalIntegral.integral_of_le ht₁, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hV_ne : sphericalConeShellVolume R H_U ξ₀ ≠ 0 :=
    (sphericalConeShellVolume_pos hR.le hHU hξ₀ (by linarith [Real.pi_pos])).ne'
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le ht₁] at hu; rw [fsoDistSqPDFTrue_of_mem hu.1 (le_trans hu.2 ht₂)]
  change Real.pi * (((fsoTau2 R H_U H_S ξ₀ u) ^ 2 - (fsoTau1 R H_U H_S u) ^ 2) / (2 * L)) =
    sphericalConeShellVolume R H_U ξ₀ *
      (Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * L) *
        ((fsoTau2 R H_U H_S ξ₀ u) ^ 2 - (fsoTau1 R H_U H_S u) ^ 2))
  field_simp

private lemma fsoDistSqPDFTrue_nonneg_of_mem {R H_U H_S ξ₀ u : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hu₁ : (fsoMinDist H_S) ^ 2 ≤ u) (hu₂ : u ≤ fsoTrueMaxDistSq R H_U H_S ξ₀) :
    0 ≤ fsoDistSqPDFTrue R H_U H_S ξ₀ u := by
  obtain ⟨hL_pos, hV_pos, _, _, _, _⟩ := fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  rw [fsoDistSqPDFTrue_of_mem hu₁ hu₂]
  rw [fsoMinDist_def] at hu₁; rw [fsoTrueMaxDistSq_def] at hu₂
  obtain ⟨ht1R, ht12, _⟩ := fsoTau_bounds_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hu₁ hu₂
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_pow_left₀ (le_trans hR.le ht1R) ht12 2))

/-- Normalization of the S-CH squared-distance density $\frac{\pi}{2VL}[\tau_2^2(x) - \tau_1^2(x)]$
over its true geometric support $[H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$ when
$R + H_{\rm U} \le L\cos\xi_0$ and $L\sin\xi_0 \le H_{\rm S}$
(Lemma 2, Eq. (8), and Appendix II, Eqs. (55)–(58)). -/
theorem integral_fsoDistSqPDF_eq_one {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S) :
    (∫ x in (H_S ^ 2)..(R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
        2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀),
      Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
        ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)) = 1 := by
  obtain ⟨_, hV_pos, _, hd_lt, _, hbw_bt⟩ := fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  set a : ℝ := (fsoMinDist H_S) ^ 2
  set b : ℝ := fsoTrueMaxDistSq R H_U H_S ξ₀
  have hab : a ≤ b := by dsimp [a, b]; rw [fsoTrueMaxDistSq_def]; linarith
  have hset :
      {x ∈ sphericalConeShell R H_U ξ₀ |
          dist x (EuclideanSpace.single 2 (fsoAxisDistance R H_U H_S)) ^ 2 ≤ b} =
        sphericalConeShell R H_U ξ₀ := by
    ext x; simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    exact fun hx ↦ (fsoDistSq_mem_Icc_of_mem_shell hR hHU hHS hcos hx).2
  have hvol := volume_sphericalConeShell_distSq_le hR hHU hHS hξ₀ hξπ2 hcos hsin hab le_rfl
  rw [hset, volume_sphericalConeShell hR hHU hξ₀ hξπ2] at hvol
  have hint_nn : 0 ≤ ∫ u in a..b, fsoDistSqPDFTrue R H_U H_S ξ₀ u :=
    intervalIntegral.integral_nonneg hab fun u hu ↦
      fsoDistSqPDFTrue_nonneg_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hu.1 hu.2
  have hreal := congr_arg ENNReal.toReal hvol
  rw [ENNReal.toReal_ofReal hV_pos.le,
    ENNReal.toReal_ofReal (mul_nonneg hV_pos.le hint_nn)] at hreal
  rw [← mul_left_cancel₀ hV_pos.ne' (by linarith :
      sphericalConeShellVolume R H_U ξ₀ * (∫ u in a..b, fsoDistSqPDFTrue R H_U H_S ξ₀ u) =
        sphericalConeShellVolume R H_U ξ₀ * 1)]
  have hcongr :
      (∫ x in a..b,
        Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
          ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)) =
        ∫ u in a..b, fsoDistSqPDFTrue R H_U H_S ξ₀ u :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hab] at hu; exact (fsoDistSqPDFTrue_of_mem hu.1 hu.2).symm
  simpa only [a, b, fsoMinDist_def, fsoTrueMaxDistSq_def] using hcongr

/-- Because $d_{\max}^2 = (R+H_{\rm U})^2 + L^2 - 2(R+H_{\rm U})L\cos\xi_0 < R^2 + L^2 -
2RL\cos\xi_0$ when $R + H_{\rm U} \le L\cos\xi_0$, integrating `fsoDistSqPDF` over the written
interval $[d_{\min}^2, d_{\max}^2]$ captures strictly less than unit probability mass
(Appendix II, Eq. (52)). -/
theorem integral_fsoDistSqPDF_written_lt_one {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S) :
    (∫ x in (fsoMinDist H_S) ^ 2..(fsoMaxDist R H_U H_S ξ₀) ^ 2,
      fsoDistSqPDF R H_U H_S ξ₀ x) < 1 := by
  obtain ⟨hL_pos, hV_pos, _, hd_lt, _, hbw_bt⟩ := fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  set L := fsoAxisDistance R H_U H_S; set V := sphericalConeShellVolume R H_U ξ₀
  set a := H_S ^ 2; set bw := (fsoMaxDist R H_U H_S ξ₀) ^ 2
  set bt := R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀
  have ha_bw : a < bw := by simpa [a, bw, fsoMinDist_def] using hd_lt
  let g : ℝ → ℝ := fun x ↦
    Real.pi / (2 * V * L) * ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; simp only [fsoTau1_def, fsoTau2_def]; fun_prop
  have h_eq_g :
      (∫ x in (fsoMinDist H_S) ^ 2..(fsoMaxDist R H_U H_S ξ₀) ^ 2,
        fsoDistSqPDF R H_U H_S ξ₀ x) = ∫ x in a..bw, g x := by
    rw [fsoMinDist_def]
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le ha_bw.le] at hx
      exact fsoDistSqPDF_of_mem (by rw [fsoMinDist_def]; exact hx.1) hx.2
  have h_add := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) a bw) (hg_cont.intervalIntegrable (μ := volume) bw bt)
  have h_tail_pos : 0 < ∫ x in bw..bt, g x := by
    refine intervalIntegral.integral_pos hbw_bt hg_cont.continuousOn (fun x hx ↦ ?_) ?_
    · obtain ⟨ht1R, ht12, _⟩ :=
        fsoTau_bounds_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin (le_trans ha_bw.le hx.1.le) hx.2
      exact mul_nonneg (by positivity)
        (sub_nonneg.mpr (pow_le_pow_left₀ (le_trans hR.le ht1R) ht12 2))
    · refine ⟨(bw + bt) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hxm_lo : H_S ^ 2 < (bw + bt) / 2 := by dsimp [a] at ha_bw; linarith
      have hxm_hi : (bw + bt) / 2 < bt := by linarith
      obtain ⟨ht1R, _, _⟩ :=
        fsoTau_bounds_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hxm_lo.le hxm_hi.le
      exact mul_pos (by positivity) (sub_pos.mpr (pow_lt_pow_left₀
        (fsoTau_strict_lt_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hxm_lo hxm_hi)
        (le_trans hR.le ht1R) (by decide : 2 ≠ 0)))
  linarith [integral_fsoDistSqPDF_eq_one hR hHU hHS hξ₀ hξπ2 hcos hsin]

/-! ### 3. Uniform S-CH Squared-Distance CDF and Pushforward Law (Appendix II, Eq. (58)) -/

/-- For a cluster head $X$ uniformly distributed in $\mathcal{V}$, the CDF of the squared S-CH
distance $d_k^2 = \mathrm{dist}(X, S)^2$ on $[H_{\rm S}^2, d_{\max,\mathrm{true}}^2]$ equals the
integral of `fsoDistSqPDFTrue` (Appendix II, Eq. (58)). -/
theorem uniform_sphericalConeShell_distSq_cdf {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → EuclideanSpace ℝ (Fin 3)}
    {R H_U H_S ξ₀ t : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hX : ProbabilityTheory.HasLaw X
      ((volume (sphericalConeShell R H_U ξ₀))⁻¹ •
        volume.restrict (sphericalConeShell R H_U ξ₀)) P)
    (ht₁ : (fsoMinDist H_S) ^ 2 ≤ t) (ht₂ : t ≤ fsoTrueMaxDistSq R H_U H_S ξ₀) :
    P.real {ω | dist (X ω) (EuclideanSpace.single 2 (fsoAxisDistance R H_U H_S)) ^ 2 ≤ t} =
      ∫ u in (fsoMinDist H_S) ^ 2..t, fsoDistSqPDFTrue R H_U H_S ξ₀ u := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hV_pos := sphericalConeShellVolume_pos hR.le hHU hξ₀ (by linarith [Real.pi_pos])
  have hE_meas : MeasurableSet
      {x : EuclideanSpace ℝ (Fin 3) | dist x (EuclideanSpace.single 2 L) ^ 2 ≤ t} :=
    measurableSet_le (((continuous_id.dist continuous_const).pow 2).measurable) measurable_const
  have hinter :
      {x : EuclideanSpace ℝ (Fin 3) | dist x (EuclideanSpace.single 2 L) ^ 2 ≤ t} ∩
          sphericalConeShell R H_U ξ₀ =
        {x ∈ sphericalConeShell R H_U ξ₀ | dist x (EuclideanSpace.single 2 L) ^ 2 ≤ t} := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, and_comm]
  have hint_nn : 0 ≤ ∫ u in (fsoMinDist H_S) ^ 2..t, fsoDistSqPDFTrue R H_U H_S ξ₀ u :=
    intervalIntegral.integral_nonneg ht₁ fun u hu ↦
      fsoDistSqPDFTrue_nonneg_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hu.1 (le_trans hu.2 ht₂)
  rw [Measure.real_def, show {ω | dist (X ω) (EuclideanSpace.single 2 L) ^ 2 ≤ t} =
      X ⁻¹' {x | dist x (EuclideanSpace.single 2 L) ^ 2 ≤ t} from rfl,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable hE_meas, hX.map_eq, smul_apply, smul_eq_mul,
    Measure.restrict_apply hE_meas, hinter, volume_sphericalConeShell hR hHU hξ₀ hξπ2,
    volume_sphericalConeShell_distSq_le hR hHU hHS hξ₀ hξπ2 hcos hsin ht₁ ht₂,
    ENNReal.ofReal_mul hV_pos.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hV_pos).ne' ENNReal.ofReal_ne_top, one_mul,
    ENNReal.toReal_ofReal hint_nn]

/-- Pushforward law of the squared S-CH distance $d_k^2 = \mathrm{dist}(X, S)^2$ for a cluster
head $X$ uniformly distributed in $\mathcal{V}$, expressed as a density measure with respect to
Lebesgue measure restricted to $(H_{\rm S}^2, d_{\max,\mathrm{true}}^2)$ (Lemma 2, Eq. (8), and
Appendix II, Eq. (58)). -/
theorem hasLaw_distSq_uniform_sphericalConeShell {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → EuclideanSpace ℝ (Fin 3)} {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hX : ProbabilityTheory.HasLaw X
      ((volume (sphericalConeShell R H_U ξ₀))⁻¹ •
        volume.restrict (sphericalConeShell R H_U ξ₀)) P) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ dist (X ω) (EuclideanSpace.single 2 (fsoAxisDistance R H_U H_S)) ^ 2)
      ((volume.restrict (Ioo ((fsoMinDist H_S) ^ 2) (fsoTrueMaxDistSq R H_U H_S ξ₀))).withDensity
        (fun u ↦ ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ u))) P := by
  set L := fsoAxisDistance R H_U H_S; set V := sphericalConeShellVolume R H_U ξ₀
  set S := sphericalConeShell R H_U ξ₀; set a := (fsoMinDist H_S) ^ 2
  set b := fsoTrueMaxDistSq R H_U H_S ξ₀; set ρ := fsoDistSqPDFTrue R H_U H_S ξ₀
  set dSq : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ dist x (EuclideanSpace.single 2 L) ^ 2
  set μ : Measure ℝ := (volume.restrict (Ioo a b)).withDensity (fun u ↦ ENNReal.ofReal (ρ u))
  obtain ⟨_, hV_pos, _, hd_lt, _, hbw_bt⟩ := fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  have hab : a < b := by dsimp [a, b]; rw [fsoTrueMaxDistSq_def]; linarith
  have hvolS : volume S = ENNReal.ofReal V := volume_sphericalConeShell hR hHU hξ₀ hξπ2
  have hvolS_ne0 : volume S ≠ 0 := hvolS ▸ (ENNReal.ofReal_pos.mpr hV_pos).ne'
  have hvolS_ne_top : volume S ≠ ⊤ := hvolS ▸ ENNReal.ofReal_ne_top
  have hdSq_meas : Measurable dSq := ((continuous_id.dist continuous_const).pow 2).measurable
  have hcomp_meas : AEMeasurable (fun ω ↦ dSq (X ω)) P :=
    hdSq_meas.comp_aemeasurable hX.aemeasurable
  refine ⟨hcomp_meas, ?_⟩
  let g : ℝ → ℝ := fun u ↦
    Real.pi / (2 * V * L) * ((fsoTau2 R H_U H_S ξ₀ u) ^ 2 - (fsoTau1 R H_U H_S u) ^ 2)
  have hg_cont : Continuous g := by dsimp [g]; simp only [fsoTau1_def, fsoTau2_def]; fun_prop
  have hρ_int : ∀ t : ℝ, a ≤ t → t ≤ b →
      (∫⁻ u in Ioo a b ∩ Iic t, ENNReal.ofReal (ρ u)) = ENNReal.ofReal (∫ u in a..t, ρ u) := by
    intro t ht₁ ht₂
    have hae_set : (Ioo a b ∩ Iic t : Set ℝ) =ᵐ[volume] Ioc a t := by
      refine ae_iff.mpr (measure_mono_null (t := {b}) ?_ Real.volume_singleton)
      intro u hu
      simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_Iic, mem_Ioc] at hu
      by_contra hne
      exact hu ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩,
        fun ⟨h1, h3⟩ ↦ ⟨⟨h1, lt_of_le_of_ne (le_trans h3 ht₂) hne⟩, h3⟩⟩
    rw [setLIntegral_congr hae_set, ← ofReal_integral_eq_lintegral_ofReal
      (hg_cont.integrableOn_Ioc.congr_fun
        (fun u hu ↦ (fsoDistSqPDFTrue_of_mem hu.1.le (le_trans hu.2 ht₂)).symm) measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact fsoDistSqPDFTrue_nonneg_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hu.1.le
            (le_trans hu.2 ht₂)),
      ← intervalIntegral.integral_of_le ht₁]
  have htot : (∫ u in a..b, ρ u) = 1 := by
    have hcongr : (∫ u in a..b, ρ u) = ∫ u in a..b, g u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hab.le] at hu; exact fsoDistSqPDFTrue_of_mem hu.1 hu.2
    rw [hcongr]
    simpa only [a, b, fsoMinDist_def, fsoTrueMaxDistSq_def] using
      integral_fsoDistSqPDF_eq_one hR hHU hHS hξ₀ hξπ2 hcos hsin
  have hfin_ν : IsFiniteMeasure (Measure.map (fun ω ↦ dSq (X ω)) P) := ⟨by
    rw [Measure.map_apply_of_aemeasurable hcomp_meas MeasurableSet.univ, preimage_univ,
      ← preimage_univ (f := X),
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, hX.map_eq,
      smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.inv_mul_cancel hvolS_ne0 hvolS_ne_top]
    exact ENNReal.one_lt_top⟩
  have hfin_μ : IsFiniteMeasure μ := ⟨by
    have hsub : Ioo a b ∩ Iic b = Ioo a b := inter_eq_left.mpr fun _ hu ↦ hu.2.le
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← hsub,
      hρ_int b hab.le le_rfl, htot, ENNReal.ofReal_one]
    exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic (Measure.map (fun ω ↦ dSq (X ω)) P) μ fun t ↦ ?_
  have hν_t :
      (Measure.map (fun ω ↦ dSq (X ω)) P) (Iic t) =
        (volume S)⁻¹ * volume ((dSq ⁻¹' Iic t) ∩ S) := by
    rw [Measure.map_apply_of_aemeasurable hcomp_meas measurableSet_Iic]
    change P (X ⁻¹' (dSq ⁻¹' Iic t)) = _
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable (hdSq_meas measurableSet_Iic),
      hX.map_eq, smul_apply, smul_eq_mul, Measure.restrict_apply (hdSq_meas measurableSet_Iic)]
  rw [hν_t, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm (Iic t) (Ioo a b)]
  rcases lt_or_ge t a with hta | hat
  · have hleft : (dSq ⁻¹' Iic t) ∩ S = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨hxt, hxS⟩; linarith [(fsoDistSq_mem_Icc_of_mem_shell hR hHU hHS hcos hxS).1]
    have hright : Ioo a b ∩ Iic t = ∅ := by
      ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, _⟩, h2⟩; linarith
    rw [hleft, hright, measure_empty, mul_zero, setLIntegral_empty]
  · rcases le_or_gt t b with htb | hbt
    · have hinter : (dSq ⁻¹' Iic t) ∩ S = {x ∈ S | dSq x ≤ t} := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_ofPred_eq, and_comm]
      rw [hinter, hvolS, volume_sphericalConeShell_distSq_le hR hHU hHS hξ₀ hξπ2 hcos hsin hat htb,
        ENNReal.ofReal_mul hV_pos.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hV_pos).ne' ENNReal.ofReal_ne_top, one_mul,
        hρ_int t hat htb]
    · have hleft : (dSq ⁻¹' Iic t) ∩ S = S := inter_eq_right.mpr fun x hxS ↦
        le_trans (fsoDistSq_mem_Icc_of_mem_shell hR hHU hHS hcos hxS).2 hbt.le
      have hright : Ioo a b ∩ Iic t = Ioo a b ∩ Iic b := by
        ext u; simp only [mem_inter_iff, mem_Ioo, mem_Iic]
        exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨⟨h1, h2⟩, h2.le⟩, fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨⟨h1, h2⟩, by linarith⟩⟩
      rw [hleft, hright, ENNReal.inv_mul_cancel hvolS_ne0 hvolS_ne_top,
        hρ_int b hab.le le_rfl, htot, ENNReal.ofReal_one]

end Papers.arxiv_2010_12875
