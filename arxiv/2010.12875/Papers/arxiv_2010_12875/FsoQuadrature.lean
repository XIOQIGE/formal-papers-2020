module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Tian, Gaofeng Pan, Mustafa A. Kishk,
   and Mohamed-Slim Alouini, "Stochastic Analysis of Cooperative Satellite-UAV Communications",
   arXiv:2010.12875 (v2), https://arxiv.org/abs/2010.12875. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_12875.Defs
public import Papers.arxiv_2010_12875.FsoMeijerG
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density

/-!
# Unconditional FSO SNR CDF and Chebyshev–Gauss Quadrature (Sections II-A & III-A)

Formalizes the affine integral transformation, polynomial exactness of Chebyshev–Gauss
quadrature, quadrature approximation formulas, and unconditional FSO SNR CDF and coverage
probability identities (Theorem 1, Eqs. (9)–(11), and Section III-A, Eq. (17)) in
`arXiv:2010.12875v2`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `fsoSnrCDFExact_eq_chebyshev_integral`, `fsoSnrCDFWritten_eq_chebyshev_integral`: affine
  transformation onto $[-1, 1]$ over both the true and written squared-distance supports
  (Theorem 1 proof, Eq. (11)).
* `chebyshevQuadrature_eq_sumZeroes`, `chebyshevQuadrature_exact_poly`: connection to Mathlib's
  `Polynomial.Chebyshev.sumZeroes` and exactness of `chebyshevQuadrature` on polynomials of
  degree $< 2M$ via `Polynomial.Chebyshev.integral_eq_sumZeroes` (Theorem 1, Eq. (9)).
* `fsoSnrCDFApprox_eq_chebyshevQuadrature`, `fsoCovProbApprox_eq_one_sub`: Chebyshev–Gauss
  quadrature representations of `fsoSnrCDFApprox` and `fsoCovProbApprox` (Theorem 1, Eq. (9),
  and Section III-A, Eq. (17)).
* `fsoSnr_prob_le_eq_fsoSnrCDFExact`, `fsoCovProb_prob_gt_eq_fsoCovProbExact`: probabilistic
  unconditional FSO SNR CDF and coverage probability identities integrating the conditional
  Meijer-$G$ CDF against the squared S-CH distance density (Theorem 1 proof, Eq. (10), and
  Section III-A, Eq. (17)).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section II-A Theorem 1, `\label{cdfgammak}`,
  Eqs. (9)–(11), and Section III-A `\label{pcop}`, Eq. (17)).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Nat Polynomial Real Topology

namespace Papers.arxiv_2010_12875

/-! ### 1. Affine Integral Transformation and Chebyshev–Gauss Quadrature Exactness -/

private def fsoChebyshevTransformedIntegral
    (a b R H_U H_S ξ₀ Ξ ω α β x : ℝ) : ℝ :=
  let b1 := chebyshevHalfWidth a b
  let b2 := chebyshevMidpoint a b
  (Real.pi * b1 * ω ^ 2 /
    (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
      Real.Gamma α * Real.Gamma β)) *
    ∫ t in (-1 : ℝ)..1,
      ((fsoTau2 R H_U H_S ξ₀ (b1 * t + b2)) ^ 2 -
        (fsoTau1 R H_U H_S (b1 * t + b2)) ^ 2) *
        fsoMeijerG3124 ω α β (Ξ * (b1 * t + b2) * Real.sqrt x)

private lemma fsoSnrCDF_chebyshev_of_pdf_eq {a b R H_U H_S ξ₀ Ξ ω α β x : ℝ} (hab : a < b)
    {pdf : ℝ → ℝ}
    (hpdf : ∀ y ∈ Icc a b, pdf y =
      Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
        ((fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2)) :
    (∫ y in a..b, fsoCondSnrCDF Ξ ω α β y x * pdf y) =
      fsoChebyshevTransformedIntegral a b R H_U H_S ξ₀ Ξ ω α β x := by
  dsimp only [fsoChebyshevTransformedIntegral]
  set b1 : ℝ := chebyshevHalfWidth a b
  set b2 : ℝ := chebyshevMidpoint a b
  have hb1 : b1 ≠ 0 := by dsimp [b1]; rw [chebyshevHalfWidth_def]; linarith
  have ha_eq : b1 * (-1) + b2 = a := by
    dsimp [b1, b2]; rw [chebyshevHalfWidth_def, chebyshevMidpoint_def]; ring
  have hb_eq : b1 * 1 + b2 = b := by
    dsimp [b1, b2]; rw [chebyshevHalfWidth_def, chebyshevMidpoint_def]; ring
  let g : ℝ → ℝ := fun y ↦
    ((fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2) *
      fsoMeijerG3124 ω α β (Ξ * y * Real.sqrt x)
  have hsub : (∫ t in (-1 : ℝ)..1, g (b1 * t + b2)) = b1⁻¹ * ∫ y in a..b, g y := by
    rw [intervalIntegral.integral_comp_mul_add g hb1 b2, ha_eq, hb_eq, smul_eq_mul]
  have hcongr :
      (∫ y in a..b, fsoCondSnrCDF Ξ ω α β y x * pdf y) =
        (Real.pi * ω ^ 2 /
          (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
            Real.Gamma α * Real.Gamma β)) * ∫ y in a..b, g y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hab.le] at hy
    rw [hpdf y hy, fsoCondSnrCDF_def]
    dsimp [g]
    ring
  rw [hcongr, hsub, ← mul_assoc]
  refine congr_arg (· * ∫ y in a..b, g y) ?_
  field_simp

/-- Affine change of variables $y = b_1 t + b_2$ mapping $[-1, 1]$ onto the true geometric
support $[H_{\rm S}^2, R^2 + L^2 - 2RL\cos\xi_0]$ in `fsoSnrCDFExact` (repaired Theorem 1,
Eq. (11)). -/
theorem fsoSnrCDFExact_eq_chebyshev_integral
    {R H_U H_S ξ₀ Ξ ω α β x : ℝ}
    (hd : (fsoMinDist H_S) ^ 2 < fsoTrueMaxDistSq R H_U H_S ξ₀) :
    let dMinSq := (fsoMinDist H_S) ^ 2
    let dMaxSq := fsoTrueMaxDistSq R H_U H_S ξ₀
    let b1 := chebyshevHalfWidth dMinSq dMaxSq
    let b2 := chebyshevMidpoint dMinSq dMaxSq
    fsoSnrCDFExact R H_U H_S ξ₀ Ξ ω α β x =
      (Real.pi * b1 * ω ^ 2 /
        (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
          Real.Gamma α * Real.Gamma β)) *
        ∫ t in (-1 : ℝ)..1,
          ((fsoTau2 R H_U H_S ξ₀ (b1 * t + b2)) ^ 2 -
            (fsoTau1 R H_U H_S (b1 * t + b2)) ^ 2) *
            fsoMeijerG3124 ω α β (Ξ * (b1 * t + b2) * Real.sqrt x) := by
  dsimp only
  rw [fsoSnrCDFExact_def]
  exact fsoSnrCDF_chebyshev_of_pdf_eq hd fun _ hy ↦ fsoDistSqPDFTrue_of_mem hy.1 hy.2

/-- Affine change of variables $y = b_1 t + b_2$ mapping $[-1, 1]$ onto the written outer-rim
support $[d_{\min}^2, d_{\max}^2]$ in `fsoSnrCDFWritten` (Theorem 1 proof, Eq. (11)). -/
theorem fsoSnrCDFWritten_eq_chebyshev_integral
    {R H_U H_S ξ₀ Ξ ω α β x : ℝ}
    (hd : (fsoMinDist H_S) ^ 2 < (fsoMaxDist R H_U H_S ξ₀) ^ 2) :
    let dMinSq := (fsoMinDist H_S) ^ 2
    let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
    let b1 := chebyshevHalfWidth dMinSq dMaxSq
    let b2 := chebyshevMidpoint dMinSq dMaxSq
    fsoSnrCDFWritten R H_U H_S ξ₀ Ξ ω α β x =
      (Real.pi * b1 * ω ^ 2 /
        (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
          Real.Gamma α * Real.Gamma β)) *
        ∫ t in (-1 : ℝ)..1,
          ((fsoTau2 R H_U H_S ξ₀ (b1 * t + b2)) ^ 2 -
            (fsoTau1 R H_U H_S (b1 * t + b2)) ^ 2) *
            fsoMeijerG3124 ω α β (Ξ * (b1 * t + b2) * Real.sqrt x) := by
  dsimp only
  rw [fsoSnrCDFWritten_def]
  exact fsoSnrCDF_chebyshev_of_pdf_eq hd fun _ hy ↦ fsoDistSqPDF_of_mem hy.1 hy.2

/-- Connection between `chebyshevQuadrature M (-1) 1` with weight $(1 - t^2)^{-1/2}$ and
Mathlib's `Polynomial.Chebyshev.sumZeroes M P` for polynomials $P$ of degree $< 2M$
(Theorem 1, Eq. (9)). -/
theorem chebyshevQuadrature_eq_sumZeroes {M : ℕ} (hM : M ≠ 0) {P : ℝ[X]}
    (hP : P.degree < 2 * M) :
    chebyshevQuadrature M (-1) 1 (fun t ↦ P.eval t / Real.sqrt (1 - t ^ 2)) =
      Polynomial.Chebyshev.sumZeroes M P := by
  rw [Polynomial.chebyshevT_sumZeroes_eq hM hP, chebyshevQuadrature_def,
    chebyshevHalfWidth_def, chebyshevMidpoint_def]
  rw [show ((1 : ℝ) - (-1 : ℝ)) / 2 = 1 by norm_num,
    show ((1 : ℝ) + (-1 : ℝ)) / 2 = 0 by norm_num, mul_one, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hj_lt : (j : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  set θ : ℝ := (2 * (j : ℝ) + 1) / (2 * (M : ℝ)) * Real.pi
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one (by positivity)).mpr (by linarith))
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hnode_eq : chebyshevNode M j.val = Polynomial.chebyshevTZero M j := by
    rw [chebyshevNode_def, Polynomial.chebyshevTZero_def]
  have hsqrt_ne : Real.sqrt (1 - (chebyshevNode M j.val) ^ 2) ≠ 0 := by
    rw [chebyshevNode_def, show 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 by
      linarith [Real.sin_sq_add_cos_sq θ], Real.sqrt_sq hsin_pos.le]
    exact hsin_pos.ne'
  rw [one_mul, add_zero, mul_div_cancel₀ _ hsqrt_ne, hnode_eq]

/-- Exactness of $M$-point Chebyshev–Gauss quadrature `chebyshevQuadrature M (-1) 1` for
integrals against `Polynomial.Chebyshev.measureT` on all polynomials of degree $< 2M$
(Theorem 1, Eq. (9)). -/
theorem chebyshevQuadrature_exact_poly {M : ℕ} (hM : M ≠ 0) {P : ℝ[X]}
    (hP : P.degree < 2 * M) :
    chebyshevQuadrature M (-1) 1 (fun t ↦ P.eval t / Real.sqrt (1 - t ^ 2)) =
      ∫ x, P.eval x ∂Polynomial.Chebyshev.measureT := by
  rw [chebyshevQuadrature_eq_sumZeroes hM hP, Polynomial.Chebyshev.integral_eq_sumZeroes hM hP]

/-- Expresses the $M_f$-node Chebyshev–Gauss quadrature FSO SNR CDF in terms of
`chebyshevQuadrature` on $[d_{\min}^2, d_{\max}^2]$ (Theorem 1, Eq. (9)). -/
theorem fsoSnrCDFApprox_eq_chebyshevQuadrature
    (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β x : ℝ) :
    fsoSnrCDFApprox M_f R H_U H_S ξ₀ Ξ ω α β x =
      chebyshevQuadrature M_f ((fsoMinDist H_S) ^ 2) ((fsoMaxDist R H_U H_S ξ₀) ^ 2)
        (fun y ↦
          (Real.pi * ω ^ 2 /
            (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
              Real.Gamma α * Real.Gamma β)) *
            ((fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2) *
            fsoMeijerG3124 ω α β (Ξ * y * Real.sqrt x)) := by
  rw [fsoSnrCDFApprox_def, chebyshevQuadrature_def]
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Expresses the $M_f$-node Chebyshev–Gauss quadrature FSO coverage probability in terms of
`chebyshevQuadrature` on $[d_{\min}^2, d_{\max}^2]$ using the exact $G_{2,4}^{3,1}$ function
(Section III-A, Eq. (17)). -/
theorem fsoCovProbApprox_eq_one_sub
    (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) :
    fsoCovProbApprox M_f R H_U H_S ξ₀ Ξ ω α β γ_th =
      1 - chebyshevQuadrature M_f ((fsoMinDist H_S) ^ 2) ((fsoMaxDist R H_U H_S ξ₀) ^ 2)
        (fun y ↦
          (Real.pi * ω ^ 2 /
            (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
              Real.Gamma α * Real.Gamma β)) *
            ((fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2) *
            fsoMeijerG3124 ω α β (Ξ * y * Real.sqrt γ_th)) := by
  rw [fsoCovProbApprox_def, fsoSnrCDFApprox_eq_chebyshevQuadrature]

/-! ### 2. Unconditional FSO SNR CDF and Coverage Probability (Theorem 1 Eq. (10), Eq. (17)) -/

private lemma fso_geom_support_for_quad {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (_hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀) :
    0 < fsoAxisDistance R H_U H_S ∧
      0 < sphericalConeShellVolume R H_U ξ₀ ∧
      (fsoMinDist H_S) ^ 2 < fsoTrueMaxDistSq R H_U H_S ξ₀ := by
  set L : ℝ := fsoAxisDistance R H_U H_S
  have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
  have hL_pos : 0 < L := by linarith
  have hcos_lt : Real.cos ξ₀ < 1 := by
    simpa [Real.cos_zero] using
      Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hξ₀
  have h1mcos : 0 < 1 - Real.cos ξ₀ := sub_pos.mpr hcos_lt
  have hV_pos : 0 < sphericalConeShellVolume R H_U ξ₀ := by
    rw [sphericalConeShellVolume_def]
    have hpow : R ^ 3 < (R + H_U) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) hR.le (by decide : 3 ≠ 0)
    exact mul_pos (mul_pos (by positivity) h1mcos) (sub_pos.mpr hpow)
  have hd_lt : (fsoMinDist H_S) ^ 2 < fsoTrueMaxDistSq R H_U H_S ξ₀ := by
    rw [fsoMinDist_def, fsoTrueMaxDistSq_def]
    have hdiff : (R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀) - H_S ^ 2 =
        H_U * (H_U + 2 * H_S) + 2 * R * L * (1 - Real.cos ξ₀) := by
      rw [hL_eq]; ring
    have hpos : 0 < H_U * (H_U + 2 * H_S) + 2 * R * L * (1 - Real.cos ξ₀) := by positivity
    linarith
  exact ⟨hL_pos, hV_pos, hd_lt⟩

private lemma fsoDistSqPDFTrue_nonneg_and_meas {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S) :
    Measurable (fsoDistSqPDFTrue R H_U H_S ξ₀) ∧
      ∀ y : ℝ, 0 ≤ fsoDistSqPDFTrue R H_U H_S ξ₀ y := by
  obtain ⟨hL_pos, hV_pos, _⟩ := fso_geom_support_for_quad hR hHU hHS hξ₀ hξπ2 hcos
  have hmeas : Measurable (fsoDistSqPDFTrue R H_U H_S ξ₀) := by
    rw [show fsoDistSqPDFTrue R H_U H_S ξ₀ = fun x ↦
        if (fsoMinDist H_S) ^ 2 ≤ x ∧ x ≤ fsoTrueMaxDistSq R H_U H_S ξ₀ then
          Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
            ((fsoTau2 R H_U H_S ξ₀ x) ^ 2 - (fsoTau1 R H_U H_S x) ^ 2)
        else 0 from funext (fsoDistSqPDFTrue_def R H_U H_S ξ₀)]
    refine Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) ?_ measurable_const
    simp only [fsoTau1_def, fsoTau2_def]
    fun_prop
  refine ⟨hmeas, fun y ↦ ?_⟩
  by_cases hy : (fsoMinDist H_S) ^ 2 ≤ y ∧ y ≤ fsoTrueMaxDistSq R H_U H_S ξ₀
  · rw [fsoDistSqPDFTrue_of_mem hy.1 hy.2]
    set L : ℝ := fsoAxisDistance R H_U H_S
    have hL_eq : L = H_S + H_U + R := fsoAxisDistance_def R H_U H_S
    have hcos_lt : Real.cos ξ₀ < 1 := by
      simpa [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) hξ₀
    have hy1 : H_S ^ 2 ≤ y := by simpa [fsoMinDist_def] using hy.1
    have hy2 : y ≤ R ^ 2 + L ^ 2 - 2 * R * L * Real.cos ξ₀ := by
      simpa [fsoTrueMaxDistSq_def, L] using hy.2
    have hy_nn : 0 ≤ y := le_trans (sq_nonneg H_S) hy1
    have hsin_nn : 0 ≤ Real.sin ξ₀ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hξ₀.le (by linarith [Real.pi_pos])
    have hrad_nn : 0 ≤ y - L ^ 2 * Real.sin ξ₀ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hL_pos.le hsin_nn) hsin 2
      nlinarith
    have hsc : Real.sin ξ₀ ^ 2 + Real.cos ξ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq ξ₀
    have h1 : L - Real.sqrt y ≤ R + H_U := by
      have : H_S ≤ Real.sqrt y := by rw [← Real.sqrt_sq hHS.le]; exact Real.sqrt_le_sqrt hy1
      linarith
    have h2 : R ≤ L * Real.cos ξ₀ - Real.sqrt (y - L ^ 2 * Real.sin ξ₀ ^ 2) := by
      have : Real.sqrt (y - L ^ 2 * Real.sin ξ₀ ^ 2) ≤ L * Real.cos ξ₀ - R := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ L * Real.cos ξ₀ - R)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have h3 : L - Real.sqrt y ≤ L * Real.cos ξ₀ - Real.sqrt (y - L ^ 2 * Real.sin ξ₀ ^ 2) := by
      set A : ℝ := Real.sqrt y
      set B : ℝ := Real.sqrt (y - L ^ 2 * Real.sin ξ₀ ^ 2)
      rcases le_or_gt ((L - R) ^ 2) y with hle_sq | hlt_sq
      · have : L - R ≤ A := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ L - R)]; exact Real.sqrt_le_sqrt hle_sq
        linarith
      · have hAB : 0 < A + B := by
          linarith [Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos hHS) hy1),
            Real.sqrt_nonneg (y - L ^ 2 * Real.sin ξ₀ ^ 2)]
        have hA_lt : A < L - R := by
          rw [← Real.sqrt_sq (by linarith : 0 ≤ L - R)]; exact Real.sqrt_lt_sqrt hy_nn hlt_sq
        have hdiff_sq : A ^ 2 - B ^ 2 = L * (1 - Real.cos ξ₀) * (L * (1 + Real.cos ξ₀)) := by
          rw [Real.sq_sqrt hy_nn, Real.sq_sqrt hrad_nn]; linear_combination L ^ 2 * hsc
        have hmul : L * (1 - Real.cos ξ₀) * (A + B) < (A - B) * (A + B) := by
          have := mul_lt_mul_of_pos_left (by linarith : A + B < L * (1 + Real.cos ξ₀))
            (mul_pos hL_pos (sub_pos.mpr hcos_lt))
          linarith
        linarith [lt_of_mul_lt_mul_right hmul hAB.le]
    have ht1R : R ≤ fsoTau1 R H_U H_S y := by rw [fsoTau1_def]; exact le_max_left _ _
    have ht12 : fsoTau1 R H_U H_S y ≤ fsoTau2 R H_U H_S ξ₀ y := by
      rw [fsoTau1_def, fsoTau2_def]
      exact max_le (le_min (by linarith) h2) (le_min h1 h3)
    have hsq : (fsoTau1 R H_U H_S y) ^ 2 ≤ (fsoTau2 R H_U H_S ξ₀ y) ^ 2 :=
      pow_le_pow_left₀ (le_trans hR.le ht1R) ht12 2
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  · rw [fsoDistSqPDFTrue_def, ite_eq_right_iff.mpr fun h ↦ absurd h hy]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (univ : Set β) := by ext ⟨a, b⟩; simp
  have h2 : (Prod.snd : α × β → β) ⁻¹' t = (univ : Set α) ×ˢ t := by ext ⟨a, b⟩; simp
  have h12 : ((Prod.fst : α × β → α) ⁻¹' s) ∩ ((Prod.snd : α × β → β) ⁻¹' t) = s ×ˢ t := by
    ext ⟨a, b⟩; simp
  rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

private lemma indepFun_fst_fst_snd_prod {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
    ProbabilityTheory.IndepFun (fun q : (α × β) × γ ↦ q.1.1) (fun q : (α × β) × γ ↦ q.1.2)
      ((μ.prod ν).prod ρ) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : (fun q : (α × β) × γ ↦ q.1.1) ⁻¹' s = (s ×ˢ (univ : Set β)) ×ˢ (univ : Set γ) := by
    ext ⟨⟨a, b⟩, c⟩; simp
  have h2 : (fun q : (α × β) × γ ↦ q.1.2) ⁻¹' t = ((univ : Set α) ×ˢ t) ×ˢ (univ : Set γ) := by
    ext ⟨⟨a, b⟩, c⟩; simp
  have h12 : ((fun q : (α × β) × γ ↦ q.1.1) ⁻¹' s) ∩ ((fun q : (α × β) × γ ↦ q.1.2) ⁻¹' t) =
      (s ×ˢ t) ×ˢ (univ : Set γ) := by
    ext ⟨⟨a, b⟩, c⟩; simp
  rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, measure_univ, mul_one, mul_one, one_mul, mul_one, mul_one]

private lemma fsoCondSnrCDF_meas_and_bounds
    {P_S η G_S G_R lam N_F A_0 h_l ω α β x : ℝ}
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hA0 : 0 < A_0) (hhl : 0 < h_l)
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    {a b : ℝ} (ha : 0 < a) :
    let Ξ := fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β
    Measurable (fun y : ℝ ↦ fsoCondSnrCDF Ξ ω α β y x) ∧
      ∀ y ∈ Ioo a b,
        0 ≤ fsoCondSnrCDF Ξ ω α β y x ∧ fsoCondSnrCDF Ξ ω α β y x ≤ 1 := by
  intro Ξ
  have hΞ : 0 < Ξ := by dsimp [Ξ]; rw [fsoSnrScale_def]; positivity
  let μ_g : Measure ((ℝ × ℝ) × ℝ) :=
    ((ProbabilityTheory.gammaMeasure α α).prod (ProbabilityTheory.gammaMeasure β β)).prod
      (pointingErrorMeasure A_0 ω)
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α α) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hα
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure β β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ hβ
  have : IsProbabilityMeasure (pointingErrorMeasure A_0 ω) :=
    isProbabilityMeasure_pointingErrorMeasure hA0 hω
  have : IsProbabilityMeasure μ_g := inferInstance
  let X₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.1
  let X₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.1.2
  let h_p : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ q.2
  have hX₁_law : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) μ_g :=
    (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  have hX₂_law : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) μ_g :=
    (measurePreserving_snd.comp measurePreserving_fst).hasLaw
  have hhp_law : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) μ_g :=
    measurePreserving_snd.hasLaw
  have h12 : ProbabilityTheory.IndepFun X₁ X₂ μ_g :=
    indepFun_fst_fst_snd_prod _ _ _
  have h12p : ProbabilityTheory.IndepFun (fun q ↦ (X₁ q, X₂ q)) h_p μ_g :=
    indepFun_fst_snd_prod _ _
  let c : ℝ := η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 * h_l ^ 2 /
    ((4 * Real.pi) ^ 4 * N_F)
  have hc : 0 < c := by dsimp [c]; positivity
  have hprob_eq : ∀ y : ℝ, 0 < y →
      fsoCondSnrCDF Ξ ω α β y x =
        μ_g.real {q | c * (X₁ q * X₂ q * h_p q) ^ 2 ≤ x * y ^ 2} := by
    intro y hy
    set d_k : ℝ := Real.sqrt y
    have hd : 0 < d_k := Real.sqrt_pos.mpr hy
    have hd_sq : d_k ^ 2 = y := Real.sq_sqrt hy.le
    have hcond := fsoCondSnr_prob_le_eq h12 h12p hX₁_law hX₂_law hhp_law
      hPS hη hGS hGR hlam hNF hA0 hhl hω hα hβ hd hx
    rw [hd_sq] at hcond
    rw [← hcond]
    refine measureReal_congr (Eventually.of_forall fun q ↦ ?_)
    have hd4 : d_k ^ 4 = y ^ 2 := by
      calc d_k ^ 4 = (d_k ^ 2) ^ 2 := by ring
        _ = y ^ 2 := by rw [hd_sq]
    simp only [mem_ofPred_eq]
    rw [div_le_iff₀ (by positivity)]
    have hmul :
        η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
            (h_l * X₁ q * X₂ q * h_p q) ^ 2 =
          c * (X₁ q * X₂ q * h_p q) ^ 2 * ((4 * Real.pi) ^ 4 * N_F) := by
      dsimp [c]
      field_simp
    rw [hmul, hd4]
    have hden_pos : 0 < (4 * Real.pi) ^ 4 * N_F := by positivity
    calc c * (X₁ q * X₂ q * h_p q) ^ 2 * ((4 * Real.pi) ^ 4 * N_F) ≤
          x * ((4 * Real.pi) ^ 4 * y ^ 2 * N_F)
        ↔ (c * (X₁ q * X₂ q * h_p q) ^ 2) * ((4 * Real.pi) ^ 4 * N_F) ≤
            (x * y ^ 2) * ((4 * Real.pi) ^ 4 * N_F) := by ring_nf
      _ ↔ c * (X₁ q * X₂ q * h_p q) ^ 2 ≤ x * y ^ 2 :=
          mul_le_mul_iff_left₀ hden_pos
  let S₀ : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    {p | c * (X₁ p.1 * X₂ p.1 * h_p p.1) ^ 2 ≤ x * p.2 ^ 2}
  have hS₀_meas : MeasurableSet S₀ := by
    refine measurableSet_le ?_ (measurable_const.mul (measurable_snd.pow_const 2))
    exact measurable_const.mul (((((measurable_fst.comp (measurable_fst.comp measurable_fst)).mul
      (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
      (measurable_snd.comp measurable_fst)).pow_const 2))
  have hF_eq : (fun y : ℝ ↦ fsoCondSnrCDF Ξ ω α β y x) =
      fun y : ℝ ↦ if 0 < y then (μ_g ((fun q ↦ (q, y)) ⁻¹' S₀)).toReal else 0 := by
    ext y
    by_cases hy : 0 < y
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hy).elim, hprob_eq y hy, Measure.real_def]
      rfl
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy, fsoCondSnrCDF_def, fsoMeijerG3124_def]
      have hle : Ξ * y * Real.sqrt x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hΞ.le (not_lt.mp hy))
          (Real.sqrt_nonneg x)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 (not_lt.mpr hle), mul_zero]
  have hmeas_F : Measurable (fun y : ℝ ↦ fsoCondSnrCDF Ξ ω α β y x) := by
    rw [hF_eq]
    exact Measurable.ite measurableSet_Ioi
      (ENNReal.measurable_toReal.comp (measurable_measure_prodMk_right hS₀_meas)) measurable_const
  refine ⟨hmeas_F, fun y hy ↦ ?_⟩
  rw [hprob_eq y (ha.trans hy.1)]
  exact ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩

/-- **Theorem 1 (proof Eq. (10))**: For mutually independent Gamma turbulence factors
$X_1 \sim \mathrm{Gamma}(\alpha, \alpha)$, $X_2 \sim \mathrm{Gamma}(\beta, \beta)$, pointing
error $h_p \sim \mathrm{PointingError}(A_0, \omega)$, and squared S-CH distance $d_k^2$ with
density `fsoDistSqPDFTrue` on $(H_{\rm S}^2, d_{\max,\mathrm{true}}^2)$, the unconditional FSO
SNR cumulative distribution function at $x > 0$ equals `fsoSnrCDFExact`
(Theorem 1 proof, Eq. (10)). -/
theorem fsoSnr_prob_le_eq_fsoSnrCDFExact
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X₁ X₂ h_p dSq : Ω₀ → ℝ}
    {R H_U H_S ξ₀ P_S η G_S G_R lam N_F A_0 h_l ω α β x : ℝ}
    (hindep : ProbabilityTheory.iIndepFun ![X₁, X₂, h_p, dSq] P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P)
    (hdSq : ProbabilityTheory.HasLaw dSq
      ((volume.restrict (Ioo ((fsoMinDist H_S) ^ 2) (fsoTrueMaxDistSq R H_U H_S ξ₀))).withDensity
        (fun u ↦ ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ u))) P)
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hA0 : 0 < A_0) (hhl : 0 < h_l)
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x) :
    P.real {e | η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
        (h_l * X₁ e * X₂ e * h_p e) ^ 2 / ((4 * Real.pi) ^ 4 * (dSq e) ^ 2 * N_F) ≤ x} =
      fsoSnrCDFExact R H_U H_S ξ₀
        (fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β) ω α β x := by
  set a : ℝ := (fsoMinDist H_S) ^ 2
  set b : ℝ := fsoTrueMaxDistSq R H_U H_S ξ₀
  set Ξ : ℝ := fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β
  have ha_pos : 0 < a := by dsimp [a]; rw [fsoMinDist_def]; exact sq_pos_of_pos hHS
  obtain ⟨_, _, hab⟩ := fso_geom_support_for_quad hR hHU hHS hξ₀ hξπ2 hcos
  obtain ⟨hpdf_meas, hpdf_nn⟩ := fsoDistSqPDFTrue_nonneg_and_meas hR hHU hHS hξ₀ hξπ2 hcos hsin
  obtain ⟨hF_meas, hF_bounds⟩ :=
    fsoCondSnrCDF_meas_and_bounds hPS hη hGS hGR hlam hNF hA0 hhl hω hα hβ hx (a := a) (b := b)
      ha_pos
  let μ_g : Measure ((ℝ × ℝ) × ℝ) :=
    ((ProbabilityTheory.gammaMeasure α α).prod (ProbabilityTheory.gammaMeasure β β)).prod
      (pointingErrorMeasure A_0 ω)
  let μ_d : Measure ℝ :=
    (volume.restrict (Ioo a b)).withDensity
      (fun u ↦ ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ u))
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure α α) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hα
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure β β) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ hβ
  have : IsProbabilityMeasure (pointingErrorMeasure A_0 ω) :=
    isProbabilityMeasure_pointingErrorMeasure hA0 hω
  have : IsProbabilityMeasure μ_g := inferInstance
  have : IsProbabilityMeasure μ_d :=
    (ProbabilityTheory.HasLaw.isProbabilityMeasure_iff hdSq).mp inferInstance
  have hmeas4 : ∀ i : Fin 4, AEMeasurable (![X₁, X₂, h_p, dSq] i) P := fun i ↦ by
    fin_cases i
    · exact hX₁.aemeasurable
    · exact hX₂.aemeasurable
    · exact hhp.aemeasurable
    · exact hdSq.aemeasurable
  have hind_12_3 : ProbabilityTheory.IndepFun (fun e ↦ (X₁ e, X₂ e)) h_p P :=
    hindep.indepFun_prodMk₀ hmeas4 0 1 2 (by decide) (by decide)
  have hind_123_4 : ProbabilityTheory.IndepFun (fun e ↦ ((X₁ e, X₂ e), h_p e)) dSq P := by
    let S : Finset (Fin 4) := {0, 1, 2}
    let T : Finset (Fin 4) := {3}
    have hST : Disjoint S T := by decide
    have h_fin := hindep.indepFun_finset₀ S T hST hmeas4
    have hm_S : Measurable (fun f : (i : S) → ℝ ↦
        ((f ⟨0, by decide⟩, f ⟨1, by decide⟩), f ⟨2, by decide⟩)) :=
      ((measurable_pi_apply (⟨0, by decide⟩ : S)).prodMk
        (measurable_pi_apply (⟨1, by decide⟩ : S))).prodMk
        (measurable_pi_apply (⟨2, by decide⟩ : S))
    have hm_T : Measurable (fun f : (i : T) → ℝ ↦ f ⟨3, by decide⟩) :=
      measurable_pi_apply (⟨3, by decide⟩ : T)
    exact h_fin.comp hm_S hm_T
  have hlaw_12 : ProbabilityTheory.HasLaw (fun e ↦ (X₁ e, X₂ e))
      ((ProbabilityTheory.gammaMeasure α α).prod (ProbabilityTheory.gammaMeasure β β)) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hX₁ hX₂).mp
      (hindep.indepFun (by decide : (0 : Fin 4) ≠ 1))
  have hlaw_123 : ProbabilityTheory.HasLaw (fun e ↦ ((X₁ e, X₂ e), h_p e)) μ_g P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hlaw_12 hhp).mp hind_12_3
  have hlaw_prod : ProbabilityTheory.HasLaw
      (fun e ↦ (((X₁ e, X₂ e), h_p e), dSq e)) (μ_g.prod μ_d) P :=
    (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hlaw_123 hdSq).mp hind_123_4
  let S : Set (((ℝ × ℝ) × ℝ) × ℝ) :=
    {q | η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
      (h_l * q.1.1.1 * q.1.1.2 * q.1.2) ^ 2 / ((4 * Real.pi) ^ 4 * (q.2) ^ 2 * N_F) ≤ x}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le (Measurable.div ?_ ?_) measurable_const
    · exact measurable_const.mul (((((measurable_const.mul
        (measurable_fst.comp (measurable_fst.comp measurable_fst))).mul
        (measurable_snd.comp (measurable_fst.comp measurable_fst))).mul
        (measurable_snd.comp measurable_fst)).pow_const 2))
    · exact (measurable_const.mul (measurable_snd.pow_const 2)).mul measurable_const
  rw [hlaw_prod.measureReal_eq hS_meas, Measure.real_def, Measure.prod_apply_symm hS_meas]
  have hsec_meas : Measurable (fun y : ℝ ↦ μ_g ((fun g ↦ (g, y)) ⁻¹' S)) :=
    measurable_measure_prodMk_right hS_meas
  have hinner : ∀ y ∈ Ioo a b,
      μ_g ((fun g ↦ (g, y)) ⁻¹' S) = ENNReal.ofReal (fsoCondSnrCDF Ξ ω α β y x) := by
    intro y hy
    have hy_pos : 0 < y := ha_pos.trans hy.1
    set d_k : ℝ := Real.sqrt y
    have hd : 0 < d_k := Real.sqrt_pos.mpr hy_pos
    have hd4 : d_k ^ 4 = y ^ 2 := by
      calc d_k ^ 4 = (d_k ^ 2) ^ 2 := by ring
        _ = y ^ 2 := by rw [Real.sq_sqrt hy_pos.le]
    have hX₁' : ProbabilityTheory.HasLaw (fun g : (ℝ × ℝ) × ℝ ↦ g.1.1)
        (ProbabilityTheory.gammaMeasure α α) μ_g :=
      (measurePreserving_fst.comp measurePreserving_fst).hasLaw
    have hX₂' : ProbabilityTheory.HasLaw (fun g : (ℝ × ℝ) × ℝ ↦ g.1.2)
        (ProbabilityTheory.gammaMeasure β β) μ_g :=
      (measurePreserving_snd.comp measurePreserving_fst).hasLaw
    have hhp' : ProbabilityTheory.HasLaw (fun g : (ℝ × ℝ) × ℝ ↦ g.2)
        (pointingErrorMeasure A_0 ω) μ_g :=
      measurePreserving_snd.hasLaw
    have h12' : ProbabilityTheory.IndepFun (fun g : (ℝ × ℝ) × ℝ ↦ g.1.1)
        (fun g : (ℝ × ℝ) × ℝ ↦ g.1.2) μ_g :=
      indepFun_fst_fst_snd_prod _ _ _
    have h12p' : ProbabilityTheory.IndepFun (fun g : (ℝ × ℝ) × ℝ ↦ (g.1.1, g.1.2))
        (fun g : (ℝ × ℝ) × ℝ ↦ g.2) μ_g :=
      indepFun_fst_snd_prod _ _
    have hcond := fsoCondSnr_prob_le_eq h12' h12p' hX₁' hX₂' hhp'
      hPS hη hGS hGR hlam hNF hA0 hhl hω hα hβ hd hx
    rw [Real.sq_sqrt hy_pos.le] at hcond
    rw [← MeasureTheory.ofReal_measureReal (μ := μ_g), ← hcond]
    congr 1
    refine measureReal_congr (Eventually.of_forall fun g ↦ ?_)
    simp only [mem_preimage, mem_ofPred_eq, S, hd4]
  have hint_pdf : IntegrableOn (fsoDistSqPDFTrue R H_U H_S ξ₀) (Ioo a b) := by
    have hcont : ContinuousOn (fun y : ℝ ↦
        Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
          ((fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2)) (Icc a b) := by
      simp only [fsoTau1_def, fsoTau2_def]
      fun_prop
    exact (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun y hy ↦ (fsoDistSqPDFTrue_of_mem hy.1.le hy.2.le).symm) measurableSet_Ioo
  have hint_prod : IntegrableOn
      (fun y ↦ fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDFTrue R H_U H_S ξ₀ y) (Ioo a b) :=
    hint_pdf.bdd_mul (c := 1) hF_meas.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
        rw [Real.norm_of_nonneg (hF_bounds y hy).1]
        exact (hF_bounds y hy).2)
  have hnonneg_prod : ∀ᵐ y ∂(volume.restrict (Ioo a b)),
      0 ≤ fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDFTrue R H_U H_S ξ₀ y :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
      mul_nonneg (hF_bounds y hy).1 (hpdf_nn y)
  have hlint_eq : (∫⁻ y, μ_g ((fun g ↦ (g, y)) ⁻¹' S) ∂μ_d) =
      ENNReal.ofReal (∫ y in Ioo a b,
        fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDFTrue R H_U H_S ξ₀ y) := by
    dsimp [μ_d]
    have hpdf_enn : AEMeasurable
        (fun u ↦ ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ u)) (volume.restrict (Ioo a b)) :=
      (ENNReal.measurable_ofReal.comp hpdf_meas).aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hpdf_enn hsec_meas.aemeasurable]
    have hcongr :
        ((fun y ↦ ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ y)) *
          fun y ↦ μ_g ((fun g ↦ (g, y)) ⁻¹' S)) =ᵐ[volume.restrict (Ioo a b)]
        fun y ↦ ENNReal.ofReal
          (fsoCondSnrCDF Ξ ω α β y x * fsoDistSqPDFTrue R H_U H_S ξ₀ y) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ ?_
      simp only [Pi.mul_apply]
      rw [hinner y hy, mul_comm (ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ y)),
        ← ENNReal.ofReal_mul (hF_bounds y hy).1]
    rw [lintegral_congr_ae hcongr,
      ← ofReal_integral_eq_lintegral_ofReal hint_prod hnonneg_prod]
  rw [hlint_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun y hy ↦
      mul_nonneg (hF_bounds y hy).1 (hpdf_nn y)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    ← fsoSnrCDFExact_def]

/-- **Theorem 1 / Eq. (17)**: Under the hypotheses of `fsoSnr_prob_le_eq_fsoSnrCDFExact`, the
unconditional FSO link coverage probability $\Pr\{\gamma_k > \gamma_{\rm th}\}$ equals
`fsoCovProbExact` (Section III-A, Eq. (17)). -/
theorem fsoCovProb_prob_gt_eq_fsoCovProbExact
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {X₁ X₂ h_p dSq : Ω₀ → ℝ}
    {R H_U H_S ξ₀ P_S η G_S G_R lam N_F A_0 h_l ω α β γ_th : ℝ}
    (hindep : ProbabilityTheory.iIndepFun ![X₁, X₂, h_p, dSq] P)
    (hX₁ : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) P)
    (hX₂ : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) P)
    (hhp : ProbabilityTheory.HasLaw h_p (pointingErrorMeasure A_0 ω) P)
    (hdSq : ProbabilityTheory.HasLaw dSq
      ((volume.restrict (Ioo ((fsoMinDist H_S) ^ 2) (fsoTrueMaxDistSq R H_U H_S ξ₀))).withDensity
        (fun u ↦ ENNReal.ofReal (fsoDistSqPDFTrue R H_U H_S ξ₀ u))) P)
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hPS : 0 < P_S) (hη : 0 < η) (hGS : 0 < G_S) (hGR : 0 < G_R)
    (hlam : 0 < lam) (hNF : 0 < N_F) (hA0 : 0 < A_0) (hhl : 0 < h_l)
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th) :
    P.real {e | γ_th < η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
        (h_l * X₁ e * X₂ e * h_p e) ^ 2 / ((4 * Real.pi) ^ 4 * (dSq e) ^ 2 * N_F)} =
      fsoCovProbExact R H_U H_S ξ₀
        (fsoSnrScale P_S η G_S G_R lam N_F A_0 h_l α β) ω α β γ_th := by
  let X₁' : Ω₀ → ℝ := hX₁.aemeasurable.mk X₁
  let X₂' : Ω₀ → ℝ := hX₂.aemeasurable.mk X₂
  let h_p' : Ω₀ → ℝ := hhp.aemeasurable.mk h_p
  let dSq' : Ω₀ → ℝ := hdSq.aemeasurable.mk dSq
  let snr : Ω₀ → ℝ := fun e ↦ η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
    (h_l * X₁ e * X₂ e * h_p e) ^ 2 / ((4 * Real.pi) ^ 4 * (dSq e) ^ 2 * N_F)
  let snr' : Ω₀ → ℝ := fun e ↦ η ^ 2 * P_S ^ 2 * G_S ^ 2 * G_R ^ 2 * lam ^ 4 *
    (h_l * X₁' e * X₂' e * h_p' e) ^ 2 / ((4 * Real.pi) ^ 4 * (dSq' e) ^ 2 * N_F)
  have hsnr'_meas : Measurable snr' := by
    refine Measurable.div ?_ ?_
    · exact measurable_const.mul (((((measurable_const.mul hX₁.aemeasurable.measurable_mk).mul
        hX₂.aemeasurable.measurable_mk).mul hhp.aemeasurable.measurable_mk).pow_const 2))
    · exact (measurable_const.mul
        (hdSq.aemeasurable.measurable_mk.pow_const 2)).mul measurable_const
  have hae_eq : snr =ᵐ[P] snr' := by
    filter_upwards [hX₁.aemeasurable.ae_eq_mk, hX₂.aemeasurable.ae_eq_mk,
      hhp.aemeasurable.ae_eq_mk, hdSq.aemeasurable.ae_eq_mk] with e h1 h2 h3 h4
    dsimp [snr, snr']
    rw [h1, h2, h3, h4]
  have hgt_congr : P.real {e | γ_th < snr e} = P.real {e | snr' e ≤ γ_th}ᶜ :=
    measureReal_congr (by filter_upwards [hae_eq] with e he; simp [he])
  have hle_congr : P.real {e | snr' e ≤ γ_th} = P.real {e | snr e ≤ γ_th} :=
    measureReal_congr (by filter_upwards [hae_eq] with e he; simp [he])
  rw [hgt_congr, measureReal_compl (measurableSet_le hsnr'_meas measurable_const),
    probReal_univ, hle_congr,
    fsoSnr_prob_le_eq_fsoSnrCDFExact hindep hX₁ hX₂ hhp hdSq hR hHU hHS hξ₀ hξπ2 hcos hsin
      hPS hη hGS hGR hlam hNF hA0 hhl hω hα hβ hγ,
    fsoCovProbExact_def]

end Papers.arxiv_2010_12875
