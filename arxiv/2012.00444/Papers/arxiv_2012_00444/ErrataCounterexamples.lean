module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.MomentGrid

public import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.Fourier.WeightedHermite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Refutations of Three Informal Proof Claims in `arXiv:2012.00444v1`

Standard-Lean-axioms counterexamples witnessing the three mathematical errata documented in
`README.md#formalization-notes`:

1. `convolution_bochnerFourier_formula_refuted`: the convolution-product identity under the
   unitary Fourier normalization `bochnerFourier` (`\mathcal{T}`) omits a `(2π)^{d/2}` factor
   (`main.tex:511, 1059, 1071, 1075`), failing already on `f = g = mvNormalDensity d` at `ξ = 0`.
2. `momentGridMeasure_firstMoment_unbounded`: for `0 < p < 1`, the Section 3.4 discrete Pareto
   measure `momentGridMeasure 1 n (1 / 2)` belongs uniformly to `momentMixingMeasures 1 (1 / 2) 36`
   while its first moment `∫ ‖u‖ dG` diverges to `+∞` as `n → ∞`, refuting the WLOG reduction
   to `p ≥ 1` at `main.tex:1274`.
3. `inv_x_mul_log_x_not_intervalIntegrable`: the integral `∫_1^{k_0} (x * M * log x)⁻¹ dx`
   written at `main.tex:1292` diverges at the left endpoint `x = 1`.

## Main declarations

- `Papers.«arxiv-2012.00444».convolution_bochnerFourier_formula_refuted`
- `Papers.«arxiv-2012.00444».momentGridMeasure_firstMoment_unbounded`
- `Papers.«arxiv-2012.00444».inv_x_mul_log_x_not_intervalIntegrable`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`), lines 511, 1059,
1071, 1075, 1274, and 1292.

## Formalization notes

See `README.md#formalization-notes` for full context and repaired formal proof strategies.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators InnerProductSpace

namespace Papers.arxiv_2012_00444

/-! ### 1. Missing `(2π)^{d/2}` Convolution Normalization Factor -/

section ConvolutionFourierRefutation

private lemma integral_euclid_prod_err (d : ℕ) (f : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ i : Fin d, f i (x i)) =
      ∏ i : Fin d, ∫ t : ℝ, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  have hcomp : (fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i ((WithLp.toLp 2 y) i)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, f i (y i) := rfl
  rw [hcomp, integral_fintype_prod_volume_eq_prod f]

/-- **Erratum 1 (`main.tex:511, 1059, 1071, 1075`)**: under the unitary Fourier transform
`bochnerFourier` (`\mathcal{T}(f)`), `bochnerFourier (f * f) ≠ bochnerFourier f * bochnerFourier f`
because a factor `(2π)^{d/2}` is missing; already at `ξ = 0` on `f = mvNormalDensity d` (`d ≥ 1`),
`bochnerFourier (f * f) 0 = (2π)^{-d/2} ≠ (2π)^{-d} = (bochnerFourier f 0)^2`. -/
theorem convolution_bochnerFourier_formula_refuted {d : ℕ} (hd : 1 ≤ d) :
    let f : EuclideanSpace ℝ (Fin d) → ℝ := mvNormalDensity d
    let h : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ∫ u : EuclideanSpace ℝ (Fin d), f (x - u) * f u
    bochnerFourier (fun x ↦ (h x : ℂ)) 0 ≠
      bochnerFourier (fun x ↦ (f x : ℂ)) 0 * bochnerFourier (fun x ↦ (f x : ℂ)) 0 := by
  intro f h
  have hconv_eq : h = mvGaussianDensityVar d 2 := by
    ext x
    dsimp only [h, f]
    have hprod : (fun u : EuclideanSpace ℝ (Fin d) ↦
          mvNormalDensity d (x - u) * mvNormalDensity d u) =
        fun u : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, (gaussianPDFReal 0 1 (x i - u i) * gaussianPDFReal 0 1 (u i)) := by
      ext u
      rw [mvNormalDensity_def, mvNormalDensity_def, ← Finset.prod_mul_distrib]
      rfl
    rw [hprod, integral_euclid_prod_err d
      (fun i t ↦ gaussianPDFReal 0 1 (x i - t) * gaussianPDFReal 0 1 t),
      mvGaussianDensityVar_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simpa only [show (1 : ℝ≥0) + 1 = 2 by norm_num] using
      ProbabilityTheory.integral_gaussianPDFReal_zero_mul_sub one_ne_zero one_ne_zero (x i)
  have hfour_eval : ∀ g : EuclideanSpace ℝ (Fin d) → ℝ,
      (∫ x : EuclideanSpace ℝ (Fin d), g x = 1) →
      bochnerFourier (fun x ↦ (g x : ℂ)) 0 =
        (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
    intro g hg
    rw [bochnerFourier_def, finrank_euclideanSpace_fin]
    have hexp_one : (fun x : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (-(⟪x, (0 : EuclideanSpace ℝ (Fin d))⟫_ℝ : ℂ) * Complex.I) • (g x : ℂ)) =
        fun x ↦ (g x : ℂ) := by
      ext x
      simp
    rw [hexp_one, integral_complex_ofReal, hg]
    simp [Complex.real_smul]
  have hleft : bochnerFourier (fun x ↦ (h x : ℂ)) 0 =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hconv_eq]
    exact hfour_eval (mvGaussianDensityVar d 2)
      (integral_mvGaussianDensityVar_eq_one d (by norm_num))
  have hright_f : bochnerFourier (fun x ↦ (f x : ℂ)) 0 =
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) :=
    hfour_eval f (integral_mvNormalDensity_eq_one d)
  have hpi_gt1 : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hexp_lt : -(d : ℝ) < -(d : ℝ) / 2 := by linarith
  have hrpow_lt : (2 * Real.pi) ^ (-(d : ℝ)) < (2 * Real.pi) ^ (-(d : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt hpi_gt1 hexp_lt
  rw [hleft, hright_f, ← Complex.ofReal_mul, ← Real.rpow_add hpi_pos,
    show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring]
  intro heq
  exact hrpow_lt.ne' (Complex.ofReal_inj.mp heq)

end ConvolutionFourierRefutation

/-! ### 2. Divergence of First Moment of `momentGridMeasure` at `p = 1/2` -/

section FirstMomentDivergence

/-- **Erratum 2 (`main.tex:1274`)**: at `d = 1` and `p = 1 / 2`, the Section 3.4 mixing measure
`G = momentGridMeasure 1 n (1 / 2)` belongs uniformly to `momentMixingMeasures 1 (1 / 2) 36`,
whereas its first moment `∫ ‖u‖ dG` exceeds any bound `C` for sufficiently large `n`, refuting
the informal claim that `0 < p < 1` reduces to `p ≥ 1` via `∫ ‖u‖^p dG ≤ ∫ ‖u‖ dG`. -/
theorem momentGridMeasure_firstMoment_unbounded (C : ℝ) :
    ∃ n : ℕ, 3 ≤ n ∧
      momentGridMeasure 1 n (1 / 2) ∈ momentMixingMeasures 1 (1 / 2) 36 ∧
      C < ∫ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ∂(momentGridMeasure 1 n (1 / 2)) := by
  have hd : 1 ≤ (1 : ℕ) := le_rfl
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨N₀, _, hN₀⟩ := exists_threshold_momentGrid hd hp
  let N₁ : ℕ := max N₀ 3
  have hc₀_pos : 0 < Real.sqrt 40⁻¹ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 4 := by positivity
  have htendsto_nat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x ^ (3 / 2 : ℝ) / x ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
  have h0_pos : Tendsto (fun x : ℝ ↦
      Real.log x ^ (3 / 2 : ℝ) / x ^ (1 / 3 : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlogx : 0 < Real.log x := Real.log_pos hx
    exact Set.mem_Ioi.mpr (by positivity)
  have hlim_x : Tendsto (fun x : ℝ ↦ x ^ (1 / 3 : ℝ) / Real.log x ^ (3 / 2 : ℝ)) atTop atTop := by
    have hinv : Tendsto (fun x : ℝ ↦
        (Real.log x ^ (3 / 2 : ℝ) / x ^ (1 / 3 : ℝ))⁻¹) atTop atTop :=
      h0_pos.inv_tendsto_nhdsGT_zero
    simpa only [inv_div] using hinv
  have hlim_n : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) atTop atTop := by
    refine Tendsto.congr' ?_ (hlim_x.comp htendsto_nat)
    filter_upwards [htendsto_nat.eventually (eventually_gt_atTop (1 : ℝ))] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn
    simp [Function.comp_apply, div_eq_mul_inv, Real.rpow_neg hlog_pos.le]
  have hlim_scaled := hlim_n.const_mul_atTop hc₀_pos
  have hev : ∀ᶠ n : ℕ in atTop,
      N₁ ≤ n ∧ C < (Real.sqrt 40⁻¹ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) *
        ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) :=
    (eventually_ge_atTop N₁).and (hlim_scaled.eventually (eventually_gt_atTop C))
  obtain ⟨n, hnN₁, hC_lt⟩ := hev.exists
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 3).trans hnN₁
  have hn3 : 3 ≤ n := (le_max_right N₀ 3).trans hnN₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hk0, hloglog, hMp, hM⟩ := hN₀ n hnN₀
  have hk0_pos : 1 ≤ momentGridK0 1 n (1 / 2) := by omega
  have hM_pos : 0 < momentGridM 1 n (1 / 2) := lt_of_lt_of_le zero_lt_one hM
  have hmem : momentGridMeasure 1 n (1 / 2) ∈ momentMixingMeasures 1 (1 / 2) 36 := by
    have hmem0 := momentGridMeasure_mem_momentMixingMeasures_of_le_one hd hp (by norm_num)
      hk0 hM hloglog hMp
    have h36 : ((6 * ((1 : ℕ) : ℝ)) ^ (1 / (1 / 2 : ℝ))) = (36 : ℝ) := by norm_num
    rwa [h36] at hmem0
  refine ⟨n, hn3, hmem, ?_⟩
  have hC_half : 1 / 2 < momentGridNormConst 1 n (1 / 2) :=
    half_lt_momentGridNormConst 1 n hp hk0_pos hM_pos hMp
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hexp : Real.exp 1 ≤ (n : ℝ) := (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hn3'
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn_ge1
  have hpd_eq : (1 / 2 : ℝ) + ((1 : ℕ) : ℝ) = 3 / 2 := by norm_num
  have h1pd_eq : 1 / ((1 / 2 : ℝ) + ((1 : ℕ) : ℝ)) = 2 / 3 := by norm_num
  have hk0_le_n : (momentGridK0 1 n (1 / 2) : ℝ) ≤ (n : ℝ) := by
    have hlog_neg : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hlogn_ge1 (by norm_num)
    have h40 : Real.sqrt 40⁻¹ ≤ 1 := by
      rw [Real.sqrt_le_one]
      norm_num
    have hn_rpow : (n : ℝ) ^ (2 / 3 : ℝ) ≤ (n : ℝ) :=
      Real.rpow_le_self_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    calc (momentGridK0 1 n (1 / 2) : ℝ)
        ≤ Real.sqrt 40⁻¹ * (n : ℝ) ^ (1 / ((1 / 2 : ℝ) + ((1 : ℕ) : ℝ))) *
            (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) := momentGridK0_le 1 n (1 / 2)
      _ = Real.sqrt 40⁻¹ * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
          rw [h1pd_eq]
      _ ≤ 1 * (n : ℝ) * 1 := mul_le_mul (mul_le_mul h40 hn_rpow (by positivity) zero_le_one)
          hlog_neg (by positivity) (by positivity)
      _ = (n : ℝ) := by ring
  have hcoord_ub : ∀ l : Fin (momentGridK0 1 n (1 / 2)),
      momentGridCoord 1 n (1 / 2) l ≤ 3 * (n : ℝ) ^ (2 / 3 : ℝ) := fun l ↦ by
    have hl_lt : (l : ℝ) < (momentGridK0 1 n (1 / 2) : ℝ) := by exact_mod_cast l.isLt
    have hl1_le : (l : ℝ) + 1 ≤ (n : ℝ) := by
      have h1 : (l.val + 1 : ℕ) ≤ momentGridK0 1 n (1 / 2) := l.isLt
      have h2 : (l : ℝ) + 1 ≤ (momentGridK0 1 n (1 / 2) : ℝ) := by exact_mod_cast h1
      exact h2.trans hk0_le_n
    have hlog_l_le : Real.log (((l : ℝ) + 1) * Real.exp 1) ≤ 2 * Real.log (n : ℝ) := by
      have h1 : Real.log (((l : ℝ) + 1) * Real.exp 1) ≤ Real.log ((n : ℝ) * Real.exp 1) :=
        Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
      rw [Real.log_mul hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      linarith
    have hM_le : momentGridM 1 n (1 / 2) ≤ 5 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [momentGridM_def]
      have hC_le : momentGridC 1 (1 / 2) ≤ 5 := by
        calc momentGridC 1 (1 / 2) ≤ Real.sqrt 24 := momentGridC_le_sqrt_24 1 hp
          _ ≤ Real.sqrt (5 ^ (2 : ℕ)) := Real.sqrt_le_sqrt (by norm_num)
          _ = 5 := Real.sqrt_sq (by norm_num)
      exact mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
    have hk0_rpow : (momentGridK0 1 n (1 / 2) : ℝ) ≤
        Real.sqrt 40⁻¹ * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) := by
      simpa only [h1pd_eq] using momentGridK0_le 1 n (1 / 2)
    have hlog_pow : (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
        (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hlogn_pos, ← Real.rpow_add hlogn_pos,
        show -(3 / 2 : ℝ) + (1 / 2 + 1) = 0 by ring, Real.rpow_zero]
    have h10_40 : 10 * Real.sqrt 40⁻¹ ≤ 2 := by
      have hsq : (10 * Real.sqrt 40⁻¹) ^ 2 ≤ 2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg (40⁻¹ : ℝ)]
    have hprod_le : (l : ℝ) * momentGridM 1 n (1 / 2) *
        Real.log (((l : ℝ) + 1) * Real.exp 1) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have hlog_l_nn : 0 ≤ Real.log (((l : ℝ) + 1) * Real.exp 1) :=
        Real.log_nonneg (by
          nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1),
            Nat.cast_nonneg (α := ℝ) l])
      calc (l : ℝ) * momentGridM 1 n (1 / 2) * Real.log (((l : ℝ) + 1) * Real.exp 1)
          ≤ (momentGridK0 1 n (1 / 2) : ℝ) * (5 * Real.sqrt (Real.log (n : ℝ))) *
              (2 * Real.log (n : ℝ)) := by
            refine mul_le_mul (mul_le_mul hl_lt.le hM_le hM_pos.le (Nat.cast_nonneg _))
              hlog_l_le hlog_l_nn (by positivity)
        _ ≤ (Real.sqrt 40⁻¹ * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) *
              (5 * Real.sqrt (Real.log (n : ℝ))) * (2 * Real.log (n : ℝ)) := by
            gcongr
        _ = (10 * Real.sqrt 40⁻¹) * (n : ℝ) ^ (2 / 3 : ℝ) *
              ((Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)) *
                (Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ))) := by ring
        _ = (10 * Real.sqrt 40⁻¹) * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [hlog_pow, mul_one]
        _ ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by gcongr
    have h1_le_n23 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    rw [momentGridCoord_def]
    linarith
  have hterm_lb : ∀ l : Fin (momentGridK0 1 n (1 / 2)),
      (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤
        (momentGridCoord 1 n (1 / 2) l) ^ (-(1 / 2 : ℝ)) := fun l ↦ by
    have hcoord_pos : 0 < momentGridCoord 1 n (1 / 2) l :=
      lt_of_lt_of_le zero_lt_one (one_le_momentGridCoord 1 n (1 / 2) l)
    have hpow := Real.rpow_le_rpow_of_nonpos hcoord_pos (hcoord_ub l)
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hrhs_eq : (3 * (n : ℝ) ^ (2 / 3 : ℝ)) ^ (-(1 / 2 : ℝ)) =
        (3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn_pos.le]
      congr 2
      norm_num
    rwa [hrhs_eq] at hpow
  have hint_eq : ∫ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ∂(momentGridMeasure 1 n (1 / 2)) =
      ∑ ℓ : Fin 1 → Fin (momentGridK0 1 n (1 / 2)),
        (momentGridNormConst 1 n (1 / 2) * momentGridWeight 1 n (1 / 2) ℓ) *
          ‖momentGridPt 1 n (1 / 2) ℓ‖ :=
    integral_momentGridMeasure 1 n (1 / 2) (fun u ↦ ‖u‖)
  let hequiv : (Fin 1 → Fin (momentGridK0 1 n (1 / 2))) ≃ Fin (momentGridK0 1 n (1 / 2)) :=
    Equiv.funUnique (Fin 1) (Fin (momentGridK0 1 n (1 / 2)))
  have hsum_lb : (1 / 2 : ℝ) * (momentGridK0 1 n (1 / 2) : ℝ) *
      ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) ≤
      ∫ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ∂(momentGridMeasure 1 n (1 / 2)) := by
    rw [hint_eq]
    calc (1 / 2 : ℝ) * (momentGridK0 1 n (1 / 2) : ℝ) *
          ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ)))
        = ∑ _l : Fin (momentGridK0 1 n (1 / 2)),
            (1 / 2 : ℝ) * ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          ring
      _ ≤ ∑ l : Fin (momentGridK0 1 n (1 / 2)),
            (1 / 2 : ℝ) * (momentGridCoord 1 n (1 / 2) l) ^ (-(1 / 2 : ℝ)) := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hterm_lb l) (by norm_num)
      _ ≤ ∑ ℓ : Fin 1 → Fin (momentGridK0 1 n (1 / 2)),
            (momentGridNormConst 1 n (1 / 2) * momentGridWeight 1 n (1 / 2) ℓ) *
              ‖momentGridPt 1 n (1 / 2) ℓ‖ := by
          rw [← hequiv.sum_comp]
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          dsimp only [hequiv, Equiv.funUnique_apply]
          have hcoord1 : 1 ≤ momentGridCoord 1 n (1 / 2) (ℓ 0) :=
            one_le_momentGridCoord 1 n (1 / 2) (ℓ 0)
          have hcoord_pos : 0 < momentGridCoord 1 n (1 / 2) (ℓ 0) :=
            lt_of_lt_of_le zero_lt_one hcoord1
          have hw_eq : momentGridWeight 1 n (1 / 2) ℓ =
              (momentGridCoord 1 n (1 / 2) (ℓ 0)) ^ (-(3 / 2 : ℝ)) := by
            rw [momentGridWeight_def, Fin.sum_univ_one, momentGridPt_apply, hpd_eq]
            congr 1
            ring
          have hnorm_ge : momentGridCoord 1 n (1 / 2) (ℓ 0) ≤ ‖momentGridPt 1 n (1 / 2) ℓ‖ := by
            calc momentGridCoord 1 n (1 / 2) (ℓ 0)
                = |momentGridPt 1 n (1 / 2) ℓ 0| := by
                  rw [momentGridPt_apply, abs_of_nonneg hcoord_pos.le]
              _ = ‖momentGridPt 1 n (1 / 2) ℓ 0‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖momentGridPt 1 n (1 / 2) ℓ‖ :=
                  PiLp.norm_apply_le (momentGridPt 1 n (1 / 2) ℓ) 0
          have hrpow_id : (momentGridCoord 1 n (1 / 2) (ℓ 0)) ^ (-(1 / 2 : ℝ)) =
              (momentGridCoord 1 n (1 / 2) (ℓ 0)) ^ (-(3 / 2 : ℝ)) *
                momentGridCoord 1 n (1 / 2) (ℓ 0) := by
            conv_rhs => rhs; rw [← Real.rpow_one (momentGridCoord 1 n (1 / 2) (ℓ 0))]
            rw [← Real.rpow_add hcoord_pos]
            congr 1
            norm_num
          have hright : (momentGridCoord 1 n (1 / 2) (ℓ 0)) ^ (-(1 / 2 : ℝ)) ≤
              momentGridWeight 1 n (1 / 2) ℓ * ‖momentGridPt 1 n (1 / 2) ℓ‖ := by
            rw [hrpow_id, hw_eq]
            exact mul_le_mul_of_nonneg_left hnorm_ge (Real.rpow_nonneg hcoord_pos.le _)
          calc (1 / 2 : ℝ) * (momentGridCoord 1 n (1 / 2) (ℓ 0)) ^ (-(1 / 2 : ℝ))
              ≤ momentGridNormConst 1 n (1 / 2) *
                  (momentGridCoord 1 n (1 / 2) (ℓ 0)) ^ (-(1 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_right hC_half.le (Real.rpow_nonneg hcoord_pos.le _)
            _ ≤ momentGridNormConst 1 n (1 / 2) *
                  (momentGridWeight 1 n (1 / 2) ℓ * ‖momentGridPt 1 n (1 / 2) ℓ‖) :=
                mul_le_mul_of_nonneg_left hright (momentGridNormConst_pos 1 n (1 / 2) hk0_pos).le
            _ = (momentGridNormConst 1 n (1 / 2) * momentGridWeight 1 n (1 / 2) ℓ) *
                  ‖momentGridPt 1 n (1 / 2) ℓ‖ := by ring
  let A : ℝ := Real.sqrt 40⁻¹ * (n : ℝ) ^ (2 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))
  have hk0_ge_halfA : A / 2 ≤ (momentGridK0 1 n (1 / 2) : ℝ) := by
    have hk0_ge3 : (3 : ℝ) ≤ (momentGridK0 1 n (1 / 2) : ℝ) := by exact_mod_cast hk0
    have hlt : A - 1 < (momentGridK0 1 n (1 / 2) : ℝ) := by
      rw [momentGridK0_def]
      simpa only [h1pd_eq] using Nat.sub_one_lt_floor A
    linarith
  have hn_combine : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 3 : ℝ)) = (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn_pos]
    congr 1
    norm_num
  have hfinal : (Real.sqrt 40⁻¹ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) *
      ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ))) ≤
      ∫ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ∂(momentGridMeasure 1 n (1 / 2)) := by
    calc (Real.sqrt 40⁻¹ * (3 : ℝ) ^ (-(1 / 2 : ℝ)) / 4) *
          ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.log (n : ℝ)) ^ (-(3 / 2 : ℝ)))
        = (1 / 2 : ℝ) * (A / 2) * ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by
          dsimp only [A]
          rw [← hn_combine]
          ring
      _ ≤ (1 / 2 : ℝ) * (momentGridK0 1 n (1 / 2) : ℝ) *
            ((3 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 3 : ℝ))) := by gcongr
      _ ≤ ∫ u : EuclideanSpace ℝ (Fin 1), ‖u‖ ∂(momentGridMeasure 1 n (1 / 2)) := hsum_lb
  exact hC_lt.trans_le hfinal

end FirstMomentDivergence

/-! ### 3. Divergence of `∫_1^{k_0} (x * M * log x)⁻¹ dx` -/

section HarmonicLogDivergence

/-- **Erratum 3 (`main.tex:1292`)**: for every `M > 0` and `k₀ > 1`, the function
`x ↦ (x * M * log x)⁻¹` is not interval integrable on `[1, k₀]` because of the non-integrable
`(x - 1)⁻¹` singularity at `x = 1`. -/
theorem inv_x_mul_log_x_not_intervalIntegrable {M k₀ : ℝ} (hM : 0 < M) (hk : 1 < k₀) :
    ¬ IntervalIntegrable (fun x : ℝ ↦ (x * M * Real.log x)⁻¹) volume 1 k₀ := by
  intro hint
  let f : ℝ → ℝ := fun x ↦ (x * M * Real.log x)⁻¹
  let I : ℝ := ∫ x in (1 : ℝ)..k₀, f x
  let ε : ℝ := min ((k₀ - 1) / 2) ((k₀ - 1) * Real.exp (-(k₀ * M * (|I| + 1))))
  have hε_pos : 0 < ε := by
    have hk1 : 0 < k₀ - 1 := by linarith
    positivity
  have hε_le_half : ε ≤ (k₀ - 1) / 2 := min_le_left _ _
  have h1ε_lt_k0 : 1 + ε < k₀ := by linarith
  have h1_le_1ε : (1 : ℝ) ≤ 1 + ε := by linarith
  have hε_le_exp : ε ≤ (k₀ - 1) * Real.exp (-(k₀ * M * (|I| + 1))) := min_le_right _ _
  have hlog_ratio_ge : k₀ * M * (|I| + 1) ≤ Real.log ((k₀ - 1) / ε) := by
    have hdiv : Real.exp (k₀ * M * (|I| + 1)) ≤ (k₀ - 1) / ε := by
      rw [le_div_iff₀ hε_pos]
      have hmul := mul_le_mul_of_nonneg_left hε_le_exp (Real.exp_pos (k₀ * M * (|I| + 1))).le
      have hcancel : Real.exp (k₀ * M * (|I| + 1)) *
          ((k₀ - 1) * Real.exp (-(k₀ * M * (|I| + 1)))) = k₀ - 1 := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos _).ne']
      linarith
    calc k₀ * M * (|I| + 1) = Real.log (Real.exp (k₀ * M * (|I| + 1))) := (Real.log_exp _).symm
      _ ≤ Real.log ((k₀ - 1) / ε) := Real.log_le_log (Real.exp_pos _) hdiv
  have hg_cont : ContinuousOn (fun x : ℝ ↦ (k₀ * M)⁻¹ * (x - 1)⁻¹) (Set.uIcc (1 + ε) k₀) := by
    refine ContinuousOn.mul continuousOn_const
      (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun x hx ↦ ?_)
    rw [Set.uIcc_of_le h1ε_lt_k0.le] at hx
    linarith [hx.1]
  have hftc : ∫ x in (1 + ε)..k₀, (k₀ * M)⁻¹ * (x - 1)⁻¹ =
      (k₀ * M)⁻¹ * Real.log ((k₀ - 1) / ε) := by
    let F : ℝ → ℝ := fun x ↦ (k₀ * M)⁻¹ * Real.log (x - 1)
    have hderiv : ∀ x ∈ Set.uIcc (1 + ε) k₀, HasDerivAt F ((k₀ * M)⁻¹ * (x - 1)⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le h1ε_lt_k0.le] at hx
      have hx1 : x - 1 ≠ 0 := by linarith [hx.1]
      have hd1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 x := (hasDerivAt_id x).sub_const 1
      have hd2 := (Real.hasDerivAt_log hx1).comp x hd1
      simpa [F, mul_one] using hd2.const_mul (k₀ * M)⁻¹
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hg_cont.intervalIntegrable]
    dsimp only [F]
    rw [show (1 + ε) - 1 = ε by ring, ← mul_sub,
      Real.log_div (by linarith : k₀ - 1 ≠ 0) hε_pos.ne']
  have hlow_ge : |I| + 1 ≤ ∫ x in (1 + ε)..k₀, (k₀ * M)⁻¹ * (x - 1)⁻¹ := by
    rw [hftc]
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio_ge (by positivity : 0 ≤ (k₀ * M)⁻¹)
    calc |I| + 1 = (k₀ * M)⁻¹ * (k₀ * M * (|I| + 1)) := by
          field_simp [(by positivity : (0 : ℝ) < k₀ * M).ne']
      _ ≤ (k₀ * M)⁻¹ * Real.log ((k₀ - 1) / ε) := hmul
  have hint_right : IntervalIntegrable f volume (1 + ε) k₀ := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le h1ε_lt_k0.le, Set.uIcc_of_le hk.le]
    exact Set.Icc_subset_Icc h1_le_1ε le_rfl
  have hint_left : IntervalIntegrable f volume 1 (1 + ε) := by
    refine hint.mono_set ?_
    rw [Set.uIcc_of_le h1_le_1ε, Set.uIcc_of_le hk.le]
    exact Set.Icc_subset_Icc le_rfl h1ε_lt_k0.le
  have hmono : ∫ x in (1 + ε)..k₀, (k₀ * M)⁻¹ * (x - 1)⁻¹ ≤ ∫ x in (1 + ε)..k₀, f x := by
    refine intervalIntegral.integral_mono_on h1ε_lt_k0.le hg_cont.intervalIntegrable
      hint_right fun x hx ↦ ?_
    have hx_gt1 : 1 < x := by linarith [hx.1]
    have hx_pos : 0 < x := by linarith
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hlogx_le : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
    have hden_le : x * M * Real.log x ≤ k₀ * M * (x - 1) := by
      have h1 : x * M ≤ k₀ * M := mul_le_mul_of_nonneg_right hx.2 hM.le
      have h2 : (x * M) * Real.log x ≤ (k₀ * M) * (x - 1) :=
        mul_le_mul h1 hlogx_le hlogx_pos.le (by positivity)
      simpa only [mul_assoc] using h2
    calc (k₀ * M)⁻¹ * (x - 1)⁻¹ = (k₀ * M * (x - 1))⁻¹ := by field_simp
      _ ≤ (x * M * Real.log x)⁻¹ := inv_anti₀ (by positivity) hden_le
  have hleft_nn : 0 ≤ ∫ x in (1 : ℝ)..(1 + ε), f x := by
    refine intervalIntegral.integral_nonneg h1_le_1ε fun x hx ↦ ?_
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx.1
    have hx_nn : 0 ≤ x := by linarith [hx.1]
    exact inv_nonneg.mpr (mul_nonneg (mul_nonneg hx_nn hM.le) hlogx_nn)
  have hsum_eq : (∫ x in (1 : ℝ)..(1 + ε), f x) + (∫ x in (1 + ε)..k₀, f x) = I :=
    intervalIntegral.integral_add_adjacent_intervals hint_left hint_right
  have hI_le : I ≤ |I| := le_abs_self I
  linarith

end HarmonicLogDivergence

end Papers.arxiv_2012_00444
