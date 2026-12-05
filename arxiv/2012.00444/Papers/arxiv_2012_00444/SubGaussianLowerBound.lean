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

public import Papers.arxiv_2012_00444.SubGaussianPerturbations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Hellinger Minimax Lower Bound for Sub-Gaussian Mixing Measures (Theorem 2.2)

Grid scaling `sgGridSize d n = ⌊log n / (8 * d * log 5)⌋`, threshold `sgThreshold d`, pairwise
squared Hellinger separation and neighboring $\chi^2$-divergence bounds from the two-sided
`f₀ = mvGaussianDensityVar d 2` envelope (`\eqref{hell_chi}`), and Theorem 2.2
(`hellingerMinimaxRisk_subGaussian_ge_rate`), following Kim and Guntuboyina (*Minimax bounds
for estimating multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».hellingerMinimaxRisk_subGaussian_ge_rate`: Theorem 2.2
  (`\label{lb_subgaussian}`): for every dimension `1 ≤ d`, there exists `c > 0` depending only on
  `d` such that for all sample sizes `2 ≤ n` and sub-Gaussian bounds `c⁻¹ ≤ Γ`,
  `ENNReal.ofReal (c * (log n) ^ d / n) ≤`
  `hellingerMinimaxRisk d n (gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ))`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 2, Theorem 2.2 (`\label{lb_subgaussian}`, lines 426–433) & Section 3.3 (lines 1024–1086):
  `hellingerMinimaxRisk_subGaussian_ge_rate`.

## Formalization notes

See `README.md#formalization-notes` for the missing `(2π)^{1/2}` convolution factor at
`main.tex:511, 1059, 1071, 1075`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Grid Scaling, Threshold, and Theorem 2.2 Minimax Lower Bound -/

section SubGaussianLowerBound

private noncomputable def sgGridSize (d n : ℕ) : ℕ :=
  Nat.floor (Real.log (n : ℝ) / (8 * (d : ℝ) * Real.log 5))

private noncomputable def sgThreshold (d : ℕ) : ℕ :=
  max 2 (Nat.ceil (Real.exp (80 * (d : ℝ) * Real.log 5)))

private lemma two_le_sgThreshold (d : ℕ) : 2 ≤ sgThreshold d := le_max_left _ _

private lemma one_lt_log_five : 1 < Real.log 5 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private lemma sgGridSize_ge_ten {d n : ℕ} (hd : 1 ≤ d) (hn : sgThreshold d ≤ n) :
    10 ≤ sgGridSize d n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog5_pos : 0 < Real.log 5 := lt_trans zero_lt_one one_lt_log_five
  have hceil_le : (Nat.ceil (Real.exp (80 * (d : ℝ) * Real.log 5)) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right 2 (Nat.ceil (Real.exp (80 * (d : ℝ) * Real.log 5)))).trans hn
  have hexp_le : Real.exp (80 * (d : ℝ) * Real.log 5) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans hceil_le
  have hlog_ge : 80 * (d : ℝ) * Real.log 5 ≤ Real.log (n : ℝ) :=
    (Real.log_le_log (Real.exp_pos _) hexp_le).trans_eq' (Real.log_exp _)
  have hdiv_ge : (10 : ℝ) ≤ Real.log (n : ℝ) / (8 * (d : ℝ) * Real.log 5) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact Nat.le_floor hdiv_ge

private lemma sgGridSize_ge_log_div {d n : ℕ} (hd : 1 ≤ d) (hn : sgThreshold d ≤ n) :
    Real.log (n : ℝ) / (16 * (d : ℝ) * Real.log 5) ≤ (sgGridSize d n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog5_pos : 0 < Real.log 5 := lt_trans zero_lt_one one_lt_log_five
  have hm10 : (10 : ℝ) ≤ (sgGridSize d n : ℝ) := by exact_mod_cast sgGridSize_ge_ten hd hn
  have hlt : Real.log (n : ℝ) / (8 * (d : ℝ) * Real.log 5) - 1 < (sgGridSize d n : ℝ) :=
    Nat.sub_one_lt_floor _
  have hdiv : Real.log (n : ℝ) / (8 * (d : ℝ) * Real.log 5) ≤ 2 * (sgGridSize d n : ℝ) := by
    linarith
  rw [div_le_iff₀ (by positivity)]
  have h1 : Real.log (n : ℝ) ≤ 2 * (sgGridSize d n : ℝ) * (8 * (d : ℝ) * Real.log 5) :=
    (div_le_iff₀ (by positivity)).mp hdiv
  linarith

private lemma sgGridSize_growth_le_sqrt {d n : ℕ} (hd : 1 ≤ d) (hn : sgThreshold d ≤ n) :
    (sgGridSize d n : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * sgGridSize d n) ≤ Real.sqrt (n : ℝ) := by
  set m : ℕ := sgGridSize d n
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog5_gt1 : 1 < Real.log 5 := one_lt_log_five
  have hm10 : 10 ≤ m := sgGridSize_ge_ten hd hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_le_div : (m : ℝ) ≤ Real.log (n : ℝ) / (8 * (d : ℝ) * Real.log 5) :=
    Nat.floor_le (by positivity)
  have h8dmlog5 : 8 * (d : ℝ) * (m : ℝ) * Real.log 5 ≤ Real.log (n : ℝ) := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ) * Real.log 5)).mp hm_le_div
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := (two_le_sgThreshold d).trans hn
    exact_mod_cast (by omega : 0 < n)
  have hm_exp : (m : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) := by
    have hm_le_e : (m : ℝ) ≤ Real.exp (m : ℝ) := by linarith [Real.add_one_le_exp (m : ℝ)]
    have hmul_le : (d : ℝ) * (m : ℝ) ≤ (d : ℝ) * (m : ℝ) * Real.log 5 :=
      le_mul_of_one_le_right (by positivity) hlog5_gt1.le
    calc (m : ℝ) ^ d ≤ (Real.exp (m : ℝ)) ^ d := pow_le_pow_left₀ hm_pos.le hm_le_e d
      _ = Real.exp ((d : ℝ) * (m : ℝ)) := (Real.exp_nat_mul (m : ℝ) d).symm
      _ ≤ Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) := Real.exp_le_exp.mpr hmul_le
  have h96_exp : (96 : ℝ) ^ d ≤ Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) := by
    have h96 : (96 : ℝ) ≤ (3 : ℝ) ^ 5 := by norm_num
    have h3_exp : (3 : ℝ) ≤ Real.exp 2 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have hm10' : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm10
    have h10_le : 10 * (d : ℝ) ≤ (d : ℝ) * (m : ℝ) * Real.log 5 :=
      calc 10 * (d : ℝ) ≤ (d : ℝ) * (m : ℝ) := by nlinarith
        _ ≤ (d : ℝ) * (m : ℝ) * Real.log 5 := le_mul_of_one_le_right (by positivity) hlog5_gt1.le
    calc (96 : ℝ) ^ d ≤ ((3 : ℝ) ^ 5) ^ d := pow_le_pow_left₀ (by norm_num) h96 d
      _ = (3 : ℝ) ^ (5 * d) := (pow_mul (3 : ℝ) 5 d).symm
      _ ≤ (Real.exp 2) ^ (5 * d) := pow_le_pow_left₀ (by norm_num) h3_exp _
      _ = Real.exp (10 * (d : ℝ)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ ≤ Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) := Real.exp_le_exp.mpr h10_le
  have h5_exp : (5 : ℝ) ^ (d * m) = Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) := by
    rw [← Real.rpow_natCast 5 (d * m), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 5)]
    congr 1
    push_cast
    ring
  calc (m : ℝ) ^ d * 96 ^ d * (5 : ℝ) ^ (d * m)
      ≤ Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) *
          Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) *
          Real.exp ((d : ℝ) * (m : ℝ) * Real.log 5) := by
        gcongr
        exact h5_exp.le
    _ = Real.exp (3 * (d : ℝ) * (m : ℝ) * Real.log 5) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ Real.exp ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        calc 3 * (d : ℝ) * (m : ℝ) * Real.log 5
            = (3 / 8 : ℝ) * (8 * (d : ℝ) * (m : ℝ) * Real.log 5) := by ring
          _ ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul (by norm_num) h8dmlog5 (by positivity) (by norm_num)
    _ = Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos, mul_comm]

/-- Minimax squared Hellinger lower bound over sub-Gaussian mixing measures: for every dimension
`1 ≤ d`, there exists a positive constant `c > 0` depending only on `d` such that for all sample
sizes `2 ≤ n` and sub-Gaussian parameters `c⁻¹ ≤ Γ`,
`ENNReal.ofReal (c * (log n) ^ d / n) ≤`
`hellingerMinimaxRisk d n (gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ))`. -/
theorem hellingerMinimaxRisk_subGaussian_ge_rate {d : ℕ} (hd : 1 ≤ d) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ Γ : ℝ, c⁻¹ ≤ Γ →
      ENNReal.ofReal (c * (Real.log (n : ℝ)) ^ d / (n : ℝ)) ≤
        hellingerMinimaxRisk d n
          (gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ)) := by
  let N₁ : ℕ := sgThreshold d
  have hN₁_ge2 : 2 ≤ N₁ := two_le_sgThreshold d
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let c₀ : ℝ := (4 * (2 * Real.pi) ^ ((d : ℝ) / 2))⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  have hc₀_le_quarter : c₀ ≤ 1 / 4 := by
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    have hpow_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) :=
      Real.one_le_rpow h2pi_ge1 (by positivity)
    have hden_ge4 : (4 : ℝ) ≤ 4 * (2 * Real.pi) ^ ((d : ℝ) / 2) := by linarith
    dsimp only [c₀]
    rw [one_div]
    exact inv_anti₀ (by norm_num) hden_ge4
  have hc₀_le_half : c₀ ≤ 1 / 2 := by linarith
  have hc₀_lt_one : c₀ < 1 := by linarith
  have hc₀_sq_eq : c₀ ^ 2 * (2 * Real.pi) ^ d = 1 / 16 := by
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpow2 : ((2 * Real.pi) ^ ((d : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ d := by
      rw [← Real.rpow_natCast ((2 * Real.pi) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hpi_pos.le,
        show ((d : ℝ) / 2) * (2 : ℕ) = (d : ℝ) by norm_num, Real.rpow_natCast]
    dsimp only [c₀]
    rw [inv_pow, mul_pow, inv_mul_eq_div, hpow2]
    have h2pid_ne : (2 * Real.pi) ^ d ≠ 0 := by positivity
    field_simp [h2pid_ne]
    norm_num
  let c₁ : ℝ := (1 / 1024 : ℝ) * (16 * (d : ℝ) * Real.log 5)⁻¹ ^ d
  have hlog5_pos : 0 < Real.log 5 := lt_trans zero_lt_one one_lt_log_five
  have hc₁_pos : 0 < c₁ := by positivity
  have hlarge : ∀ n : ℕ, N₁ ≤ n → ∀ Γ : ℝ, 2 * (d : ℝ) ≤ Γ →
      ENNReal.ofReal (c₁ * (Real.log (n : ℝ)) ^ d / (n : ℝ)) ≤
        hellingerMinimaxRisk d n
          (gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ)) := by
    intro n hn Γ hΓ
    have hn2 : 2 ≤ n := hN₁_ge2.trans hn
    have hn_pos_nat : 0 < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    set m : ℕ := sgGridSize d n
    have hm10 : 10 ≤ m := sgGridSize_ge_ten hd hn
    have hcond := sgGridSize_growth_le_sqrt hd hn
    let N : ℕ := m ^ d
    let eIdx : Fin N ≃ (Fin d → Fin m) :=
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, N])).symm
    set ε : ℝ := c₀ * (n : ℝ) ^ (-(1 / 2 : ℝ))
    let fHyp : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun τ ↦ sgMixturePDF d m ε (fun idx ↦ τ (eIdx.symm idx))
    have hfHyp_mem : ∀ τ,
        fHyp τ ∈ gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ) := fun τ ↦
      sgMixturePDF_mem_gaussianLocationMixturesOf hd hc₀_pos.le hc₀_le_half hΓ hcond
        hn_pos_nat _
    have hF_props : ∀ g ∈ gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ),
        Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧ ∫ x, g x = 1 := by
      intro g hg
      have hg' := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _ hg
      obtain ⟨hpos, hcont, hint, hone, _, _⟩ := mem_gaussianLocationMixtures_props hg'
      exact ⟨hcont.measurable, fun x ↦ (hpos x).le, hint, hone⟩
    have hε_sq_pi : ε ^ 2 * (2 * Real.pi) ^ d = (16 * (n : ℝ))⁻¹ := by
      have hn_inv : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le,
          show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
      dsimp only [ε]
      rw [mul_pow, hn_inv]
      calc (c₀ ^ 2 * (n : ℝ)⁻¹) * (2 * Real.pi) ^ d
          = (c₀ ^ 2 * (2 * Real.pi) ^ d) * (n : ℝ)⁻¹ := by ring
        _ = (1 / 16 : ℝ) * (n : ℝ)⁻¹ := by rw [hc₀_sq_eq]
        _ = (16 * (n : ℝ))⁻¹ := by ring
    have hsep : ∀ τ τ',
        ENNReal.ofReal ((96 * (n : ℝ))⁻¹ * (hammingDist τ τ' : ℝ)) ≤
          hellingerSqLoss d (fHyp τ) (fHyp τ') := by
      intro τ τ'
      have hham_eq : hammingDist (fun idx ↦ τ (eIdx.symm idx))
          (fun idx ↦ τ' (eIdx.symm idx)) = hammingDist τ τ' := by
        simp only [hammingDist]
        exact Finset.card_bij (fun idx _ ↦ eIdx.symm idx)
          (fun idx hidx ↦ by simpa using hidx)
          (fun _ _ _ _ h ↦ eIdx.symm.injective h)
          (fun j hj ↦ ⟨eIdx j, by simpa using hj, by simp⟩)
      have ⟨hint_quot, hquot_eq⟩ := integral_sgMixturePDF_sub_sq_div_base hc₀_pos.le hc₀_lt_one
        hcond hn_pos_nat (fun idx ↦ τ (eIdx.symm idx)) (fun idx ↦ τ' (eIdx.symm idx))
      have hfτ_mem := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _
        (hfHyp_mem τ)
      have hfτ'_mem := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _
        (hfHyp_mem τ')
      obtain ⟨hτ_pos, _, hτ_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hfτ_mem
      obtain ⟨hτ'_pos, _, hτ'_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hfτ'_mem
      have hint_hel := integrable_sqrt_sub_sqrt_sq (fun x ↦ (hτ_pos x).le)
        (fun x ↦ (hτ'_pos x).le) hτ_int hτ'_int
      rw [hellingerSqLoss_eq_ofReal_integral (fun x ↦ (hτ_pos x).le)
        (fun x ↦ (hτ'_pos x).le) hint_hel]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
          (1 / 6 : ℝ) * ((fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x) ≤
            (Real.sqrt (fHyp τ x) - Real.sqrt (fHyp τ' x)) ^ 2 := fun x ↦ by
        have hbd1 := sgMixturePDF_ge_and_le hc₀_pos.le hc₀_lt_one hcond hn_pos_nat
          (fun idx ↦ τ (eIdx.symm idx)) x
        have hbd2 := sgMixturePDF_ge_and_le hc₀_pos.le hc₀_lt_one hcond hn_pos_nat
          (fun idx ↦ τ' (eIdx.symm idx)) x
        have hf0_pos : 0 < mvGaussianDensityVar d 2 x := mvGaussianDensityVar_pos d (by norm_num) x
        have hsum_sq : (Real.sqrt (fHyp τ x) + Real.sqrt (fHyp τ' x)) ^ 2 ≤
            6 * mvGaussianDensityVar d 2 x := by
          have h1 : (Real.sqrt (fHyp τ x) + Real.sqrt (fHyp τ' x)) ^ 2 ≤
              2 * (Real.sqrt (fHyp τ x) ^ 2 + Real.sqrt (fHyp τ' x) ^ 2) := by
            nlinarith [sq_nonneg (Real.sqrt (fHyp τ x) - Real.sqrt (fHyp τ' x))]
          rw [Real.sq_sqrt (hτ_pos x).le, Real.sq_sqrt (hτ'_pos x).le] at h1
          have h2 : fHyp τ x ≤ (3 / 2 : ℝ) * mvGaussianDensityVar d 2 x :=
            hbd1.2.trans (mul_le_mul_of_nonneg_right (by linarith) hf0_pos.le)
          have h3 : fHyp τ' x ≤ (3 / 2 : ℝ) * mvGaussianDensityVar d 2 x :=
            hbd2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hf0_pos.le)
          linarith
        have hs_pos : 0 < Real.sqrt (fHyp τ x) + Real.sqrt (fHyp τ' x) :=
          add_pos (Real.sqrt_pos.mpr (hτ_pos x)) (Real.sqrt_pos.mpr (hτ'_pos x))
        have hdiff_id : Real.sqrt (fHyp τ x) - Real.sqrt (fHyp τ' x) =
            (fHyp τ x - fHyp τ' x) / (Real.sqrt (fHyp τ x) + Real.sqrt (fHyp τ' x)) := by
          rw [eq_div_iff hs_pos.ne']
          nlinarith [Real.sq_sqrt (hτ_pos x).le, Real.sq_sqrt (hτ'_pos x).le]
        rw [hdiff_id, div_pow,
          show (1 / 6 : ℝ) * ((fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x) =
            (fHyp τ x - fHyp τ' x) ^ 2 / (6 * mvGaussianDensityVar d 2 x) by ring]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hs_pos 2) hsum_sq
      calc (96 * (n : ℝ))⁻¹ * (hammingDist τ τ' : ℝ)
          = (1 / 6 : ℝ) * (ε ^ 2 * (2 * Real.pi) ^ d * (hammingDist τ τ' : ℝ)) := by
              rw [hε_sq_pi]
              ring
        _ = (1 / 6 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin d),
              (fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x := by
              rw [hquot_eq, hham_eq]
        _ = ∫ x : EuclideanSpace ℝ (Fin d),
              (1 / 6 : ℝ) * ((fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x) :=
              (integral_const_mul _ _).symm
        _ ≤ ∫ x : EuclideanSpace ℝ (Fin d),
              (Real.sqrt (fHyp τ x) - Real.sqrt (fHyp τ' x)) ^ 2 :=
              integral_mono (hint_quot.const_mul _) hint_hel hpt
    have hchi : ∀ τ τ', hammingDist τ τ' = 1 →
        chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (fHyp τ x))
          (volume.withDensity fun x ↦ ENNReal.ofReal (fHyp τ' x)) ≤
          ENNReal.ofReal ((8 * (n : ℝ))⁻¹) := by
      intro τ τ' h1
      have hham_eq : hammingDist (fun idx ↦ τ (eIdx.symm idx))
          (fun idx ↦ τ' (eIdx.symm idx)) = 1 := by
        rw [← h1]
        simp only [hammingDist]
        exact Finset.card_bij (fun idx _ ↦ eIdx.symm idx)
          (fun idx hidx ↦ by simpa using hidx)
          (fun _ _ _ _ h ↦ eIdx.symm.injective h)
          (fun j hj ↦ ⟨eIdx j, by simpa using hj, by simp⟩)
      have ⟨hint_quot, hquot_eq⟩ := integral_sgMixturePDF_sub_sq_div_base hc₀_pos.le hc₀_lt_one
        hcond hn_pos_nat (fun idx ↦ τ (eIdx.symm idx)) (fun idx ↦ τ' (eIdx.symm idx))
      have hfτ_mem := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _
        (hfHyp_mem τ)
      have hfτ'_mem := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _
        (hfHyp_mem τ')
      obtain ⟨hτ_pos, hτ_cont, hτ_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hfτ_mem
      obtain ⟨hτ'_pos, hτ'_cont, hτ'_int, _, _, _⟩ := mem_gaussianLocationMixtures_props hfτ'_mem
      rw [chiSqDiv_withDensity_eq hτ_cont.measurable hτ'_cont.measurable
        (fun x ↦ (hτ_pos x).le) hτ'_pos hτ_int hτ'_int]
      have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
          (fHyp τ x - fHyp τ' x) ^ 2 / fHyp τ' x ≤
            2 * ((fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x) := fun x ↦ by
        have hbd := sgMixturePDF_ge_and_le hc₀_pos.le hc₀_lt_one hcond hn_pos_nat
          (fun idx ↦ τ' (eIdx.symm idx)) x
        have hf0_pos : 0 < mvGaussianDensityVar d 2 x := mvGaussianDensityVar_pos d (by norm_num) x
        have hlb : (1 / 2 : ℝ) * mvGaussianDensityVar d 2 x ≤ fHyp τ' x :=
          (mul_le_mul_of_nonneg_right (by linarith) hf0_pos.le).trans hbd.1
        rw [mul_div_assoc', div_le_div_iff₀ (hτ'_pos x) hf0_pos]
        have hmul : (fHyp τ x - fHyp τ' x) ^ 2 * mvGaussianDensityVar d 2 x ≤
            (2 * (fHyp τ x - fHyp τ' x) ^ 2) * fHyp τ' x := by
          calc (fHyp τ x - fHyp τ' x) ^ 2 * mvGaussianDensityVar d 2 x
              = (2 * (fHyp τ x - fHyp τ' x) ^ 2) * ((1 / 2 : ℝ) * mvGaussianDensityVar d 2 x) := by
                ring
            _ ≤ (2 * (fHyp τ x - fHyp τ' x) ^ 2) * fHyp τ' x :=
                mul_le_mul_of_nonneg_left hlb (by positivity)
        exact hmul
      have hint_f : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (fHyp τ x - fHyp τ' x) ^ 2 / fHyp τ' x) volume := by
        refine (hint_quot.const_mul 2).mono' ?_ (.of_forall fun x ↦ ?_)
        · exact (((hτ_cont.measurable.sub hτ'_cont.measurable).pow_const 2).div
            hτ'_cont.measurable).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hτ'_pos x).le)]
          exact hpt x
      rw [← ofReal_integral_eq_lintegral_ofReal hint_f
        (.of_forall fun x ↦ div_nonneg (sq_nonneg _) (hτ'_pos x).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ x : EuclideanSpace ℝ (Fin d), (fHyp τ x - fHyp τ' x) ^ 2 / fHyp τ' x
          ≤ ∫ x : EuclideanSpace ℝ (Fin d),
              2 * ((fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x) :=
            integral_mono hint_f (hint_quot.const_mul 2) hpt
        _ = 2 * ∫ x : EuclideanSpace ℝ (Fin d),
              (fHyp τ x - fHyp τ' x) ^ 2 / mvGaussianDensityVar d 2 x :=
            integral_const_mul 2 _
        _ = 2 * (ε ^ 2 * (2 * Real.pi) ^ d * 1) := by
            rw [hquot_eq, hham_eq, Nat.cast_one]
        _ = (8 * (n : ℝ))⁻¹ := by
            rw [mul_one, hε_sq_pi]
            ring
    have hγ : (3 / 4 : ℝ) ≤ 1 - Real.sqrt ((n : ℝ) / 2 * (8 * (n : ℝ))⁻¹) := by
      have hcancel : (n : ℝ) / 2 * (8 * (n : ℝ))⁻¹ = 1 / 16 := by
        field_simp [hn_pos.ne']
        norm_num
      have hsqrt : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hcancel, hsqrt]
      norm_num
    have hass := assouad_hellingerMinimaxRisk_ge fHyp hfHyp_mem hF_props
      (by positivity) (by positivity) hsep hchi hγ
    refine (ENNReal.ofReal_le_ofReal ?_).trans hass
    have hm_ge : Real.log (n : ℝ) / (16 * (d : ℝ) * Real.log 5) ≤ (m : ℝ) :=
      sgGridSize_ge_log_div hd hn
    have hN_ge : (16 * (d : ℝ) * Real.log 5)⁻¹ ^ d * (Real.log (n : ℝ)) ^ d ≤ (N : ℝ) := by
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      calc (16 * (d : ℝ) * Real.log 5)⁻¹ ^ d * (Real.log (n : ℝ)) ^ d
          = (Real.log (n : ℝ) / (16 * (d : ℝ) * Real.log 5)) ^ d := by
              rw [← mul_pow, div_eq_inv_mul]
        _ ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hm_ge d
        _ = (N : ℝ) := by simp [N]
    calc c₁ * (Real.log (n : ℝ)) ^ d / (n : ℝ)
        = (1 / 1024 : ℝ) * ((16 * (d : ℝ) * Real.log 5)⁻¹ ^ d * (Real.log (n : ℝ)) ^ d) *
            (n : ℝ)⁻¹ := by
          dsimp only [c₁]
          rw [div_eq_mul_inv]
          ring
      _ ≤ (1 / 1024 : ℝ) * (N : ℝ) * (n : ℝ)⁻¹ := by
          have h1 : 0 ≤ (1 / 1024 : ℝ) := by norm_num
          have h2 := mul_le_mul_of_nonneg_left hN_ge h1
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (N : ℝ) / 8 * (96 * (n : ℝ))⁻¹ * (3 / 4 : ℝ) := by
          field_simp [hn_pos.ne']
          ring
  let c_final : ℝ := min ((2 / (N₁ : ℝ)) * c₁) (2 * (d : ℝ))⁻¹
  refine ⟨c_final, by positivity, fun n hn2 Γ hΓ ↦ ?_⟩
  have hΓ_ge : 2 * (d : ℝ) ≤ Γ := by
    have hc_le : c_final ≤ (2 * (d : ℝ))⁻¹ := min_le_right _ _
    have hinv : ((2 * (d : ℝ))⁻¹)⁻¹ ≤ c_final⁻¹ := inv_anti₀ (by positivity) hc_le
    rw [inv_inv] at hinv
    exact hinv.trans hΓ
  have hc_le_2N₁ : c_final ≤ (2 / (N₁ : ℝ)) * c₁ := min_le_left _ _
  have h2N₁_le1 : 2 / (N₁ : ℝ) ≤ 1 := by
    rw [div_le_one hN₁_pos]
    exact_mod_cast hN₁_ge2
  by_cases hn_ge : N₁ ≤ n
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hlarge n hn_ge Γ hΓ_ge)
    have hc_le_c₁ : c_final ≤ c₁ := hc_le_2N₁.trans (mul_le_of_le_one_left hc₁_pos.le h2N₁_le1)
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc_le_c₁ (pow_nonneg hlogn_nn d)) (Nat.cast_nonneg n)
  · have hn_le : n ≤ N₁ := le_of_not_ge hn_ge
    have hanti := hellingerMinimaxRisk_antitone (d := d) hn_le
      (F := gaussianLocationMixturesOf d (subGaussianMixingMeasures d Γ)) fun g hg ↦ by
        have hg' := gaussianLocationMixturesOf_subset_gaussianLocationMixtures d _ hg
        obtain ⟨hpos, hcont, hint, hone, _, _⟩ := mem_gaussianLocationMixtures_props hg'
        exact ⟨hcont.measurable, fun x ↦ (hpos x).le, hint, hone⟩
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hlarge N₁ le_rfl Γ hΓ_ge).trans hanti)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hn_le_N₁ : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hn_le
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₁ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) hn_le_N₁
    have hpow_le : (Real.log (n : ℝ)) ^ d ≤ (Real.log (N₁ : ℝ)) ^ d :=
      pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog_le d
    have hdiv_le : (Real.log (n : ℝ)) ^ d / (n : ℝ) ≤ (Real.log (N₁ : ℝ)) ^ d / 2 :=
      div_le_div₀ (pow_nonneg (Real.log_natCast_nonneg N₁) d) hpow_le
        (by norm_num) hn_ge2
    calc c_final * (Real.log (n : ℝ)) ^ d / (n : ℝ)
        = c_final * ((Real.log (n : ℝ)) ^ d / (n : ℝ)) := by ring
      _ ≤ ((2 / (N₁ : ℝ)) * c₁) * ((Real.log (N₁ : ℝ)) ^ d / 2) :=
          mul_le_mul hc_le_2N₁ hdiv_le (by positivity) (by positivity)
      _ = c₁ * (Real.log (N₁ : ℝ)) ^ d / (N₁ : ℝ) := by
          field_simp [hN₁_pos.ne']

end SubGaussianLowerBound

end Papers.arxiv_2012_00444
