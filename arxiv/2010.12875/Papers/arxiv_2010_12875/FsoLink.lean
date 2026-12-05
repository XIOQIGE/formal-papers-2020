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
public import Papers.arxiv_2010_12875.FsoDistSq
public import Papers.arxiv_2010_12875.FsoMeijerG

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# FSO High-SNR Asymptotic Coverage and Diversity Order (Section III-B–C)

Formalizes the simple-pole Mellin–Barnes residue expansion of the exact FSO channel-gain Meijer-$G$
kernel `fsoMeijerG3124Kernel` at $s = -\omega^2, -\alpha, -\beta$ (Theorem 2, Eq. (18)), the
genuine small-argument asymptotic equivalence between `fsoMeijerG3124` and `fsoAsympKernelSum`
proved via probabilistic dominated convergence, the resulting high-SNR asymptotic coverage
probability ratios for both `fsoCovProbApprox` and `fsoCovProbExact`, and the exact diversity
orders with respect to both optical SNR $\bar{\gamma}_{\mathrm{opt}} = P_{\rm S}/\sqrt{N_{\rm F}}$
and electrical SNR $\bar{\gamma} = P_{\rm S}^2/N_{\rm F}$ (Corollary 1, Eq. (19)) in
`arXiv:2010.12875v2`.

## Main declarations

* `fsoMeijerG3124Kernel_residue_terms`: proves that the three additive terms in `fsoAsympKernelSum`
  and `fsoAsympCovProb` are the exact simple-pole residues of
  `fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s)` at $s = -\omega^2, -\alpha, -\beta$
  (Theorem 2, Eq. (18)).
* `fsoMeijerG3124_asymp_ratio_tendsto_one`: proves `fsoMeijerG3124 ω α β z / fsoAsympKernelSum
  ω α β z → 1` as `z → 0⁺` for pairwise distinct `ω ^ 2, α, β > 0` (Theorem 2, Eq. (18)).
* `fsoCovProbApprox_asymp_ratio_tendsto_one_optical`,
  `fsoCovProbApprox_asymp_ratio_tendsto_one_electrical`,
  `fsoCovProbExact_asymp_ratio_tendsto_one_optical`,
  `fsoCovProbExact_asymp_ratio_tendsto_one_electrical`: high-SNR asymptotic outage ratios tending
  to `1` for both quadrature (`fsoCovProbApprox`) and exact-integral (`fsoCovProbExact`) FSO
  coverage probabilities (Theorem 2, Eq. (18)).
* `fsoDiversityOrder_optical_eq`, `fsoDiversityOrder_electrical_eq`,
  `fsoDiversityOrder_approx_optical_eq`, `fsoDiversityOrder_approx_electrical_eq`,
  `fsoDiversityOrder_exact_optical_eq`, `fsoDiversityOrder_exact_electrical_eq`: optical-SNR
  diversity order $\min\{\omega^2, \alpha, \beta\}$ and electrical-SNR diversity order
  $\frac{1}{2}\min\{\omega^2, \alpha, \beta\}$ for `fsoAsympCovProb`, `fsoCovProbApprox`, and
  `fsoCovProbExact` (Corollary 1, Eq. (19)).

## Source correspondence

* `single.tex` (`arXiv:2010.12875v2`, Section III-B `\label{cpopasym}` Theorem 2 Eq. (18),
  and Section III-C `\label{diversity}` Eq. (19) and Corollary 1).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval Real Topology

namespace Papers.arxiv_2010_12875

private lemma fsoMeijerG3124Kernel_swap (ω α β : ℝ) (s : ℂ) :
    fsoMeijerG3124Kernel ω β α s = fsoMeijerG3124Kernel ω α β s := by
  simp only [fsoMeijerG3124Kernel_apply]; ring

private lemma tendsto_gamma_shift {c r : ℝ} {s₀ : ℂ} (heq : (c : ℂ) + s₀ = (r : ℂ))
    (hr : ∀ n : ℕ, r ≠ -(n : ℝ)) :
    Tendsto (fun s : ℂ ↦ Complex.Gamma ((c : ℂ) + s)) (𝓝[≠] s₀) (𝓝 (Real.Gamma r : ℂ)) := by
  have hdiff := Complex.differentiableAt_Gamma (r : ℂ) fun n ↦ by exact_mod_cast hr n
  have hcont : Continuous fun s : ℂ ↦ (c : ℂ) + s := by fun_prop
  rw [← Complex.Gamma_ofReal]
  exact hdiff.continuousAt.tendsto.comp
    (heq ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_gamma_sub {c r : ℝ} {s₀ : ℂ} (heq : (c : ℂ) - s₀ = (r : ℂ))
    (hr : ∀ n : ℕ, r ≠ -(n : ℝ)) :
    Tendsto (fun s : ℂ ↦ Complex.Gamma ((c : ℂ) - s)) (𝓝[≠] s₀) (𝓝 (Real.Gamma r : ℂ)) := by
  have hdiff := Complex.differentiableAt_Gamma (r : ℂ) fun n ↦ by exact_mod_cast hr n
  have hcont : Continuous fun s : ℂ ↦ (c : ℂ) - s := by fun_prop
  rw [← Complex.Gamma_ofReal]
  exact hdiff.continuousAt.tendsto.comp
    (heq ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private lemma tendsto_cpow_neg {z α : ℝ} {s₀ : ℂ} (hz : 0 < z) (heq : -s₀ = (α : ℂ)) :
    Tendsto (fun s : ℂ ↦ (z : ℂ) ^ (-s)) (𝓝[≠] s₀) (𝓝 ((z ^ α : ℝ) : ℂ)) := by
  have hcont : Continuous fun s : ℂ ↦ (z : ℂ) ^ (-s) :=
    Continuous.const_cpow continuous_neg (Or.inl (Complex.ofReal_ne_zero.mpr hz.ne'))
  have hval : (z : ℂ) ^ (-s₀) = ((z ^ α : ℝ) : ℂ) := by
    rw [heq, ← Complex.ofReal_cpow hz.le]
  exact hval ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma fsoMeijerG3124Kernel_residue_alpha {ω α β z : ℝ}
    (hα : 0 < α) (hz : 0 < z)
    (hωα : ∀ n : ℕ, ω ^ 2 - α ≠ -(n : ℝ))
    (hβα : ∀ n : ℕ, β - α ≠ -(n : ℝ)) :
    Tendsto (fun s : ℂ ↦ (s + (α : ℝ)) * fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s))
      (𝓝[≠] (-(α : ℝ) : ℂ))
      (𝓝 (((z ^ α * (Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
        (α * Real.Gamma (ω ^ 2 + 1 - α))) : ℝ) : ℂ))) := by
  let s₀ : ℂ := -(α : ℝ)
  have hev :
      (fun s : ℂ ↦ (s + (α : ℝ)) * fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s)) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦
        (Complex.Gamma ((ω ^ 2 : ℝ) + s) * Complex.Gamma ((α : ℝ) + s + 1) *
          Complex.Gamma ((β : ℝ) + s) * Complex.Gamma ((0 : ℝ) - s) /
          (Complex.Gamma ((ω ^ 2 + 1 : ℝ) + s) * Complex.Gamma ((1 : ℝ) - s))) *
          (z : ℂ) ^ (-s) := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards with s hs_ne
    rw [mem_compl_singleton_iff] at hs_ne
    have hαs : (α : ℝ) + s ≠ 0 := fun h ↦ hs_ne (by dsimp [s₀]; linear_combination h)
    have hzero : (0 : ℝ) - s = -s := by simp
    have h1s : (1 : ℝ) - s = -s + 1 := by simp [sub_eq_neg_add]
    rw [fsoMeijerG3124Kernel_apply, Complex.Gamma_add_one ((α : ℝ) + s) hαs, hzero, h1s]
    ring_nf
  rw [tendsto_congr' hev]
  have hωα1 : ∀ n : ℕ, ω ^ 2 + 1 - α ≠ -(n : ℝ) := fun n h ↦ hωα (n + 1) (by push_cast; linarith)
  have hpos_ne : ∀ {r : ℝ}, 0 < r → ∀ n : ℕ, r ≠ -(n : ℝ) := fun hr n h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 := tendsto_gamma_shift (c := ω ^ 2) (r := ω ^ 2 - α) (s₀ := s₀)
    (by dsimp [s₀]; push_cast; ring) hωα
  have h2 : Tendsto (fun s : ℂ ↦ Complex.Gamma ((α : ℝ) + s + 1))
      (𝓝[≠] s₀) (𝓝 (Real.Gamma 1 : ℂ)) := by
    have h1' := tendsto_gamma_shift (c := α + 1) (r := 1) (s₀ := s₀)
      (by dsimp [s₀]; push_cast; ring) (hpos_ne zero_lt_one)
    convert h1' using 2 with s
    congr 1; push_cast; ring
  have h3 := tendsto_gamma_shift (c := β) (r := β - α) (s₀ := s₀)
    (by dsimp [s₀]; push_cast; ring) hβα
  have h4 := tendsto_gamma_sub (c := 0) (r := α) (s₀ := s₀)
    (by dsimp [s₀]; ring) (hpos_ne hα)
  have h5 := tendsto_gamma_shift (c := ω ^ 2 + 1) (r := ω ^ 2 + 1 - α) (s₀ := s₀)
    (by dsimp [s₀]; push_cast; ring) hωα1
  have h6 := tendsto_gamma_sub (c := 1) (r := 1 + α) (s₀ := s₀)
    (by dsimp [s₀]; push_cast; ring) (hpos_ne (by linarith))
  have hden_ne : (Real.Gamma (ω ^ 2 + 1 - α) : ℂ) * (Real.Gamma (1 + α) : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.Gamma_ne_zero hωα1))
      (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne')
  have hlim := (((h1.mul h2).mul h3).mul h4).div (h5.mul h6) hden_ne |>.mul
    (tendsto_cpow_neg hz (neg_neg (α : ℂ)))
  have hval :
      ((Real.Gamma (ω ^ 2 - α) : ℂ) * (Real.Gamma 1 : ℂ) * (Real.Gamma (β - α) : ℂ) *
        (Real.Gamma α : ℂ) / ((Real.Gamma (ω ^ 2 + 1 - α) : ℂ) * (Real.Gamma (1 + α) : ℂ))) *
        ((z ^ α : ℝ) : ℂ) =
      (((z ^ α * (Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
        (α * Real.Gamma (ω ^ 2 + 1 - α))) : ℝ) : ℂ)) := by
    have hgam1α : Real.Gamma (1 + α) = α * Real.Gamma α := by
      rw [add_comm, Real.Gamma_add_one hα.ne']
    have hgamα_ne : (Real.Gamma α : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'
    push_cast [Real.Gamma_one, hgam1α]; field_simp
  exact hval ▸ hlim

/-- The three additive terms in `fsoAsympKernelSum` and `fsoAsympCovProb` are the exact leading
simple-pole residues of `fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s)` at
$s = -\omega^2, -\alpha, -\beta$ (Theorem 2, Eq. (18)). -/
theorem fsoMeijerG3124Kernel_residue_terms {ω α β z : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hz : 0 < z)
    (hωα : ∀ n : ℕ, ω ^ 2 - α ≠ -(n : ℝ))
    (hωβ : ∀ n : ℕ, ω ^ 2 - β ≠ -(n : ℝ))
    (hαω : ∀ n : ℕ, α - ω ^ 2 ≠ -(n : ℝ))
    (hαβ : ∀ n : ℕ, α - β ≠ -(n : ℝ))
    (hβω : ∀ n : ℕ, β - ω ^ 2 ≠ -(n : ℝ))
    (hβα : ∀ n : ℕ, β - α ≠ -(n : ℝ)) :
    Tendsto (fun s : ℂ ↦ (s + (ω ^ 2 : ℝ)) * fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s))
      (𝓝[≠] (-(ω ^ 2 : ℝ) : ℂ))
      (𝓝 (((z ^ (ω ^ 2) * (Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2) : ℝ) : ℂ))) ∧
    Tendsto (fun s : ℂ ↦ (s + (α : ℝ)) * fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s))
      (𝓝[≠] (-(α : ℝ) : ℂ))
      (𝓝 (((z ^ α * (Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
        (α * Real.Gamma (ω ^ 2 + 1 - α))) : ℝ) : ℂ))) ∧
    Tendsto (fun s : ℂ ↦ (s + (β : ℝ)) * fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s))
      (𝓝[≠] (-(β : ℝ) : ℂ))
      (𝓝 (((z ^ β * (Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) /
        (β * Real.Gamma (ω ^ 2 + 1 - β))) : ℝ) : ℂ))) := by
  refine ⟨?_, fsoMeijerG3124Kernel_residue_alpha hα hz hωα hβα, ?_⟩
  · let s₀ : ℂ := -(ω ^ 2 : ℝ)
    have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hω
    have hev :
        (fun s : ℂ ↦ (s + (ω ^ 2 : ℝ)) * fsoMeijerG3124Kernel ω α β s * (z : ℂ) ^ (-s)) =ᶠ[𝓝[≠] s₀]
        fun s : ℂ ↦
          (Complex.Gamma ((ω ^ 2 : ℝ) + s + 1) * Complex.Gamma ((α : ℝ) + s) *
            Complex.Gamma ((β : ℝ) + s) * Complex.Gamma ((0 : ℝ) - s) /
            (Complex.Gamma ((ω ^ 2 + 1 : ℝ) + s) * Complex.Gamma ((1 : ℝ) - s))) *
            (z : ℂ) ^ (-s) := by
      rw [eventuallyEq_nhdsWithin_iff]; filter_upwards with s hs_ne
      rw [mem_compl_singleton_iff] at hs_ne
      have hωs : (ω ^ 2 : ℝ) + s ≠ 0 := fun h ↦ hs_ne (by dsimp [s₀]; linear_combination h)
      rw [fsoMeijerG3124Kernel_apply, Complex.Gamma_add_one ((ω ^ 2 : ℝ) + s) hωs,
        show (0 : ℝ) - s = -s by simp, (show (1 : ℝ) - s = -s + 1 by simp [sub_eq_neg_add])]
      ring_nf
    rw [tendsto_congr' hev]
    have hpos_ne : ∀ {r : ℝ}, 0 < r → ∀ n : ℕ, r ≠ -(n : ℝ) := fun hr n h ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h5 := tendsto_gamma_shift (c := ω ^ 2 + 1) (r := 1) (s₀ := s₀)
      (by dsimp [s₀]; push_cast; ring) (hpos_ne zero_lt_one)
    have h1 : Tendsto (fun s : ℂ ↦ Complex.Gamma ((ω ^ 2 : ℝ) + s + 1))
        (𝓝[≠] s₀) (𝓝 (Real.Gamma 1 : ℂ)) := by
      convert h5 using 2 with s; congr 1; push_cast; ring
    have h2 := tendsto_gamma_shift (c := α) (r := α - ω ^ 2) (s₀ := s₀)
      (by dsimp [s₀]; push_cast; ring) hαω
    have h3 := tendsto_gamma_shift (c := β) (r := β - ω ^ 2) (s₀ := s₀)
      (by dsimp [s₀]; push_cast; ring) hβω
    have h4 := tendsto_gamma_sub (c := 0) (r := ω ^ 2) (s₀ := s₀)
      (by dsimp [s₀]; push_cast; ring) (hpos_ne hω2_pos)
    have h6 := tendsto_gamma_sub (c := 1) (r := 1 + ω ^ 2) (s₀ := s₀)
      (by dsimp [s₀]; push_cast; ring) (hpos_ne (by linarith))
    have hden_ne : (Real.Gamma 1 : ℂ) * (Real.Gamma (1 + ω ^ 2) : ℂ) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos zero_lt_one).ne')
        (Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne')
    have hlim := (((h1.mul h2).mul h3).mul h4).div (h5.mul h6) hden_ne |>.mul
      (tendsto_cpow_neg hz (neg_neg ((ω ^ 2 : ℝ) : ℂ)))
    have hval : ((Real.Gamma 1 : ℂ) * (Real.Gamma (α - ω ^ 2) : ℂ) * (Real.Gamma (β - ω ^ 2) : ℂ) *
        (Real.Gamma (ω ^ 2) : ℂ) / ((Real.Gamma 1 : ℂ) * (Real.Gamma (1 + ω ^ 2) : ℂ))) *
        ((z ^ (ω ^ 2) : ℝ) : ℂ) =
      (((z ^ (ω ^ 2) * (Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2) : ℝ) : ℂ)) := by
      have hgam1ω : Real.Gamma (1 + ω ^ 2) = ω ^ 2 * Real.Gamma (ω ^ 2) := by
        rw [add_comm, Real.Gamma_add_one hω2_pos.ne']
      have := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hω2_pos).ne'
      push_cast [Real.Gamma_one, hgam1ω]; field_simp
    exact hval ▸ hlim
  · simpa only [fsoMeijerG3124Kernel_swap] using fsoMeijerG3124Kernel_residue_alpha hβ hz hωβ hαβ

private def fsoDominantCoeff (ω α β : ℝ) : ℝ :=
  let p := min (ω ^ 2) (min α β)
  (if ω ^ 2 = p then Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2 else 0) +
    (if α = p then
      Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) / (α * Real.Gamma (ω ^ 2 + 1 - α)) else 0) +
    (if β = p then
      Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) / (β * Real.Gamma (ω ^ 2 + 1 - β)) else 0)

private lemma fso_asymp_dominant_coeff_pos {ω α β : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    0 < fsoDominantCoeff ω α β := by
  dsimp [fsoDominantCoeff]
  set p : ℝ := min (ω ^ 2) (min α β)
  rcases le_total (ω ^ 2) (min α β) with h1 | h1
  · have hp : p = ω ^ 2 := min_eq_left h1
    have hlt_α : ω ^ 2 < α := lt_of_le_of_ne (le_trans h1 (min_le_left _ _)) hωα
    have hlt_β : ω ^ 2 < β := lt_of_le_of_ne (le_trans h1 (min_le_right _ _)) hωβ
    rw [ite_eq_left_iff.mpr fun h ↦ (h hp.symm).elim, ite_eq_right_iff.mpr fun h ↦ by linarith,
      ite_eq_right_iff.mpr fun h ↦ by linarith, add_zero, add_zero]
    have := Real.Gamma_pos_of_pos (sub_pos.mpr hlt_α)
    have := Real.Gamma_pos_of_pos (sub_pos.mpr hlt_β); positivity
  · have hp_min : p = min α β := min_eq_right h1
    rcases le_total α β with h2 | h2
    · have hp : p = α := hp_min.trans (min_eq_left h2)
      have hlt_ω : α < ω ^ 2 := lt_of_le_of_ne (hp_min.symm.trans hp ▸ h1) hωα.symm
      have hlt_β : α < β := lt_of_le_of_ne h2 hαβ
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ (h hp.symm).elim,
        ite_eq_right_iff.mpr fun h ↦ by linarith, zero_add, add_zero]
      have := Real.Gamma_pos_of_pos (sub_pos.mpr hlt_ω)
      have := Real.Gamma_pos_of_pos (sub_pos.mpr hlt_β)
      have := Real.Gamma_pos_of_pos (by linarith : 0 < ω ^ 2 + 1 - α); positivity
    · have hp : p = β := hp_min.trans (min_eq_right h2)
      have hlt_ω : β < ω ^ 2 := lt_of_le_of_ne (hp_min.symm.trans hp ▸ h1) hωβ.symm
      have hlt_α : β < α := lt_of_le_of_ne h2 hαβ.symm
      rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_left_iff.mpr fun h ↦ (h hp.symm).elim, zero_add, zero_add]
      have := Real.Gamma_pos_of_pos (sub_pos.mpr hlt_ω)
      have := Real.Gamma_pos_of_pos (sub_pos.mpr hlt_α)
      have := Real.Gamma_pos_of_pos (by linarith : 0 < ω ^ 2 + 1 - β); positivity

/-! ### 2. Probabilistic Small-Argument Asymptotics of `fsoMeijerG3124` (Theorem 2, Eq. (18)) -/

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ProbabilityTheory.IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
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
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro s t _ _
  have h1 : (fun q : (α × β) × γ ↦ q.1.1) ⁻¹' s = (s ×ˢ (univ : Set β)) ×ˢ (univ : Set γ) := by
    ext ⟨⟨a, b⟩, c⟩; simp
  have h2 : (fun q : (α × β) × γ ↦ q.1.2) ⁻¹' t = ((univ : Set α) ×ˢ t) ×ˢ (univ : Set γ) := by
    ext ⟨⟨a, b⟩, c⟩; simp
  have h12 : ((fun q : (α × β) × γ ↦ q.1.1) ⁻¹' s) ∩ ((fun q : (α × β) × γ ↦ q.1.2) ⁻¹' t) =
      (s ×ˢ t) ×ˢ (univ : Set γ) := by ext ⟨⟨a, b⟩, c⟩; simp
  rw [h12, h1, h2, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, measure_univ, mul_one, mul_one, one_mul, mul_one, mul_one]

private lemma hasLaw_inv_mul_gamma {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {f : Ω₀ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : ProbabilityTheory.HasLaw f (ProbabilityTheory.gammaMeasure a 1) μ) :
    ProbabilityTheory.HasLaw (fun q ↦ a⁻¹ * f q) (ProbabilityTheory.gammaMeasure a a) μ := by
  refine ⟨(measurable_const_mul a⁻¹).aemeasurable.comp_aemeasurable hf.aemeasurable, ?_⟩
  change Measure.map ((fun t : ℝ ↦ a⁻¹ * t) ∘ f) μ = _
  rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hf.aemeasurable,
    hf.map_eq, TauCeti.Probability.gammaMeasure_map_const_mul (inv_pos.mpr ha),
    div_inv_eq_mul, one_mul]

private lemma fsoMeijerG3124_eq_prob_prod {ω α β z : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hz : 0 < z) :
    let μ := ((ProbabilityTheory.gammaMeasure α 1).prod
      (ProbabilityTheory.gammaMeasure β 1)).prod (pointingErrorMeasure 1 ω)
    fsoMeijerG3124 ω α β z =
      (Real.Gamma α * Real.Gamma β / ω ^ 2) * μ.real {q | q.1.1 * q.1.2 * q.2 ≤ z} := by
  intro μ
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have := isProbabilityMeasure_pointingErrorMeasure zero_lt_one hω
  let X₁ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ α⁻¹ * q.1.1
  let X₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ β⁻¹ * q.1.2
  have hX₁_law : ProbabilityTheory.HasLaw X₁ (ProbabilityTheory.gammaMeasure α α) μ :=
    hasLaw_inv_mul_gamma hα (measurePreserving_fst.comp measurePreserving_fst).hasLaw
  have hX₂_law : ProbabilityTheory.HasLaw X₂ (ProbabilityTheory.gammaMeasure β β) μ :=
    hasLaw_inv_mul_gamma hβ (measurePreserving_snd.comp measurePreserving_fst).hasLaw
  have h12 : ProbabilityTheory.IndepFun X₁ X₂ μ :=
    (indepFun_fst_fst_snd_prod _ _ _).comp (measurable_const_mul α⁻¹) (measurable_const_mul β⁻¹)
  have h12p : ProbabilityTheory.IndepFun (fun q ↦ (X₁ q, X₂ q)) (fun q ↦ q.2) μ :=
    (indepFun_fst_snd_prod _ _).comp
      (((measurable_const_mul α⁻¹).comp measurable_fst).prodMk
        ((measurable_const_mul β⁻¹).comp measurable_snd)) measurable_id
  have hcdf := fsoChannelGain_cdf_eq_meijerG h12 h12p hX₁_law hX₂_law measurePreserving_snd.hasLaw
    zero_lt_one zero_lt_one hω hα hβ (div_pos hz (mul_pos hα hβ))
  have hevent : μ.real {e | 1 * X₁ e * X₂ e * e.2 ≤ z / (α * β)} =
      μ.real {q | q.1.1 * q.1.2 * q.2 ≤ z} := by
    refine measureReal_congr (Eventually.of_forall fun q ↦ ?_)
    simp only [mem_ofPred_eq, X₁, X₂]
    rw [show 1 * (α⁻¹ * q.1.1) * (β⁻¹ * q.1.2) * q.2 = q.1.1 * q.1.2 * q.2 / (α * β) by ring]
    exact div_le_div_iff_of_pos_right (mul_pos hα hβ)
  rw [hevent, fsoChannelGainCDF_def,
    show α * β / (1 * 1) * (z / (α * β)) = z by field_simp] at hcdf
  have hΓα := (Real.Gamma_pos_of_pos hα).ne'; have hΓβ := (Real.Gamma_pos_of_pos hβ).ne'
  have hω2 := (sq_pos_of_pos hω).ne'
  rw [hcdf]; field_simp

private lemma fsoMeijerG3124_swap {ω α β z : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hz : 0 < z) :
    fsoMeijerG3124 ω β α z = fsoMeijerG3124 ω α β z := by
  rw [fsoMeijerG3124_eq_prob_prod hω hβ hα hz, fsoMeijerG3124_eq_prob_prod hω hα hβ hz]
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have := isProbabilityMeasure_pointingErrorMeasure zero_lt_one hω
  have hmp : MeasurePreserving (Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ))
      (((ProbabilityTheory.gammaMeasure β 1).prod (ProbabilityTheory.gammaMeasure α 1)).prod
        (pointingErrorMeasure 1 ω))
      (((ProbabilityTheory.gammaMeasure α 1).prod (ProbabilityTheory.gammaMeasure β 1)).prod
        (pointingErrorMeasure 1 ω)) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  let S : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 * q.1.2 * q.2 ≤ z}
  have hS_meas : MeasurableSet S := measurableSet_le (((measurable_fst.comp measurable_fst).mul
    (measurable_snd.comp measurable_fst)).mul measurable_snd) measurable_const
  have hpre : Prod.map (Prod.swap : ℝ × ℝ → ℝ × ℝ) (id : ℝ → ℝ) ⁻¹' S = S := by
    ext ⟨⟨u, v⟩, w⟩; simp only [mem_preimage, Prod.map_apply, Prod.swap_prod_mk, id_eq, S,
      mem_ofPred_eq]; rw [mul_comm v u]
  rw [mul_comm (Real.Gamma β) (Real.Gamma α)]
  refine congr_arg _ ?_
  rw [Measure.real_def, Measure.real_def]
  exact congr_arg ENNReal.toReal (by rw [← hmp.measure_preimage hS_meas.nullMeasurableSet, hpre])

private lemma fsoMeijerG3124_measurable {ω α β : ℝ} (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) :
    Measurable (fsoMeijerG3124 ω α β) := by
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have := isProbabilityMeasure_pointingErrorMeasure zero_lt_one hω
  refine Monotone.measurable fun z₁ z₂ hle ↦ ?_
  have hcoeff : 0 ≤ Real.Gamma α * Real.Gamma β / ω ^ 2 := by
    have := Real.Gamma_pos_of_pos hα; have := Real.Gamma_pos_of_pos hβ; positivity
  rcases le_or_gt z₂ 0 with hz₂ | hz₂
  · rw [fsoMeijerG3124_def, fsoMeijerG3124_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 (not_lt.mpr (hle.trans hz₂)),
      ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 (not_lt.mpr hz₂)]
  · rcases le_or_gt z₁ 0 with hz₁ | hz₁
    · rw [fsoMeijerG3124_def, ite_eq_right_iff.mpr fun h ↦ absurd h.2.2.2 (not_lt.mpr hz₁),
        fsoMeijerG3124_eq_prob_prod hω hα hβ hz₂]
      exact mul_nonneg hcoeff measureReal_nonneg
    · rw [fsoMeijerG3124_eq_prob_prod hω hα hβ hz₁, fsoMeijerG3124_eq_prob_prod hω hα hβ hz₂]
      exact mul_le_mul_of_nonneg_left (measureReal_mono fun _ hq ↦ le_trans hq hle) hcoeff

private lemma pointingErrorMeasure_one_Iic {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    pointingErrorMeasure 1 ω (Iic t) = ENNReal.ofReal (min 1 (t ^ (ω ^ 2))) := by
  have : IsProbabilityMeasure (pointingErrorMeasure 1 ω) :=
    isProbabilityMeasure_pointingErrorMeasure zero_lt_one hω
  rw [pointingErrorMeasure_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rcases le_or_gt 1 t with h1t | ht1
  · have hinter : Iic t ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 :=
      inter_eq_right.mpr fun w hw ↦ hw.2.le.trans h1t
    rw [hinter, ← Measure.restrict_univ (μ := volume.restrict (Ioo (0 : ℝ) 1)),
      ← withDensity_apply _ MeasurableSet.univ, ← pointingErrorMeasure_def, measure_univ,
      min_eq_left (Real.one_le_rpow h1t (sq_nonneg ω)), ENNReal.ofReal_one]
  · have hinter : Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 t := by
      ext w; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt ht1⟩⟩
    rw [hinter]
    have hpdf_eq : ∀ w ∈ Ioc (0 : ℝ) t, pointingErrorPDF 1 ω w = ω ^ 2 * w ^ (ω ^ 2 - 1) := by
      intro w hw
      rw [pointingErrorPDF_of_mem hw.1 (hw.2.trans_lt ht1), Real.one_rpow, div_one]
    have hint_pow : IntegrableOn (fun w : ℝ ↦ ω ^ 2 * w ^ (ω ^ 2 - 1)) (Ioc 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (r := ω ^ 2 - 1)
          (by linarith [sq_pos_of_pos hω]))).const_mul _
    have hint_pdf : IntegrableOn (pointingErrorPDF 1 ω) (Ioc 0 t) :=
      hint_pow.congr_fun (fun w hw ↦ (hpdf_eq w hw).symm) measurableSet_Ioc
    have hnn : ∀ᵐ w ∂volume.restrict (Ioc (0 : ℝ) t), 0 ≤ pointingErrorPDF 1 ω w := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun w hw ↦ ?_
      rw [hpdf_eq w hw]
      exact mul_nonneg (sq_nonneg ω) (Real.rpow_nonneg hw.1.le _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pdf hnn,
      setIntegral_congr_fun measurableSet_Ioc hpdf_eq, integral_const_mul,
      ← intervalIntegral.integral_of_le ht.le,
      integral_rpow (Or.inl (by linarith [sq_pos_of_pos hω])),
      show ω ^ 2 - 1 + 1 = ω ^ 2 by ring, Real.zero_rpow (sq_pos_of_pos hω).ne', sub_zero,
      mul_div_cancel₀ _ (sq_pos_of_pos hω).ne',
      min_eq_right (Real.rpow_le_one ht.le ht1.le (sq_nonneg ω))]

private lemma integrable_and_integral_rpow_pointingErrorMeasure_one {ω q : ℝ}
    (_hω : 0 < ω) (hq : 0 < ω ^ 2 + q) :
    Integrable (fun w : ℝ ↦ w ^ q) (pointingErrorMeasure 1 ω) ∧
      ∫ w : ℝ, w ^ q ∂pointingErrorMeasure 1 ω = ω ^ 2 / (ω ^ 2 + q) := by
  have hmeas_pdf : Measurable (pointingErrorPDF 1 ω) := by
    rw [show pointingErrorPDF 1 ω = fun y ↦
        if 0 < y ∧ y < 1 then (ω ^ 2 / (1 : ℝ) ^ (ω ^ 2)) * y ^ (ω ^ 2 - 1) else 0 from
      funext (pointingErrorPDF_def 1 ω)]
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
      (measurable_const.mul (measurable_id.pow_const _)) measurable_const
  have hnn_pdf : ∀ w : ℝ, 0 ≤ pointingErrorPDF 1 ω w := fun w ↦ by
    by_cases hw : 0 < w ∧ w < 1
    · rw [pointingErrorPDF_of_mem hw.1 hw.2, Real.one_rpow, div_one]
      exact mul_nonneg (sq_nonneg ω) (Real.rpow_nonneg hw.1.le _)
    · rw [pointingErrorPDF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hw]
  have hfun_eq : ∀ w ∈ Ioo (0 : ℝ) 1,
      pointingErrorPDF 1 ω w * w ^ q = ω ^ 2 * w ^ (ω ^ 2 + q - 1) := by
    intro w hw
    rw [pointingErrorPDF_of_mem hw.1 hw.2, Real.one_rpow, div_one, mul_assoc,
      ← Real.rpow_add hw.1]
    congr 2; ring
  have hint_pow_Ioc : IntegrableOn (fun w : ℝ ↦ ω ^ 2 * w ^ (ω ^ 2 + q - 1)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := ω ^ 2 + q - 1) (by linarith))).const_mul _
  have hint_pow : IntegrableOn (fun w : ℝ ↦ ω ^ 2 * w ^ (ω ^ 2 + q - 1)) (Ioo 0 1) :=
    IntegrableOn.congr_set_ae hint_pow_Ioc Ioo_ae_eq_Ioc
  refine ⟨?_, ?_⟩
  · rw [pointingErrorMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
      hmeas_pdf.aemeasurable (Eventually.of_forall hnn_pdf)]
    exact hint_pow.congr_fun (fun w hw ↦ (hfun_eq w hw).symm) measurableSet_Ioo
  · rw [pointingErrorMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
      hmeas_pdf.aemeasurable (Eventually.of_forall hnn_pdf)]
    simp only [smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo hfun_eq, integral_const_mul,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), show ω ^ 2 + q - 1 + 1 = ω ^ 2 + q by ring,
      Real.one_rpow, Real.zero_rpow hq.ne', sub_zero]
    ring

private lemma gammaMeasure_one_Iic_bounds {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    (α * Real.Gamma α)⁻¹ * Real.exp (-t) ≤
        (ProbabilityTheory.gammaMeasure α 1).real (Iic t) / t ^ α ∧
      (ProbabilityTheory.gammaMeasure α 1).real (Iic t) / t ^ α ≤ (α * Real.Gamma α)⁻¹ := by
  have hmeas_eq : (ProbabilityTheory.gammaMeasure α 1).real (Iic t) =
      (Real.Gamma α)⁻¹ * ∫ x in Ioc (0 : ℝ) t, x ^ (α - 1) * Real.exp (-x) := by
    rw [← integral_indicator_one measurableSet_Iic,
      TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hα zero_lt_one]
    have hcongr : (fun x : ℝ ↦
        ((1 : ℝ) ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(1 * x))) •
          (Iic t).indicator (1 : ℝ → ℝ) x) =
        (Iic t).indicator (fun x : ℝ ↦ (Real.Gamma α)⁻¹ * (x ^ (α - 1) * Real.exp (-x))) := by
      ext x
      by_cases hx : x ∈ Iic t
      · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one,
          Real.one_rpow, one_div, one_mul, mul_assoc]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
    rw [hcongr, MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,
      show Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t by ext x; simp [and_comm], integral_const_mul]
  have hint_pow : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := α - 1) (by linarith))
  have hint_exp : IntegrableOn (fun x : ℝ ↦ x ^ (α - 1) * Real.exp (-x)) (Ioc 0 t) := by
    refine hint_pow.mono' ?_ ?_
    · exact ((measurable_id.pow_const (α - 1)).mul
        (Real.continuous_exp.measurable.comp measurable_neg)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le))
  have hpow_int : ∫ x in Ioc (0 : ℝ) t, x ^ (α - 1) = t ^ α / α := by
    rw [← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl (by linarith)),
      show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero]
  have hlo : Real.exp (-t) * (t ^ α / α) ≤ ∫ x in Ioc (0 : ℝ) t, x ^ (α - 1) * Real.exp (-x) := by
    rw [← hpow_int, ← integral_const_mul]
    refine setIntegral_mono_on (hint_pow.const_mul _) hint_exp measurableSet_Ioc fun x hx ↦ ?_
    rw [mul_comm (Real.exp (-t))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx.2))
      (Real.rpow_nonneg hx.1.le _)
  have hhi : (∫ x in Ioc (0 : ℝ) t, x ^ (α - 1) * Real.exp (-x)) ≤ t ^ α / α := by
    rw [← hpow_int]
    refine setIntegral_mono_on hint_exp hint_pow measurableSet_Ioc fun x hx ↦ ?_
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le))
  have hΓα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos ht α
  rw [hmeas_eq]
  constructor
  · rw [le_div_iff₀ htα]
    have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hΓα.le)
    have hsimp : (α * Real.Gamma α)⁻¹ * Real.exp (-t) * t ^ α =
        (Real.Gamma α)⁻¹ * (Real.exp (-t) * (t ^ α / α)) := by field_simp
    linarith
  · rw [div_le_iff₀ htα]
    have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hΓα.le)
    have hsimp : (α * Real.Gamma α)⁻¹ * t ^ α = (Real.Gamma α)⁻¹ * (t ^ α / α) := by field_simp
    linarith

private lemma fsoMeijerG3124_case_omega {ω α β : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hωα : ω ^ 2 < α) (hωβ : ω ^ 2 < β) :
    let c := Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2
    (∀ z : ℝ, 0 < z → 0 ≤ fsoMeijerG3124 ω α β z ∧ fsoMeijerG3124 ω α β z ≤ c * z ^ (ω ^ 2)) ∧
      Tendsto (fun z ↦ fsoMeijerG3124 ω α β z / z ^ (ω ^ 2)) (𝓝[>] 0) (𝓝 c) := by
  intro c
  let ν_α := ProbabilityTheory.gammaMeasure α 1
  let ν_β := ProbabilityTheory.gammaMeasure β 1
  let ν_ω := pointingErrorMeasure 1 ω
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have := isProbabilityMeasure_pointingErrorMeasure zero_lt_one hω
  have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(ν_α.prod ν_β), 0 < p.1 ∧ 0 < p.2 :=
    TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
  have hbound_int : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)))
      (ν_α.prod ν_β) :=
    ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hα zero_lt_one _).mpr
      (by linarith)).mul_prod
      ((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hβ zero_lt_one _).mpr (by linarith))
  have hbound_eval : (∫ p : ℝ × ℝ, p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)) ∂(ν_α.prod ν_β)) =
      (Real.Gamma (α - ω ^ 2) / Real.Gamma α) * (Real.Gamma (β - ω ^ 2) / Real.Gamma β) := by
    rw [integral_prod_mul (f := fun u : ℝ ↦ u ^ (-(ω ^ 2))) (g := fun v : ℝ ↦ v ^ (-(ω ^ 2))),
      TauCeti.Probability.integral_rpow_gammaMeasure hα zero_lt_one (by linarith),
      TauCeti.Probability.integral_rpow_gammaMeasure hβ zero_lt_one (by linarith),
      Real.one_rpow, one_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg]
  let F : ℝ → ℝ × ℝ → ℝ := fun z p ↦ min (z ^ (-(ω ^ 2))) (p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)))
  have hF_meas : ∀ z : ℝ, AEStronglyMeasurable (F z) (ν_α.prod ν_β) := fun _ ↦
    (measurable_const.min ((measurable_fst.pow_const _).mul
      (measurable_snd.pow_const _))).aestronglyMeasurable
  have hF_bound : ∀ z : ℝ, 0 < z → ∀ᵐ p : ℝ × ℝ ∂(ν_α.prod ν_β),
      ‖F z p‖ ≤ p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)) := fun z hz ↦ by
    filter_upwards [hae_pos] with p hp
    rw [Real.norm_of_nonneg (le_min (Real.rpow_nonneg hz.le _)
      (mul_nonneg (Real.rpow_nonneg hp.1.le _) (Real.rpow_nonneg hp.2.le _)))]
    exact min_le_right _ _
  have hF_eq_prob : ∀ z : ℝ, 0 < z →
      ((ν_α.prod ν_β).prod ν_ω).real {q | q.1.1 * q.1.2 * q.2 ≤ z} / z ^ (ω ^ 2) =
        ∫ p : ℝ × ℝ, F z p ∂(ν_α.prod ν_β) := by
    intro z hz
    let S : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 * q.1.2 * q.2 ≤ z}
    have hS_meas : MeasurableSet S := measurableSet_le (((measurable_fst.comp measurable_fst).mul
      (measurable_snd.comp measurable_fst)).mul measurable_snd) measurable_const
    have hsec : ∀ᵐ p : ℝ × ℝ ∂(ν_α.prod ν_β),
        ν_ω (Prod.mk p ⁻¹' S) = ENNReal.ofReal (min 1 ((z / (p.1 * p.2)) ^ (ω ^ 2))) := by
      filter_upwards [hae_pos] with p hp
      have hpre : Prod.mk p ⁻¹' S = Iic (z / (p.1 * p.2)) := by
        ext w; simp only [mem_preimage, S, mem_ofPred_eq, mem_Iic]
        rw [le_div_iff₀ (mul_pos hp.1 hp.2), mul_comm w]
      rw [hpre, pointingErrorMeasure_one_Iic hω (div_pos hz (mul_pos hp.1 hp.2))]
    have hnn_min : ∀ᵐ p : ℝ × ℝ ∂(ν_α.prod ν_β), 0 ≤ min 1 ((z / (p.1 * p.2)) ^ (ω ^ 2)) := by
      filter_upwards [hae_pos] with p hp
      exact le_min zero_le_one (Real.rpow_nonneg (div_pos hz (mul_pos hp.1 hp.2)).le _)
    have hint_min : Integrable (fun p : ℝ × ℝ ↦ min 1 ((z / (p.1 * p.2)) ^ (ω ^ 2)))
        (ν_α.prod ν_β) := by
      refine (integrable_const (1 : ℝ)).mono' (measurable_const.min ((measurable_const.div
        (measurable_fst.mul measurable_snd)).pow_const _)).aestronglyMeasurable ?_
      filter_upwards [hnn_min] with p hp; rw [Real.norm_of_nonneg hp]; exact min_le_left _ _
    have hprob_int : ((ν_α.prod ν_β).prod ν_ω).real S =
        ∫ p : ℝ × ℝ, min 1 ((z / (p.1 * p.2)) ^ (ω ^ 2)) ∂(ν_α.prod ν_β) := by
      rw [Measure.real_def, Measure.prod_apply hS_meas, lintegral_congr_ae hsec,
        ← ofReal_integral_eq_lintegral_ofReal hint_min hnn_min,
        ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_min)]
    rw [hprob_int, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with p hp
    have hzω : 0 < z ^ (ω ^ 2) := Real.rpow_pos_of_pos hz _
    have hterm : (z / (p.1 * p.2)) ^ (ω ^ 2) / z ^ (ω ^ 2) =
        p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)) := by
      rw [Real.div_rpow hz.le (mul_pos hp.1 hp.2).le, div_div_cancel_left₀ hzω.ne',
        Real.mul_rpow hp.1.le hp.2.le, mul_inv, ← Real.rpow_neg hp.1.le, ← Real.rpow_neg hp.2.le]
    have h1 : 1 / z ^ (ω ^ 2) = z ^ (-(ω ^ 2)) := by rw [one_div, ← Real.rpow_neg hz.le]
    dsimp [F]
    rcases le_total 1 ((z / (p.1 * p.2)) ^ (ω ^ 2)) with hle | hle
    · have hdiv : z ^ (-(ω ^ 2)) ≤ p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)) := by
        rw [← h1, ← hterm]; exact div_le_div_of_nonneg_right hle hzω.le
      rw [min_eq_left hle, h1, min_eq_left hdiv]
    · have hdiv : p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)) ≤ z ^ (-(ω ^ 2)) := by
        rw [← h1, ← hterm]; exact div_le_div_of_nonneg_right hle hzω.le
      rw [min_eq_right hle, hterm, min_eq_right hdiv]
  have hcoeff_pos : 0 < Real.Gamma α * Real.Gamma β / ω ^ 2 := by
    have := Real.Gamma_pos_of_pos hα; have := Real.Gamma_pos_of_pos hβ; positivity
  have hprod_c : (Real.Gamma α * Real.Gamma β / ω ^ 2) *
      ((Real.Gamma (α - ω ^ 2) / Real.Gamma α) * (Real.Gamma (β - ω ^ 2) / Real.Gamma β)) = c := by
    have := (Real.Gamma_pos_of_pos hα).ne'; have := (Real.Gamma_pos_of_pos hβ).ne'
    dsimp [c]; field_simp
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [fsoMeijerG3124_eq_prob_prod hω hα hβ hz]
    refine ⟨mul_nonneg hcoeff_pos.le measureReal_nonneg, ?_⟩
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hz _),
      mul_div_assoc (Real.Gamma α * Real.Gamma β / ω ^ 2), hF_eq_prob z hz]
    have hle := integral_mono_ae (hbound_int.mono' (hF_meas z) (hF_bound z hz)) hbound_int
      (Eventually.of_forall fun _ ↦ min_le_right _ _)
    rw [hbound_eval] at hle
    exact (mul_le_mul_of_nonneg_left hle hcoeff_pos.le).trans_eq hprod_c
  · have hF_tendsto : Tendsto (fun z ↦ ∫ p : ℝ × ℝ, F z p ∂(ν_α.prod ν_β)) (𝓝[>] 0)
        (𝓝 (∫ p : ℝ × ℝ, p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2)) ∂(ν_α.prod ν_β))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2))) (Eventually.of_forall hF_meas)
        (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hF_bound z hz) hbound_int ?_
      filter_upwards [hae_pos] with p _
      have hinv_top : Tendsto (fun z : ℝ ↦ z ^ (-(ω ^ 2))) (𝓝[>] 0) atTop := by
        refine ((tendsto_rpow_atTop (sq_pos_of_pos hω)).comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        simp only [Function.comp_apply, Real.inv_rpow hz.le, Real.rpow_neg hz.le]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hinv_top.eventually (eventually_ge_atTop
        (p.1 ^ (-(ω ^ 2)) * p.2 ^ (-(ω ^ 2))))] with z hz_ge
      exact (min_eq_right hz_ge).symm
    have hmul_lim := (tendsto_const_nhds (x := Real.Gamma α * Real.Gamma β / ω ^ 2)).mul hF_tendsto
    rw [hbound_eval, hprod_c] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [fsoMeijerG3124_eq_prob_prod hω hα hβ hz,
      mul_div_assoc (Real.Gamma α * Real.Gamma β / ω ^ 2), hF_eq_prob z hz]

private lemma fsoMeijerG3124_case_alpha {ω α β : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hαω : α < ω ^ 2) (hαβ : α < β) :
    let c := Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) / (α * Real.Gamma (ω ^ 2 + 1 - α))
    (∀ z : ℝ, 0 < z → 0 ≤ fsoMeijerG3124 ω α β z ∧ fsoMeijerG3124 ω α β z ≤ c * z ^ α) ∧
      Tendsto (fun z ↦ fsoMeijerG3124 ω α β z / z ^ α) (𝓝[>] 0) (𝓝 c) := by
  intro c
  let ν_α := ProbabilityTheory.gammaMeasure α 1
  let ν_β := ProbabilityTheory.gammaMeasure β 1
  let ν_ω := pointingErrorMeasure 1 ω
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα zero_lt_one
  have := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  have := isProbabilityMeasure_pointingErrorMeasure zero_lt_one hω
  have hae_pos : ∀ᵐ p : ℝ × ℝ ∂(ν_β.prod ν_ω), 0 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h2 : ∀ᵐ w ∂ν_ω, w ∈ Ioo (0 : ℝ) 1 := by
      rw [show ν_ω = pointingErrorMeasure 1 ω from rfl, pointingErrorMeasure_def]
      exact withDensity_absolutelyContinuous _ _ (ae_restrict_mem measurableSet_Ioo)
    have hmeas : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ∈ Ioo (0 : ℝ) 1} :=
      (measurableSet_lt measurable_const measurable_fst).inter (measurable_snd measurableSet_Ioo)
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure β 1] with v hv
    filter_upwards [h2] with w hw; exact ⟨hv, hw⟩
  obtain ⟨hint_w, hint_w_val⟩ :=
    integrable_and_integral_rpow_pointingErrorMeasure_one hω (q := -α) (by linarith)
  let K : ℝ := (α * Real.Gamma α)⁻¹
  have hbound_int : Integrable (fun p : ℝ × ℝ ↦ K * (p.1 ^ (-α) * p.2 ^ (-α))) (ν_β.prod ν_ω) :=
    (((TauCeti.Probability.integrable_rpow_gammaMeasure_iff hβ zero_lt_one (-α)).mpr
      (by linarith)).mul_prod hint_w).const_mul K
  have hbound_eval : (∫ p : ℝ × ℝ, K * (p.1 ^ (-α) * p.2 ^ (-α)) ∂(ν_β.prod ν_ω)) =
      K * ((Real.Gamma (β - α) / Real.Gamma β) * (ω ^ 2 / (ω ^ 2 - α))) := by
    rw [integral_const_mul,
      integral_prod_mul (f := fun v : ℝ ↦ v ^ (-α)) (g := fun w : ℝ ↦ w ^ (-α)),
      TauCeti.Probability.integral_rpow_gammaMeasure hβ zero_lt_one (by linarith),
      hint_w_val, Real.one_rpow, one_mul, sub_eq_add_neg, sub_eq_add_neg]
  let F : ℝ → ℝ × ℝ → ℝ := fun z p ↦ (ν_α.real (Iic (z / (p.1 * p.2)))) / z ^ α
  have hF_rewrite : ∀ z : ℝ, 0 < z → ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 →
      F z p = (ν_α.real (Iic (z / (p.1 * p.2))) / (z / (p.1 * p.2)) ^ α) *
        (p.1 ^ (-α) * p.2 ^ (-α)) := fun z hz p hp1 hp2 ↦ by
    dsimp [F]
    rw [Real.div_rpow hz.le (mul_pos hp1 hp2).le, Real.mul_rpow hp1.le hp2.le,
      Real.rpow_neg hp1.le, Real.rpow_neg hp2.le]
    have := (Real.rpow_pos_of_pos hp1 α).ne'; have := (Real.rpow_pos_of_pos hp2 α).ne'; field_simp
  have hmono_α : Monotone (fun t : ℝ ↦ ν_α.real (Iic t)) := fun _ _ hle ↦
    measureReal_mono (Iic_subset_Iic.mpr hle)
  have hF_eq_prob : ∀ z : ℝ, 0 < z →
      ((ν_α.prod ν_β).prod ν_ω).real {q | q.1.1 * q.1.2 * q.2 ≤ z} / z ^ α =
        ∫ p : ℝ × ℝ, F z p ∂(ν_β.prod ν_ω) := by
    intro z hz
    let S₁ : Set ((ℝ × ℝ) × ℝ) := {q | q.1.1 * q.1.2 * q.2 ≤ z}
    let S₂ : Set (ℝ × (ℝ × ℝ)) := {q | q.1 * q.2.1 * q.2.2 ≤ z}
    have hS₂_meas : MeasurableSet S₂ := measurableSet_le ((measurable_fst.mul
      (measurable_fst.comp measurable_snd)).mul (measurable_snd.comp measurable_snd))
      measurable_const
    have hassoc : ((ν_α.prod ν_β).prod ν_ω).real S₁ = (ν_α.prod (ν_β.prod ν_ω)).real S₂ := by
      rw [Measure.real_def, Measure.real_def]; congr 1
      rw [← (measurePreserving_prodAssoc ν_α ν_β ν_ω).measure_preimage hS₂_meas.nullMeasurableSet]
      rfl
    have hsec : ∀ᵐ p : ℝ × ℝ ∂(ν_β.prod ν_ω),
        ν_α ((fun u ↦ (u, p)) ⁻¹' S₂) = ENNReal.ofReal (ν_α.real (Iic (z / (p.1 * p.2)))) := by
      filter_upwards [hae_pos] with p hp
      have hpre_p : (fun u ↦ (u, p)) ⁻¹' S₂ = Iic (z / (p.1 * p.2)) := by
        ext u; simp only [mem_preimage, S₂, mem_ofPred_eq, mem_Iic]
        rw [le_div_iff₀ (mul_pos hp.1 hp.2.1), mul_assoc]
      rw [hpre_p, ofReal_measureReal]
    have hint_sec : Integrable (fun p : ℝ × ℝ ↦ ν_α.real (Iic (z / (p.1 * p.2))))
        (ν_β.prod ν_ω) := by
      refine (integrable_const (1 : ℝ)).mono' (hmono_α.measurable.comp
        (measurable_const.div (measurable_fst.mul measurable_snd))).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hprob_int : (ν_α.prod (ν_β.prod ν_ω)).real S₂ =
        ∫ p : ℝ × ℝ, ν_α.real (Iic (z / (p.1 * p.2))) ∂(ν_β.prod ν_ω) := by
      rw [Measure.real_def, Measure.prod_apply_symm hS₂_meas, lintegral_congr_ae hsec,
        ← ofReal_integral_eq_lintegral_ofReal hint_sec
          (Eventually.of_forall fun _ ↦ measureReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
    rw [hassoc, hprob_int, ← integral_div]
  have hF_meas : ∀ z : ℝ, AEStronglyMeasurable (F z) (ν_β.prod ν_ω) := fun _ ↦
    ((hmono_α.measurable.comp (measurable_const.div
      (measurable_fst.mul measurable_snd))).div_const _).aestronglyMeasurable
  have hF_bound : ∀ z : ℝ, 0 < z → ∀ᵐ p : ℝ × ℝ ∂(ν_β.prod ν_ω),
      ‖F z p‖ ≤ K * (p.1 ^ (-α) * p.2 ^ (-α)) := fun z hz ↦ by
    filter_upwards [hae_pos] with p hp
    rw [Real.norm_of_nonneg (div_nonneg measureReal_nonneg (Real.rpow_nonneg hz.le _))]
    change F z p ≤ _; rw [hF_rewrite z hz p hp.1 hp.2.1]
    exact mul_le_mul_of_nonneg_right
      (gammaMeasure_one_Iic_bounds hα (div_pos hz (mul_pos hp.1 hp.2.1))).2
      (mul_nonneg (Real.rpow_nonneg hp.1.le _) (Real.rpow_nonneg hp.2.1.le _))
  have hcoeff_pos : 0 < Real.Gamma α * Real.Gamma β / ω ^ 2 := by
    have := Real.Gamma_pos_of_pos hα; have := Real.Gamma_pos_of_pos hβ; positivity
  have hprod_c : (Real.Gamma α * Real.Gamma β / ω ^ 2) *
      (K * ((Real.Gamma (β - α) / Real.Gamma β) * (ω ^ 2 / (ω ^ 2 - α)))) = c := by
    have := (Real.Gamma_pos_of_pos hα).ne'; have := (Real.Gamma_pos_of_pos hβ).ne'
    have hωα_pos : 0 < ω ^ 2 - α := sub_pos.mpr hαω
    have hΓωα : Real.Gamma (ω ^ 2 + 1 - α) = (ω ^ 2 - α) * Real.Gamma (ω ^ 2 - α) := by
      rw [show ω ^ 2 + 1 - α = (ω ^ 2 - α) + 1 by ring, Real.Gamma_add_one hωα_pos.ne']
    have := (Real.Gamma_pos_of_pos hωα_pos).ne'
    dsimp [c, K]; rw [hΓωα]; field_simp
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · rw [fsoMeijerG3124_eq_prob_prod hω hα hβ hz]
    refine ⟨mul_nonneg hcoeff_pos.le measureReal_nonneg, ?_⟩
    rw [← div_le_iff₀ (Real.rpow_pos_of_pos hz α),
      mul_div_assoc (Real.Gamma α * Real.Gamma β / ω ^ 2), hF_eq_prob z hz]
    have hle := integral_mono_ae (hbound_int.mono' (hF_meas z) (hF_bound z hz)) hbound_int
      (by filter_upwards [hF_bound z hz] with p hp; exact le_trans (le_abs_self _)
            (by simpa [Real.norm_eq_abs] using hp))
    rw [hbound_eval] at hle
    exact (mul_le_mul_of_nonneg_left hle hcoeff_pos.le).trans_eq hprod_c
  · have hF_tendsto : Tendsto (fun z ↦ ∫ p : ℝ × ℝ, F z p ∂(ν_β.prod ν_ω)) (𝓝[>] 0)
        (𝓝 (∫ p : ℝ × ℝ, K * (p.1 ^ (-α) * p.2 ^ (-α)) ∂(ν_β.prod ν_ω))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ K * (p.1 ^ (-α) * p.2 ^ (-α))) (Eventually.of_forall hF_meas)
        (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hF_bound z hz) hbound_int ?_
      filter_upwards [hae_pos] with p hp
      have hp_pos : 0 < p.1 * p.2 := mul_pos hp.1 hp.2.1
      have hfactor_nn : 0 ≤ p.1 ^ (-α) * p.2 ^ (-α) :=
        mul_nonneg (Real.rpow_nonneg hp.1.le _) (Real.rpow_nonneg hp.2.1.le _)
      have hlo_lim : Tendsto (fun z : ℝ ↦ K * Real.exp (-(z / (p.1 * p.2))) *
          (p.1 ^ (-α) * p.2 ^ (-α))) (𝓝[>] 0) (𝓝 (K * (p.1 ^ (-α) * p.2 ^ (-α)))) := by
        have h1 : Tendsto (fun z : ℝ ↦ -(z / (p.1 * p.2))) (𝓝[>] 0) (𝓝 0) := by
          have h0 : Tendsto (fun z : ℝ ↦ -(z / (p.1 * p.2))) (𝓝 0) (𝓝 (-(0 / (p.1 * p.2)))) :=
            ((continuous_id.div_const _).neg).continuousAt.tendsto
          simpa using h0.mono_left nhdsWithin_le_nhds
        simpa [Real.exp_zero] using ((tendsto_const_nhds.mul
          (Real.continuous_exp.continuousAt.tendsto.comp h1)).mul tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        rw [hF_rewrite z hz p hp.1 hp.2.1]
        exact mul_le_mul_of_nonneg_right
          (gammaMeasure_one_Iic_bounds hα (div_pos hz hp_pos)).1 hfactor_nn
      · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
        rw [hF_rewrite z hz p hp.1 hp.2.1]
        exact mul_le_mul_of_nonneg_right
          (gammaMeasure_one_Iic_bounds hα (div_pos hz hp_pos)).2 hfactor_nn
    have hmul_lim := (tendsto_const_nhds (x := Real.Gamma α * Real.Gamma β / ω ^ 2)).mul hF_tendsto
    rw [hbound_eval, hprod_c] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [fsoMeijerG3124_eq_prob_prod hω hα hβ hz,
      mul_div_assoc (Real.Gamma α * Real.Gamma β / ω ^ 2), hF_eq_prob z hz]

private lemma fsoMeijerG3124_bounds_and_tendsto {ω α β : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    let p := min (ω ^ 2) (min α β)
    let c_p := fsoDominantCoeff ω α β
    (∀ z : ℝ, 0 < z → 0 ≤ fsoMeijerG3124 ω α β z ∧ fsoMeijerG3124 ω α β z ≤ c_p * z ^ p) ∧
      Tendsto (fun z ↦ fsoMeijerG3124 ω α β z / z ^ p) (𝓝[>] 0) (𝓝 c_p) := by
  intro p c_p
  rcases le_total (ω ^ 2) (min α β) with h1 | h1
  · have hp : p = ω ^ 2 := min_eq_left h1
    have hlt_α := lt_of_le_of_ne (le_trans h1 (min_le_left _ _)) hωα
    have hlt_β := lt_of_le_of_ne (le_trans h1 (min_le_right _ _)) hωβ
    have hc : c_p = Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2 := by
      dsimp [c_p, fsoDominantCoeff]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hp.symm).elim, ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith, add_zero, add_zero]
    rw [hp, hc]; exact fsoMeijerG3124_case_omega hω hα hβ hlt_α hlt_β
  · have hp_min : p = min α β := min_eq_right h1
    rcases le_total α β with h2 | h2
    · have hp : p = α := hp_min.trans (min_eq_left h2)
      have hlt_ω := lt_of_le_of_ne (hp_min.symm.trans hp ▸ h1) hωα.symm
      have hlt_β := lt_of_le_of_ne h2 hαβ
      have hc : c_p = Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
          (α * Real.Gamma (ω ^ 2 + 1 - α)) := by
        dsimp [c_p, fsoDominantCoeff]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_left_iff.mpr fun h ↦ (h hp.symm).elim,
          ite_eq_right_iff.mpr fun h ↦ by linarith, zero_add, add_zero]
      rw [hp, hc]; exact fsoMeijerG3124_case_alpha hω hα hβ hlt_ω hlt_β
    · have hp : p = β := hp_min.trans (min_eq_right h2)
      have hlt_ω := lt_of_le_of_ne (hp_min.symm.trans hp ▸ h1) hωβ.symm
      have hlt_α := lt_of_le_of_ne h2 hαβ.symm
      have hc : c_p = Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) /
          (β * Real.Gamma (ω ^ 2 + 1 - β)) := by
        dsimp [c_p, fsoDominantCoeff]
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_left_iff.mpr fun h ↦ (h hp.symm).elim, zero_add, zero_add]
      rw [hp, hc]
      obtain ⟨hb, ht⟩ := fsoMeijerG3124_case_alpha hω hβ hα hlt_ω hlt_α
      refine ⟨fun z hz ↦ by rw [← fsoMeijerG3124_swap hω hα hβ hz]; exact hb z hz, ht.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [fsoMeijerG3124_swap hω hα hβ hz]

private lemma fsoAsympKernelSum_div_rpow_tendsto {ω α β : ℝ} :
    let p := min (ω ^ 2) (min α β)
    Tendsto (fun z ↦ fsoAsympKernelSum ω α β z / z ^ p) (𝓝[>] 0)
      (𝓝 (fsoDominantCoeff ω α β)) := by
  intro p
  have hterm : ∀ e c : ℝ, p ≤ e →
      Tendsto (fun z : ℝ ↦ z ^ e * c / z ^ p) (𝓝[>] 0) (𝓝 (if e = p then c else 0)) := by
    intro e c hpe
    rcases eq_or_lt_of_le hpe with heq | hlt
    · rw [ite_eq_left_iff.mpr fun h ↦ (h heq.symm).elim]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [heq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hz _).ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
      have h0 : Tendsto (fun z : ℝ ↦ z ^ (e - p)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (e - p))) :=
        (Real.continuousAt_rpow_const 0 (e - p) (Or.inr (sub_pos.mpr hlt).le)).tendsto.mono_left
          nhdsWithin_le_nhds
      rw [Real.zero_rpow (sub_pos.mpr hlt).ne'] at h0
      refine (by simpa using h0.mul tendsto_const_nhds :
        Tendsto (fun z : ℝ ↦ z ^ (e - p) * c) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
      rw [mul_div_right_comm, ← Real.rpow_sub hz]
  have h1 := hterm (ω ^ 2) (Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2)
    (min_le_left _ _)
  have h2 := hterm α (Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) /
    (α * Real.Gamma (ω ^ 2 + 1 - α))) (le_trans (min_le_right _ _) (min_le_left _ _))
  have h3 := hterm β (Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) /
    (β * Real.Gamma (ω ^ 2 + 1 - β))) (le_trans (min_le_right _ _) (min_le_right _ _))
  exact ((h1.add h2).add h3).congr fun z ↦ by rw [fsoAsympKernelSum_def, add_div, add_div]

/-- Genuine small-argument asymptotic equivalence between the exact Meijer-$G$ function
`fsoMeijerG3124` and the three-term leading residue sum `fsoAsympKernelSum` as $z \to 0^+$
for pairwise distinct $\omega^2, \alpha, \beta > 0$ (Theorem 2, Eq. (18)). -/
theorem fsoMeijerG3124_asymp_ratio_tendsto_one {ω α β : ℝ}
    (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    Tendsto (fun z ↦ fsoMeijerG3124 ω α β z / fsoAsympKernelSum ω α β z) (𝓝[>] 0) (𝓝 1) := by
  have hc_pos : 0 < fsoDominantCoeff ω α β := fso_asymp_dominant_coeff_pos hω hα hβ hωα hωβ hαβ
  have hdiv := (fsoMeijerG3124_bounds_and_tendsto hω hα hβ hωα hωβ hαβ).2.div
    (fsoAsympKernelSum_div_rpow_tendsto (ω := ω) (α := α) (β := β)) hc_pos.ne'
  rw [div_self hc_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hz _).ne']

/-! ### 3. High-SNR Asymptotic Coverage Ratios and Exact Diversity Orders -/

private lemma fso_link_support_and_tau {R H_U H_S ξ₀ : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S) :
    0 < fsoAxisDistance R H_U H_S ∧
      0 < sphericalConeShellVolume R H_U ξ₀ ∧
      (fsoMinDist H_S) ^ 2 < (fsoMaxDist R H_U H_S ξ₀) ^ 2 ∧
      ∀ y ∈ Ioo ((fsoMinDist H_S) ^ 2) ((fsoMaxDist R H_U H_S ξ₀) ^ 2),
        0 < (fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2 := by
  obtain ⟨hL_pos, hV_pos, _, hd_lt, _, hbw_bt⟩ :=
    fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  refine ⟨hL_pos, hV_pos, hd_lt, fun y hy ↦ ?_⟩
  rw [fsoMinDist_def] at hy
  have hy2 : y < R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
      2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀ := hy.2.trans hbw_bt
  have ht1R : R ≤ fsoTau1 R H_U H_S y := by rw [fsoTau1_def]; exact le_max_left _ _
  have hlt := fsoTau_strict_lt_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hy.1 hy2
  exact sub_pos.mpr (pow_lt_pow_left₀ hlt (le_trans hR.le ht1R) (by decide : 2 ≠ 0))

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨max 0 (b ^ 2), fun x hx ↦ Real.le_sqrt_of_sq_le (le_trans (le_max_right _ _) hx)⟩

private lemma tendsto_div_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun snr : ℝ ↦ a / snr) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using (tendsto_const_nhds (x := a)).div_atTop tendsto_id, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  exact div_pos ha hsnr

private lemma diversityOrder_tendsto_of_rpow_tendsto {f : ℝ → ℝ} {p L : ℝ} (hL : 0 < L)
    (hf : Tendsto (fun snr : ℝ ↦ snr ^ p * (1 - f snr)) atTop (𝓝 L)) :
    Tendsto (fun snr : ℝ ↦ -Real.log (1 - f snr) / Real.log snr) atTop (𝓝 p) := by
  have hev : (fun snr : ℝ ↦ -Real.log (1 - f snr) / Real.log snr) =ᶠ[atTop]
      fun snr : ℝ ↦ p - Real.log (snr ^ p * (1 - f snr)) / Real.log snr := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hf.eventually (eventually_gt_nhds hL)] with snr hsnr1 hpos
    have hsnr : 0 < snr := zero_lt_one.trans hsnr1
    have hpow_pos : 0 < snr ^ p := Real.rpow_pos_of_pos hsnr p
    have h1f_pos : 0 < 1 - f snr := pos_of_mul_pos_right hpos hpow_pos.le
    have hlog_ne : Real.log snr ≠ 0 := (Real.log_pos hsnr1).ne'
    rw [Real.log_mul hpow_pos.ne' h1f_pos.ne', Real.log_rpow hsnr]
    field_simp
    ring
  rw [tendsto_congr' hev]
  have hlog : Tendsto (fun snr : ℝ ↦ Real.log (snr ^ p * (1 - f snr))) atTop (𝓝 (Real.log L)) :=
    (Real.continuousAt_log hL.ne').tendsto.comp hf
  simpa using tendsto_const_nhds.sub (hlog.div_atTop Real.tendsto_log_atTop)

private lemma diversityOrder_sqrt_of_tendsto {f : ℝ → ℝ} {p : ℝ}
    (hf : Tendsto (fun snr : ℝ ↦ -Real.log (1 - f snr) / Real.log snr) atTop (𝓝 p)) :
    diversityOrder (fun snr ↦ f (Real.sqrt snr)) = (1 / 2) * p := by
  rw [diversityOrder_def]
  have hcomp := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hf.comp tendsto_sqrt_atTop)
  have hev : (fun snr : ℝ ↦ (1 / 2 : ℝ) *
        (-Real.log (1 - f (Real.sqrt snr)) / Real.log (Real.sqrt snr))) =ᶠ[atTop]
      fun snr : ℝ ↦ -Real.log (1 - f (Real.sqrt snr)) / Real.log snr := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with snr hsnr1
    have hsnr : 0 < snr := zero_lt_one.trans hsnr1
    have hlog_ne : Real.log snr ≠ 0 := (Real.log_pos hsnr1).ne'
    rw [Real.log_sqrt hsnr.le]
    field_simp
  exact (hcomp.congr' hev).limUnder_eq

private def fsoQuadOutage (M_f : ℕ) (R H_U H_S ξ₀ ω α β γ_th : ℝ)
    (K : ℝ → ℝ) (Ξ : ℝ) : ℝ :=
  let dMinSq := (fsoMinDist H_S) ^ 2
  let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
  let b1 := chebyshevHalfWidth dMinSq dMaxSq
  let b2 := chebyshevMidpoint dMinSq dMaxSq
  (Real.pi ^ 2 * b1 * ω ^ 2 /
      (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
        Real.Gamma α * Real.Gamma β)) *
    ∑ i ∈ Finset.range M_f,
      let bi := b1 * chebyshevNode M_f i + b2
      Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
        ((fsoTau2 R H_U H_S ξ₀ bi) ^ 2 - (fsoTau1 R H_U H_S bi) ^ 2) *
        K (Ξ * bi * Real.sqrt γ_th)

private def fsoQuadLimit (M_f : ℕ) (R H_U H_S ξ₀ C ω α β γ_th : ℝ) : ℝ :=
  let p := min (ω ^ 2) (min α β)
  let dMinSq := (fsoMinDist H_S) ^ 2
  let dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
  let b1 := chebyshevHalfWidth dMinSq dMaxSq
  let b2 := chebyshevMidpoint dMinSq dMaxSq
  (Real.pi ^ 2 * b1 * ω ^ 2 /
      (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
        Real.Gamma α * Real.Gamma β)) *
    ∑ i ∈ Finset.range M_f,
      let bi := b1 * chebyshevNode M_f i + b2
      Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
        ((fsoTau2 R H_U H_S ξ₀ bi) ^ 2 - (fsoTau1 R H_U H_S bi) ^ 2) *
        (C * bi * Real.sqrt γ_th) ^ p * fsoDominantCoeff ω α β

private lemma fsoQuad_rpow_tendsto {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β)
    {K : ℝ → ℝ}
    (hK : Tendsto (fun z ↦ K z / z ^ min (ω ^ 2) (min α β)) (𝓝[>] 0)
      (𝓝 (fsoDominantCoeff ω α β))) :
    0 < fsoQuadLimit M_f R H_U H_S ξ₀ C ω α β γ_th ∧
      Tendsto (fun snr : ℝ ↦
        snr ^ min (ω ^ 2) (min α β) * fsoQuadOutage M_f R H_U H_S ξ₀ ω α β γ_th K (C / snr))
        atTop (𝓝 (fsoQuadLimit M_f R H_U H_S ξ₀ C ω α β γ_th)) := by
  obtain ⟨hL_pos, hV_pos, hd_lt, htau_pos⟩ :=
    fso_link_support_and_tau hR hHU hHS hξ₀ hξπ2 hcos hsin
  set p := min (ω ^ 2) (min α β)
  set dMinSq := (fsoMinDist H_S) ^ 2
  set dMaxSq := (fsoMaxDist R H_U H_S ξ₀) ^ 2
  set b1 := chebyshevHalfWidth dMinSq dMaxSq
  set b2 := chebyshevMidpoint dMinSq dMaxSq
  have hb1_pos : 0 < b1 := by dsimp [b1]; rw [chebyshevHalfWidth_def]; linarith
  have hpref_pos : 0 < Real.pi ^ 2 * b1 * ω ^ 2 /
      (2 * (M_f : ℝ) * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S *
        Real.Gamma α * Real.Gamma β) := by
    have hM' : (0 : ℝ) < M_f := Nat.cast_pos.mpr hM
    have hgα := Real.Gamma_pos_of_pos hα
    have hgβ := Real.Gamma_pos_of_pos hβ
    positivity
  have hnode_mem : ∀ i ∈ Finset.range M_f,
      -1 < chebyshevNode M_f i ∧ chebyshevNode M_f i < 1 := by
    intro i hi; rw [Finset.mem_range] at hi; rw [chebyshevNode_def]
    have hM' : (0 : ℝ) < M_f := Nat.cast_pos.mpr hM
    have hi' : (i : ℝ) + 1 ≤ M_f := by exact_mod_cast hi
    have harg_pos : 0 < (2 * (i : ℝ) + 1) / (2 * (M_f : ℝ)) * Real.pi := by positivity
    have harg_lt : (2 * (i : ℝ) + 1) / (2 * (M_f : ℝ)) * Real.pi < Real.pi := by
      have : (2 * (i : ℝ) + 1) / (2 * (M_f : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith [Real.pi_pos]
    exact ⟨by simpa [Real.cos_pi] using
        Real.cos_lt_cos_of_nonneg_of_le_pi harg_pos.le le_rfl harg_lt,
      by simpa [Real.cos_zero] using
        Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl harg_lt.le harg_pos⟩
  let bi : ℕ → ℝ := fun i ↦ b1 * chebyshevNode M_f i + b2
  let ai : ℕ → ℝ := fun i ↦ C * bi i * Real.sqrt γ_th
  let wi : ℕ → ℝ := fun i ↦
    Real.sqrt (1 - (chebyshevNode M_f i) ^ 2) *
      ((fsoTau2 R H_U H_S ξ₀ (bi i)) ^ 2 - (fsoTau1 R H_U H_S (bi i)) ^ 2)
  have hbi_mem : ∀ i ∈ Finset.range M_f, dMinSq < bi i ∧ bi i < dMaxSq := by
    intro i hi; obtain ⟨h1, h2⟩ := hnode_mem i hi
    dsimp [bi, b1, b2]; rw [chebyshevHalfWidth_def,
      chebyshevMidpoint_def]; constructor <;> nlinarith
  have hai_pos : ∀ i ∈ Finset.range M_f, 0 < ai i := fun i hi ↦ by
    have hbi : 0 < bi i := lt_of_le_of_lt (sq_nonneg _) (hbi_mem i hi).1
    have hrt : 0 < Real.sqrt γ_th := Real.sqrt_pos.mpr hγ
    dsimp [ai]; positivity
  have hwi_pos : ∀ i ∈ Finset.range M_f, 0 < wi i := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := hnode_mem i hi
    exact mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (htau_pos (bi i) (hbi_mem i hi))
  have hc_pos : 0 < fsoDominantCoeff ω α β := fso_asymp_dominant_coeff_pos hω hα hβ hωα hωβ hαβ
  refine ⟨?_, ?_⟩
  · dsimp [fsoQuadLimit]
    refine mul_pos hpref_pos (Finset.sum_pos (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr hM⟩)
    exact mul_pos (mul_pos (hwi_pos i hi) (Real.rpow_pos_of_pos (hai_pos i hi) p)) hc_pos
  · have hsum : ∀ s : Finset ℕ, (∀ i ∈ s, i ∈ Finset.range M_f) →
        Tendsto (fun snr : ℝ ↦ ∑ i ∈ s, wi i * ai i ^ p * (K (ai i / snr) / (ai i / snr) ^ p))
          atTop (𝓝 (∑ i ∈ s, wi i * ai i ^ p * fsoDominantCoeff ω α β)) := fun s ↦ by
      refine Finset.induction_on s (fun _ ↦ by simp) fun i s hi ih hs ↦ ?_
      simp only [Finset.sum_insert hi]
      exact (tendsto_const_nhds.mul (hK.comp (tendsto_div_nhdsGT_zero
        (hai_pos i (hs i (Finset.mem_insert_self i s)))))).add
        (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    refine (tendsto_const_nhds.mul (hsum (Finset.range M_f) fun _ h ↦ h)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    dsimp only [fsoQuadOutage]
    rw [← mul_assoc, mul_comm (snr ^ p), mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : 0 < ai i := hai_pos i hi
    have harg : C / snr * bi i * Real.sqrt γ_th = ai i / snr := by dsimp [ai]; ring
    change _ * (wi i * ai i ^ p * (K (ai i / snr) / (ai i / snr) ^ p)) =
      _ * snr ^ p * (wi i * K (C / snr * bi i * Real.sqrt γ_th))
    rw [harg, Real.div_rpow hai.le hsnr.le]
    have haip := (Real.rpow_pos_of_pos hai p).ne'; have hsnrp := (Real.rpow_pos_of_pos hsnr p).ne'
    field_simp

private lemma fsoCovProbApprox_outage_eq (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) :
    1 - fsoCovProbApprox M_f R H_U H_S ξ₀ Ξ ω α β γ_th =
      fsoQuadOutage M_f R H_U H_S ξ₀ ω α β γ_th (fsoMeijerG3124 ω α β) Ξ := by
  rw [fsoCovProbApprox_def, sub_sub_cancel, fsoSnrCDFApprox_def, fsoQuadOutage]
  dsimp only
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

private lemma fsoAsympCovProb_outage_eq (M_f : ℕ) (R H_U H_S ξ₀ Ξ ω α β γ_th : ℝ) :
    1 - fsoAsympCovProb M_f R H_U H_S ξ₀ Ξ ω α β γ_th =
      fsoQuadOutage M_f R H_U H_S ξ₀ ω α β γ_th (fsoAsympKernelSum ω α β) Ξ := by
  rw [fsoAsympCovProb_def, sub_sub_cancel, fsoQuadOutage]

/-- The diversity order of `fsoAsympCovProb` with respect to optical SNR
$\bar{\gamma}_{\mathrm{opt}} = P_{\rm S}/\sqrt{N_{\rm F}}$ ($\Xi = C/\bar{\gamma}_{\mathrm{opt}}$)
is $\min\{\omega^2, \alpha, \beta\}$ (Section III-C, Corollary 1, Eq. (19)). -/
theorem fsoDiversityOrder_optical_eq {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    diversityOrder (fun snr ↦ fsoAsympCovProb M_f R H_U H_S ξ₀ (C / snr) ω α β γ_th) =
      min (ω ^ 2) (min α β) := by
  obtain ⟨hL, ht⟩ := fsoQuad_rpow_tendsto hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ (fsoAsympKernelSum_div_rpow_tendsto (ω := ω) (α := α) (β := β))
  simp_rw [← fsoAsympCovProb_outage_eq] at ht
  rw [diversityOrder_def]
  exact (diversityOrder_tendsto_of_rpow_tendsto hL ht).limUnder_eq

/-- The diversity order of `fsoAsympCovProb` with respect to electrical SNR
$\bar{\gamma} = P_{\rm S}^2 / N_{\rm F}$ ($\Xi = C / \sqrt{\bar{\gamma}}$) is
$\frac{1}{2}\min\{\omega^2, \alpha, \beta\}$ (Section III-B–C, Theorem 2 & Corollary 1,
Eqs. (18)–(19)). -/
theorem fsoDiversityOrder_electrical_eq {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    diversityOrder (fun snr ↦ fsoAsympCovProb M_f R H_U H_S ξ₀ (C / Real.sqrt snr) ω α β γ_th) =
      (1 / 2) * min (ω ^ 2) (min α β) := by
  obtain ⟨hL, ht⟩ := fsoQuad_rpow_tendsto hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ (fsoAsympKernelSum_div_rpow_tendsto (ω := ω) (α := α) (β := β))
  simp_rw [← fsoAsympCovProb_outage_eq] at ht
  exact diversityOrder_sqrt_of_tendsto (diversityOrder_tendsto_of_rpow_tendsto hL ht)

/-- **Theorem 2 (Eq. (18), optical SNR scaling)**: The ratio of the Chebyshev–Gauss quadrature
FSO outage probability `1 - fsoCovProbApprox` to its three-term asymptotic expansion
`1 - fsoAsympCovProb` converges to `1` as optical SNR $\bar{\gamma}_{\mathrm{opt}} \to \infty$. -/
theorem fsoCovProbApprox_asymp_ratio_tendsto_one_optical {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    Tendsto (fun snr ↦
        (1 - fsoCovProbApprox M_f R H_U H_S ξ₀ (C / snr) ω α β γ_th) /
          (1 - fsoAsympCovProb M_f R H_U H_S ξ₀ (C / snr) ω α β γ_th))
      atTop (𝓝 1) := by
  obtain ⟨hL, hnum⟩ := fsoQuad_rpow_tendsto hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ (fsoMeijerG3124_bounds_and_tendsto hω hα hβ hωα hωβ hαβ).2
  obtain ⟨_, hden⟩ := fsoQuad_rpow_tendsto hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ (fsoAsympKernelSum_div_rpow_tendsto (ω := ω) (α := α) (β := β))
  simp_rw [← fsoCovProbApprox_outage_eq] at hnum
  simp_rw [← fsoAsympCovProb_outage_eq] at hden
  have hdiv := hnum.div hden hL.ne'
  rw [div_self hL.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  simp only [Pi.div_apply]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hsnr _).ne'

/-- **Theorem 2 (Eq. (18), electrical SNR scaling)**: The ratio of the Chebyshev–Gauss quadrature
FSO outage probability `1 - fsoCovProbApprox` to `1 - fsoAsympCovProb` converges to `1` as
electrical SNR $\bar{\gamma} \to \infty$ ($\Xi = C / \sqrt{\bar{\gamma}}$). -/
theorem fsoCovProbApprox_asymp_ratio_tendsto_one_electrical {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    Tendsto (fun snr ↦
        (1 - fsoCovProbApprox M_f R H_U H_S ξ₀ (C / Real.sqrt snr) ω α β γ_th) /
          (1 - fsoAsympCovProb M_f R H_U H_S ξ₀ (C / Real.sqrt snr) ω α β γ_th))
      atTop (𝓝 1) :=
  (fsoCovProbApprox_asymp_ratio_tendsto_one_optical hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ
    hγ hωα hωβ hαβ).comp tendsto_sqrt_atTop

/-- **Corollary 1 (Eq. (19), quadrature coverage, optical SNR)**: The diversity order of
`fsoCovProbApprox` under optical SNR scaling $\Xi = C / \bar{\gamma}_{\mathrm{opt}}$ equals
$\min\{\omega^2, \alpha, \beta\}$. -/
theorem fsoDiversityOrder_approx_optical_eq {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    diversityOrder (fun snr ↦ fsoCovProbApprox M_f R H_U H_S ξ₀ (C / snr) ω α β γ_th) =
      min (ω ^ 2) (min α β) := by
  obtain ⟨hL, ht⟩ := fsoQuad_rpow_tendsto hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ (fsoMeijerG3124_bounds_and_tendsto hω hα hβ hωα hωβ hαβ).2
  simp_rw [← fsoCovProbApprox_outage_eq] at ht
  rw [diversityOrder_def]
  exact (diversityOrder_tendsto_of_rpow_tendsto hL ht).limUnder_eq

/-- **Corollary 1 (Eq. (19), quadrature coverage, electrical SNR)**: The diversity order of
`fsoCovProbApprox` under electrical SNR scaling $\Xi = C / \sqrt{\bar{\gamma}}$ equals
$\frac{1}{2}\min\{\omega^2, \alpha, \beta\}$. -/
theorem fsoDiversityOrder_approx_electrical_eq {M_f : ℕ} (hM : 1 ≤ M_f)
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    diversityOrder (fun snr ↦ fsoCovProbApprox M_f R H_U H_S ξ₀ (C / Real.sqrt snr) ω α β γ_th) =
      (1 / 2) * min (ω ^ 2) (min α β) := by
  obtain ⟨hL, ht⟩ := fsoQuad_rpow_tendsto hM hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ (fsoMeijerG3124_bounds_and_tendsto hω hα hβ hωα hωβ hαβ).2
  simp_rw [← fsoCovProbApprox_outage_eq] at ht
  exact diversityOrder_sqrt_of_tendsto (diversityOrder_tendsto_of_rpow_tendsto hL ht)

private def fsoExactLimit (R H_U H_S ξ₀ C ω α β γ_th : ℝ) : ℝ :=
  let p := min (ω ^ 2) (min α β)
  (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) * fsoDominantCoeff ω α β *
    (C * Real.sqrt γ_th) ^ p *
    ∫ y in (fsoMinDist H_S) ^ 2..fsoTrueMaxDistSq R H_U H_S ξ₀,
      y ^ p * fsoDistSqPDFTrue R H_U H_S ξ₀ y

private lemma fsoExact_rpow_tendsto {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    let p := min (ω ^ 2) (min α β)
    0 < fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th ∧
      Tendsto (fun snr : ℝ ↦
        snr ^ p * (1 - fsoCovProbExact R H_U H_S ξ₀ (C / snr) ω α β γ_th))
        atTop (𝓝 (fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th)) ∧
      Tendsto (fun snr : ℝ ↦
        snr ^ p * ∫ y in (fsoMinDist H_S) ^ 2..fsoTrueMaxDistSq R H_U H_S ξ₀,
          (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
            fsoAsympKernelSum ω α β ((C / snr) * y * Real.sqrt γ_th) *
            fsoDistSqPDFTrue R H_U H_S ξ₀ y)
        atTop (𝓝 (fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th)) := by
  intro p
  obtain ⟨hL_pos, hV_pos, _, hd_lt, _, hbw_bt⟩ :=
    fso_geom_support_bounds hR hHU hHS hξ₀ hξπ2 hcos
  set a := (fsoMinDist H_S) ^ 2
  set b := fsoTrueMaxDistSq R H_U H_S ξ₀
  have ha_pos : 0 < a := by dsimp [a]; rw [fsoMinDist_def]; exact sq_pos_of_pos hHS
  have hab : a < b := by dsimp [a, b]; rw [fsoTrueMaxDistSq_def]; linarith
  let ρ : ℝ → ℝ := fsoDistSqPDFTrue R H_U H_S ξ₀
  let g_ρ : ℝ → ℝ := fun y ↦
    Real.pi / (2 * sphericalConeShellVolume R H_U ξ₀ * fsoAxisDistance R H_U H_S) *
      ((fsoTau2 R H_U H_S ξ₀ y) ^ 2 - (fsoTau1 R H_U H_S y) ^ 2)
  have hg_cont : Continuous g_ρ := by dsimp [g_ρ]; simp only [fsoTau1_def, fsoTau2_def]; fun_prop
  have hρ_eq : ∀ y ∈ Icc a b, ρ y = g_ρ y := fun y hy ↦ fsoDistSqPDFTrue_of_mem hy.1 hy.2
  have hρ_nn : ∀ y ∈ Icc a b, 0 ≤ ρ y := fun y hy ↦ by
    rw [hρ_eq y hy]
    have hy1 : H_S ^ 2 ≤ y := by simpa [a, fsoMinDist_def] using hy.1
    have hy2 : y ≤ R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
        2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀ := by
      simpa [b, fsoTrueMaxDistSq_def] using hy.2
    obtain ⟨ht1R, ht12, _⟩ := fsoTau_bounds_of_mem hR hHU hHS hξ₀ hξπ2 hcos hsin hy1 hy2
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_pow_left₀ (le_trans hR.le ht1R) ht12 2))
  have hcont_pow_g : ∀ e : ℝ, ContinuousOn (fun y : ℝ ↦ y ^ e * g_ρ y) (Icc a b) := fun e ↦
    (ContinuousOn.rpow_const (f := id) continuousOn_id fun y (hy : y ∈ Icc a b) ↦
      Or.inl (ha_pos.trans_le hy.1).ne').mul hg_cont.continuousOn
  have hint_pow_ρ : ∀ e : ℝ, IntegrableOn (fun y : ℝ ↦ y ^ e * ρ y) (Ioc a b) := fun e ↦
    ((hcont_pow_g e).integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun y hy ↦ by rw [hρ_eq y ⟨hy.1.le, hy.2⟩]) measurableSet_Ioc
  have hc_pos : 0 < fsoDominantCoeff ω α β := fso_asymp_dominant_coeff_pos hω hα hβ hωα hωβ hαβ
  have hpref_pos : 0 < ω ^ 2 / (Real.Gamma α * Real.Gamma β) := by
    have hgα := Real.Gamma_pos_of_pos hα; have hgβ := Real.Gamma_pos_of_pos hβ; positivity
  have hCrt_pos : 0 < C * Real.sqrt γ_th := mul_pos hC (Real.sqrt_pos.mpr hγ)
  have hint_pos : 0 < ∫ y in a..b, y ^ p * ρ y := by
    have hcongr : (∫ y in a..b, y ^ p * ρ y) = ∫ y in a..b, y ^ p * g_ρ y :=
      intervalIntegral.integral_congr fun y hy ↦ by rw [uIcc_of_le hab.le] at hy; rw [hρ_eq y hy]
    rw [hcongr]
    refine intervalIntegral.integral_pos hab (hcont_pow_g p)
      (fun y hy ↦ mul_nonneg (Real.rpow_nonneg (ha_pos.trans hy.1).le p)
        (by rw [← hρ_eq y ⟨hy.1.le, hy.2⟩]; exact hρ_nn y ⟨hy.1.le, hy.2⟩)) ?_
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have ha_eq : a = H_S ^ 2 := by dsimp [a]; rw [fsoMinDist_def]
    have hb_eq : b = R ^ 2 + (fsoAxisDistance R H_U H_S) ^ 2 -
        2 * R * fsoAxisDistance R H_U H_S * Real.cos ξ₀ := fsoTrueMaxDistSq_def _ _ _ _
    have ht1R : R ≤ fsoTau1 R H_U H_S ((a + b) / 2) := by rw [fsoTau1_def]; exact le_max_left _ _
    have hlt := fsoTau_strict_lt_of_mem (x := (a + b) / 2) hR hHU hHS hξ₀ hξπ2 hcos hsin
      (by linarith) (by linarith)
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) p) (mul_pos (by positivity)
      (sub_pos.mpr (pow_lt_pow_left₀ hlt (le_trans hR.le ht1R) (by decide : 2 ≠ 0))))
  have hLim_pos : 0 < fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th := by
    dsimp [fsoExactLimit]
    exact mul_pos (mul_pos (mul_pos hpref_pos hc_pos) (Real.rpow_pos_of_pos hCrt_pos p)) hint_pos
  obtain ⟨hG_bounds, hG_tendsto⟩ := fsoMeijerG3124_bounds_and_tendsto hω hα hβ hωα hωβ hαβ
  have hnum : Tendsto (fun snr : ℝ ↦
        snr ^ p * (1 - fsoCovProbExact R H_U H_S ξ₀ (C / snr) ω α β γ_th))
      atTop (𝓝 (fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th)) := by
    let F : ℝ → ℝ → ℝ := fun snr y ↦
      snr ^ p * (fsoMeijerG3124 ω α β ((C / snr) * y * Real.sqrt γ_th) * ρ y)
    let bound : ℝ → ℝ := fun y ↦ fsoDominantCoeff ω α β * (C * Real.sqrt γ_th) ^ p * (y ^ p * ρ y)
    have hF_meas : ∀ snr : ℝ, AEStronglyMeasurable (F snr) (volume.restrict (Ioc a b)) := fun snr ↦
      ((((fsoMeijerG3124_measurable hω hα hβ).comp
        ((measurable_const.mul measurable_id).mul_const _)).aestronglyMeasurable.mul
        (hg_cont.aestronglyMeasurable.congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦
            (hρ_eq y ⟨hy.1.le, hy.2⟩).symm))).const_mul (snr ^ p))
    have hF_bound : ∀ᶠ snr in atTop, ∀ᵐ y ∂volume.restrict (Ioc a b), ‖F snr y‖ ≤ bound y := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hy_pos : 0 < y := ha_pos.trans hy.1
      have hz_pos : 0 < (C / snr) * y * Real.sqrt γ_th := by
        have := Real.sqrt_pos.mpr hγ; positivity
      obtain ⟨hG_nn, hG_le⟩ := hG_bounds _ hz_pos
      have hρy_nn : 0 ≤ ρ y := hρ_nn y ⟨hy.1.le, hy.2⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hsnr.le p) (mul_nonneg hG_nn hρy_nn))]
      have hpow_eq : snr ^ p * ((C / snr) * y * Real.sqrt γ_th) ^ p =
          (C * Real.sqrt γ_th) ^ p * y ^ p := by
        rw [show (C / snr) * y * Real.sqrt γ_th = (C * Real.sqrt γ_th * y) / snr by ring,
          Real.div_rpow (mul_pos hCrt_pos hy_pos).le hsnr.le, Real.mul_rpow hCrt_pos.le hy_pos.le,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos hsnr p).ne']
      calc F snr y ≤ snr ^ p * (fsoDominantCoeff ω α β *
            ((C / snr) * y * Real.sqrt γ_th) ^ p * ρ y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG_le hρy_nn)
            (Real.rpow_nonneg hsnr.le p)
        _ = fsoDominantCoeff ω α β * (snr ^ p * ((C / snr) * y * Real.sqrt γ_th) ^ p) * ρ y := by
          ring
        _ = bound y := by rw [hpow_eq]; dsimp [bound]; ring
    have hF_lim : ∀ᵐ y ∂volume.restrict (Ioc a b),
        Tendsto (fun snr : ℝ ↦ F snr y) atTop (𝓝 (bound y)) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
      have hy_pos : 0 < y := ha_pos.trans hy.1
      have harg_pos : 0 < C * y * Real.sqrt γ_th := by have := Real.sqrt_pos.mpr hγ; positivity
      have hlim_y : Tendsto (fun snr : ℝ ↦ (C * Real.sqrt γ_th) ^ p * (y ^ p * ρ y) *
          (fsoMeijerG3124 ω α β ((C * y * Real.sqrt γ_th) / snr) /
            ((C * y * Real.sqrt γ_th) / snr) ^ p)) atTop (𝓝 (bound y)) := by
        rw [show bound y = (C * Real.sqrt γ_th) ^ p * (y ^ p * ρ y) * fsoDominantCoeff ω α β by
          dsimp [bound]; ring]
        exact tendsto_const_nhds.mul (hG_tendsto.comp (tendsto_div_nhdsGT_zero harg_pos))
      refine hlim_y.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
      have hpow_ne := (mul_pos (Real.rpow_pos_of_pos hCrt_pos p)
        (Real.rpow_pos_of_pos hy_pos p)).ne'
      have hsnrp := (Real.rpow_pos_of_pos hsnr p).ne'
      rw [show (C * y * Real.sqrt γ_th) / snr = (C * Real.sqrt γ_th * y) / snr by ring,
        Real.div_rpow (mul_pos hCrt_pos hy_pos).le hsnr.le, Real.mul_rpow hCrt_pos.le hy_pos.le]
      dsimp [F]; rw [show (C / snr) * y * Real.sqrt γ_th = (C * Real.sqrt γ_th * y) / snr by ring]
      field_simp [hpow_ne]
    have hmul_lim := (tendsto_const_nhds (x := ω ^ 2 / (Real.Gamma α * Real.Gamma β))).mul
      (tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hF_meas)
        hF_bound ((hint_pow_ρ p).const_mul _) hF_lim)
    rw [show (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) * ∫ y in Ioc a b, bound y =
        fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th by
      dsimp [bound, fsoExactLimit]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hab.le]; ring] at hmul_lim
    refine hmul_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr _
    rw [fsoCovProbExact_def, sub_sub_cancel, fsoSnrCDFExact_def,
      intervalIntegral.integral_of_le hab.le]
    have hpull : (∫ y in Ioc a b, fsoCondSnrCDF (C / snr) ω α β y γ_th * ρ y) =
      (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
        ∫ y in Ioc a b, fsoMeijerG3124 ω α β ((C / snr) * y * Real.sqrt γ_th) * ρ y := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ by rw [fsoCondSnrCDF_def, mul_assoc]
    dsimp only [F]; rw [hpull, integral_const_mul (snr ^ p)]; ring
  have hden : Tendsto (fun snr : ℝ ↦
        snr ^ p * ∫ y in a..b, (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
          fsoAsympKernelSum ω α β ((C / snr) * y * Real.sqrt γ_th) * ρ y)
      atTop (𝓝 (fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th)) := by
    have hterm : ∀ e c : ℝ, p ≤ e →
        Tendsto (fun snr : ℝ ↦
          c * (C * Real.sqrt γ_th) ^ e * (∫ y in a..b, y ^ e * ρ y) * snr ^ (p - e))
          atTop (𝓝 (if e = p then c * (C * Real.sqrt γ_th) ^ p * (∫ y in a..b, y ^ p * ρ y)
            else 0)) := fun e c hpe ↦ by
      rcases eq_or_lt_of_le hpe with heq | hlt
      · rw [ite_eq_left_iff.mpr fun h ↦ (h heq.symm).elim, heq]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr _; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith]
        have h0 : Tendsto (fun snr : ℝ ↦ snr ^ (p - e)) atTop (𝓝 0) := by
          rw [show (fun snr : ℝ ↦ snr ^ (p - e)) = fun snr : ℝ ↦ snr ^ (-(e - p)) by
            ext snr; ring_nf]
          exact tendsto_rpow_neg_atTop (sub_pos.mpr hlt)
        simpa using tendsto_const_nhds.mul h0
    let c1 := Real.Gamma (α - ω ^ 2) * Real.Gamma (β - ω ^ 2) / ω ^ 2
    let c2 := Real.Gamma (ω ^ 2 - α) * Real.Gamma (β - α) / (α * Real.Gamma (ω ^ 2 + 1 - α))
    let c3 := Real.Gamma (ω ^ 2 - β) * Real.Gamma (α - β) / (β * Real.Gamma (ω ^ 2 + 1 - β))
    have hsum := (tendsto_const_nhds (x := ω ^ 2 / (Real.Gamma α * Real.Gamma β))).mul
      (((hterm (ω ^ 2) c1 (min_le_left _ _)).add
        (hterm α c2 (le_trans (min_le_right _ _) (min_le_left _ _)))).add
        (hterm β c3 (le_trans (min_le_right _ _) (min_le_right _ _))))
    rw [show (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
        ((if ω ^ 2 = p then c1 * (C * Real.sqrt γ_th) ^ p * (∫ y in a..b, y ^ p * ρ y) else 0) +
         (if α = p then c2 * (C * Real.sqrt γ_th) ^ p * (∫ y in a..b, y ^ p * ρ y) else 0) +
         (if β = p then c3 * (C * Real.sqrt γ_th) ^ p * (∫ y in a..b, y ^ p * ρ y) else 0)) =
        fsoExactLimit R H_U H_S ξ₀ C ω α β γ_th by
      dsimp [fsoExactLimit, fsoDominantCoeff, c1, c2, c3]; split_ifs <;> ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
    have hint_t : ∀ e c : ℝ, IntervalIntegrable (fun y : ℝ ↦
        c * (C * Real.sqrt γ_th) ^ e * snr ^ (-e) * (y ^ e * ρ y)) volume a b := fun e _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr ((hint_pow_ρ e).const_mul _)
    have hcongr : (∫ y in a..b, (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
          fsoAsympKernelSum ω α β ((C / snr) * y * Real.sqrt γ_th) * ρ y) =
        (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
          ((c1 * (C * Real.sqrt γ_th) ^ (ω ^ 2) * snr ^ (-(ω ^ 2)) *
              ∫ y in a..b, y ^ (ω ^ 2) * ρ y) +
           (c2 * (C * Real.sqrt γ_th) ^ α * snr ^ (-α) * ∫ y in a..b, y ^ α * ρ y) +
           (c3 * (C * Real.sqrt γ_th) ^ β * snr ^ (-β) * ∫ y in a..b, y ^ β * ρ y)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hint_t (ω ^ 2) c1) (hint_t α c2),
        ← intervalIntegral.integral_add ((hint_t (ω ^ 2) c1).add (hint_t α c2)) (hint_t β c3),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le hab.le] at hy
      have hpow_e : ∀ e : ℝ, ((C / snr) * y * Real.sqrt γ_th) ^ e =
          (C * Real.sqrt γ_th) ^ e * snr ^ (-e) * y ^ e := fun e ↦ by
        rw [show (C / snr) * y * Real.sqrt γ_th = (C * Real.sqrt γ_th) * snr⁻¹ * y by ring,
          Real.mul_rpow (mul_pos hCrt_pos (inv_pos.mpr hsnr)).le (ha_pos.trans_le hy.1).le,
          Real.mul_rpow hCrt_pos.le (inv_nonneg.mpr hsnr.le), Real.inv_rpow hsnr.le,
          Real.rpow_neg hsnr.le]
      rw [fsoAsympKernelSum_def, hpow_e (ω ^ 2), hpow_e α, hpow_e β]; dsimp [c1, c2, c3]; ring
    have hadd_e : ∀ e : ℝ, snr ^ (p - e) = snr ^ p * snr ^ (-e) := fun e ↦ by
      rw [← Real.rpow_add hsnr, sub_eq_add_neg]
    rw [hcongr, hadd_e (ω ^ 2), hadd_e α, hadd_e β]; ring
  exact ⟨hLim_pos, hnum, hden⟩

/-- **Theorem 2 (Eq. (18), exact integral, optical SNR)**: The ratio of the exact unconditional
FSO outage probability `1 - fsoCovProbExact` to its exact-integral asymptotic counterpart using
`fsoAsympKernelSum` converges to `1` as optical SNR $\bar{\gamma}_{\mathrm{opt}} \to \infty$. -/
theorem fsoCovProbExact_asymp_ratio_tendsto_one_optical
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    Tendsto (fun snr ↦
        (1 - fsoCovProbExact R H_U H_S ξ₀ (C / snr) ω α β γ_th) /
          (∫ y in (fsoMinDist H_S) ^ 2..fsoTrueMaxDistSq R H_U H_S ξ₀,
            (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
              fsoAsympKernelSum ω α β ((C / snr) * y * Real.sqrt γ_th) *
              fsoDistSqPDFTrue R H_U H_S ξ₀ y))
      atTop (𝓝 1) := by
  obtain ⟨hL, hnum, hden⟩ :=
    fsoExact_rpow_tendsto hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ hωα hωβ hαβ
  have hdiv := hnum.div hden hL.ne'
  rw [div_self hL.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with snr hsnr
  simp only [Pi.div_apply]
  exact mul_div_mul_left _ _ (Real.rpow_pos_of_pos hsnr _).ne'

/-- **Theorem 2 (Eq. (18), exact integral, electrical SNR)**: The ratio of the exact unconditional
FSO outage probability `1 - fsoCovProbExact` to its exact-integral asymptotic counterpart converges
to `1` as electrical SNR $\bar{\gamma} \to \infty$ ($\Xi = C / \sqrt{\bar{\gamma}}$). -/
theorem fsoCovProbExact_asymp_ratio_tendsto_one_electrical
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    Tendsto (fun snr ↦
        (1 - fsoCovProbExact R H_U H_S ξ₀ (C / Real.sqrt snr) ω α β γ_th) /
          (∫ y in (fsoMinDist H_S) ^ 2..fsoTrueMaxDistSq R H_U H_S ξ₀,
            (ω ^ 2 / (Real.Gamma α * Real.Gamma β)) *
              fsoAsympKernelSum ω α β ((C / Real.sqrt snr) * y * Real.sqrt γ_th) *
              fsoDistSqPDFTrue R H_U H_S ξ₀ y))
      atTop (𝓝 1) :=
  (fsoCovProbExact_asymp_ratio_tendsto_one_optical hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ
    hωα hωβ hαβ).comp tendsto_sqrt_atTop

/-- **Corollary 1 (Eq. (19), exact integral coverage, optical SNR)**: The diversity order of
`fsoCovProbExact` under optical SNR scaling $\Xi = C / \bar{\gamma}_{\mathrm{opt}}$ equals
$\min\{\omega^2, \alpha, \beta\}$. -/
theorem fsoDiversityOrder_exact_optical_eq
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    diversityOrder (fun snr ↦ fsoCovProbExact R H_U H_S ξ₀ (C / snr) ω α β γ_th) =
      min (ω ^ 2) (min α β) := by
  obtain ⟨hL, hnum, _⟩ :=
    fsoExact_rpow_tendsto hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ hωα hωβ hαβ
  rw [diversityOrder_def]
  exact (diversityOrder_tendsto_of_rpow_tendsto hL hnum).limUnder_eq

/-- **Corollary 1 (Eq. (19), exact integral coverage, electrical SNR)**: The diversity order of
`fsoCovProbExact` under electrical SNR scaling $\Xi = C / \sqrt{\bar{\gamma}}$ equals
$\frac{1}{2}\min\{\omega^2, \alpha, \beta\}$. -/
theorem fsoDiversityOrder_exact_electrical_eq
    {R H_U H_S ξ₀ C ω α β γ_th : ℝ}
    (hR : 0 < R) (hHU : 0 < H_U) (hHS : 0 < H_S)
    (hξ₀ : 0 < ξ₀) (hξπ2 : ξ₀ < Real.pi / 2)
    (hcos : R + H_U ≤ fsoAxisDistance R H_U H_S * Real.cos ξ₀)
    (hsin : fsoAxisDistance R H_U H_S * Real.sin ξ₀ ≤ H_S)
    (hC : 0 < C) (hω : 0 < ω) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ_th)
    (hωα : ω ^ 2 ≠ α) (hωβ : ω ^ 2 ≠ β) (hαβ : α ≠ β) :
    diversityOrder (fun snr ↦ fsoCovProbExact R H_U H_S ξ₀ (C / Real.sqrt snr) ω α β γ_th) =
      (1 / 2) * min (ω ^ 2) (min α β) := by
  obtain ⟨hL, hnum, _⟩ :=
    fsoExact_rpow_tendsto hR hHU hHS hξ₀ hξπ2 hcos hsin hC hω hα hβ hγ hωα hωβ hαβ
  exact diversityOrder_sqrt_of_tendsto (diversityOrder_tendsto_of_rpow_tendsto hL hnum)

end Papers.arxiv_2010_12875
