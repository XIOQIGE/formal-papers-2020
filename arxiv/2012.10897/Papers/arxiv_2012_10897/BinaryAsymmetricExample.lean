module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Achieving positive
   rates with predetermined dictionaries", arXiv:2012.10897 (v1),
   https://arxiv.org/abs/2012.10897v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import Papers.arxiv_2012_10897.GeneralChannel

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section 3 Example: Binary Asymmetric Channel and Figure 1 Witness

Formalization of the binary asymmetric channel example from Section 3 of Ganesan (2020),
*Achieving positive rates with predetermined dictionaries* (`arXiv:2012.10897v1`):
canonical `InformationTheory.binaryAsymmetricChannel p₀ p₁` on `Bool`, exact base-`2` marginal
and conditional entropies under the uniform binary input distribution `PMF.uniformFintype Bool`,
the rate-threshold formula `α₀ = H(p) + H(p + Δ) + 1 - H((1 - Δ) / 2)`,
predetermined-dictionary and unrestricted rate achievability corollaries, and the concrete Figure 1
verification at `Δ = 0.05`, `p = 0.08`.

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2012_10897.pmfEntropyBase_uniformFintype_bool`: `H(X) = 1`.
* `Papers.arxiv_2012_10897.toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false`,
  `Papers.arxiv_2012_10897.pmfEntropyBase_channelOutputPMF_binaryAsymmetricChannel`:
  output probability `(1 - p₀ + p₁) / 2` and entropy `H(Y) = H(q)`.
* `Papers.arxiv_2012_10897.condEntropyYGivenXBase_uniformFintype_binaryAsymmetricChannel`,
  `Papers.arxiv_2012_10897.condEntropyXGivenYBase_uniformFintype_binaryAsymmetricChannel`:
  exact conditional entropies `H(Y | X)` and `H(X | Y)`.
* `Papers.arxiv_2012_10897.bacThreshold`,
  `Papers.arxiv_2012_10897.condEntropy_sum_binaryAsymmetricChannel`: threshold
  `α₀ = H(p) + H(p + Δ) + 1 - H((1 - Δ) / 2) = H(Y | X) + H(X | Y)`.
* `Papers.arxiv_2012_10897.binaryAsymmetricChannel_positive_rate_achievable`,
  `Papers.arxiv_2012_10897.binaryAsymmetricChannel_unrestricted_achievable`:
  predetermined-dictionary and unrestricted rate achievability for the binary asymmetric channel.
* `Papers.arxiv_2012_10897.bacThreshold_witness_lt_one`,
  `Papers.arxiv_2012_10897.exists_binaryAsymmetricChannel_figure1_positive_rate`:
  exact verification of positive achievable rate at Figure 1 parameters `Δ = 0.05`, `p = 0.08`.
-/

public section

namespace Papers.arxiv_2012_10897

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory Filter

section ChannelAndEntropies

private lemma qaryEntropyBase_two_eq (x : ℝ) :
    Real.qaryEntropyBase 2 x = (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2 := by
  rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma pmfEntropyBase_bool_eq (p : PMF Bool) :
    pmfEntropyBase 2 p = Real.qaryEntropyBase 2 (p false).toReal := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using p.sum_toReal_eq_one
  have hp1 : (p true).toReal = 1 - (p false).toReal := by linarith
  rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_bool, hp1, qaryEntropyBase_two_eq, add_comm]

/-- Base-`2` entropy of the uniform distribution on `Bool` equals `1`. -/
theorem pmfEntropyBase_uniformFintype_bool :
    pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  rw [pmfEntropyBase_bool_eq]
  have h0 : (PMF.uniformFintype Bool false).toReal = 1 / 2 := by
    simp [PMF.uniformFintype_apply, Fintype.card_bool]
  rw [h0, Real.qaryEntropyBase_two_half]

/-- Under the uniform input distribution on `Bool`, the output marginal probability of `false`
through `InformationTheory.binaryAsymmetricChannel p₀ p₁` is `(1 - p₀ + p₁) / 2`. -/
theorem toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false
    (p₀ p₁ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    (channelOutputPMF (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1) false).toReal =
      (1 - p₀ + p₁) / 2 := by
  rw [toReal_channelOutputPMF_apply, Fintype.sum_bool]
  simp_rw [toReal_binaryAsymmetricChannel_apply]
  have hu : ∀ x : Bool, (PMF.uniformFintype Bool x).toReal = 1 / 2 := fun x ↦ by
    simp [PMF.uniformFintype_apply, Fintype.card_bool]
  rw [hu true, hu false]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- Base-`2` output entropy `H(Y)` under uniform input on `binaryAsymmetricChannel p₀ p₁` equals
`H((1 - p₀ + p₁) / 2)`. -/
theorem pmfEntropyBase_channelOutputPMF_binaryAsymmetricChannel
    (p₀ p₁ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    pmfEntropyBase 2 (channelOutputPMF (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1)) =
      Real.qaryEntropyBase 2 ((1 - p₀ + p₁) / 2) := by
  rw [pmfEntropyBase_bool_eq,
    toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false]

/-- Conditional entropy `H(Y | X)` under uniform input on `binaryAsymmetricChannel p₀ p₁` equals
`(H(p₀) + H(p₁)) / 2`. -/
theorem condEntropyYGivenXBase_uniformFintype_binaryAsymmetricChannel
    (p₀ p₁ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    condEntropyYGivenXBase (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1) =
      (Real.qaryEntropyBase 2 p₀ + Real.qaryEntropyBase 2 p₁) / 2 := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [condEntropyYGivenXBase_eq_sum, Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool]
  have hu : ∀ x : Bool, (PMF.uniformFintype Bool x).toReal = 1 / 2 := fun x ↦ by
    simp [PMF.uniformFintype_apply, Fintype.card_bool]
  have hW_false : pmfShannonEntropyReal
      (binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1 false) =
      Real.log 2 * Real.qaryEntropyBase 2 p₀ := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp_rw [toReal_binaryAsymmetricChannel_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [qaryEntropyBase_two_eq]
    field_simp [hlog2]
  have hW_true : pmfShannonEntropyReal
      (binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1 true) =
      Real.log 2 * Real.qaryEntropyBase 2 p₁ := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp_rw [toReal_binaryAsymmetricChannel_apply]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [qaryEntropyBase_two_eq]
    field_simp [hlog2]
    ring
  rw [hu true, hu false, hW_true, hW_false]
  field_simp [hlog2]
  ring

/-- Conditional entropy `H(X | Y)` under uniform input on `binaryAsymmetricChannel p₀ p₁` equals
`(H(p₀) + H(p₁)) / 2 + 1 - H((1 - p₀ + p₁) / 2)`. -/
theorem condEntropyXGivenYBase_uniformFintype_binaryAsymmetricChannel
    (p₀ p₁ : ℝ) (hp₀0 : 0 ≤ p₀) (hp₀1 : p₀ ≤ 1) (hp₁0 : 0 ≤ p₁) (hp₁1 : p₁ ≤ 1) :
    condEntropyXGivenYBase (PMF.uniformFintype Bool)
      (binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1) =
      (Real.qaryEntropyBase 2 p₀ + Real.qaryEntropyBase 2 p₁) / 2 + 1 -
        Real.qaryEntropyBase 2 ((1 - p₀ + p₁) / 2) := by
  let pX := PMF.uniformFintype Bool
  let W := binaryAsymmetricChannel p₀ p₁ hp₀0 hp₀1 hp₁0 hp₁1
  have hdiff : condEntropyXGivenYBase pX W =
      condEntropyYGivenXBase pX W + pmfEntropyBase 2 pX -
        pmfEntropyBase 2 (channelOutputPMF pX W) := by
    rw [condEntropyXGivenYBase_def, condEntropyYGivenXBase_def, Fintype.card_bool]
    ring
  rw [hdiff, condEntropyYGivenXBase_uniformFintype_binaryAsymmetricChannel,
    pmfEntropyBase_uniformFintype_bool,
    pmfEntropyBase_channelOutputPMF_binaryAsymmetricChannel]

end ChannelAndEntropies

section ThresholdAndRates

/-- Rate-loss threshold `α₀(p, Δ) = H(p) + H(p + Δ) + 1 - H((1 - Δ) / 2)` for the binary
asymmetric channel with `p₀ = p` and `p₁ = p + Δ`. -/
def bacThreshold (p Δ : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 p + Real.qaryEntropyBase 2 (p + Δ) + 1 -
    Real.qaryEntropyBase 2 ((1 - Δ) / 2)

/-- Definitional unfolding of `bacThreshold`. -/
lemma bacThreshold_def (p Δ : ℝ) :
    bacThreshold p Δ =
      Real.qaryEntropyBase 2 p + Real.qaryEntropyBase 2 (p + Δ) + 1 -
        Real.qaryEntropyBase 2 ((1 - Δ) / 2) := by rfl

/-- When `p₀ = p` and `p₁ = p + Δ`, the conditional-entropy sum `H(Y | X) + H(X | Y)` under
the uniform binary input distribution equals `bacThreshold p Δ`. -/
theorem condEntropy_sum_binaryAsymmetricChannel
    (p Δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpΔ0 : 0 ≤ p + Δ) (hpΔ1 : p + Δ ≤ 1) :
    condEntropyYGivenXBase (PMF.uniformFintype Bool)
        (binaryAsymmetricChannel p (p + Δ) hp0 hp1 hpΔ0 hpΔ1) +
      condEntropyXGivenYBase (PMF.uniformFintype Bool)
        (binaryAsymmetricChannel p (p + Δ) hp0 hp1 hpΔ0 hpΔ1) =
      bacThreshold p Δ := by
  rw [condEntropyYGivenXBase_uniformFintype_binaryAsymmetricChannel,
    condEntropyXGivenYBase_uniformFintype_binaryAsymmetricChannel, bacThreshold_def]
  have hq : Real.qaryEntropyBase 2 ((1 - p + (p + Δ)) / 2) =
      Real.qaryEntropyBase 2 ((1 - Δ) / 2) := by
    have heq : (1 - p + (p + Δ)) / 2 = 1 - (1 - Δ) / 2 := by ring
    rw [heq, InformationTheory.qaryEntropyBase_two_one_sub]
  rw [hq]
  ring

/-- **Predetermined-dictionary achievability for the binary asymmetric channel** (Section 3):
when `p₀ = p`, `p₁ = p + Δ`, and `bacThreshold p Δ < α ≤ 1`, for every `ε > 0` and all
sufficiently large `n` there exists a good set `B_n ⊆ Fin n → Bool` of size at least
`2 ^ (n * (1 - 2 * ε))` such that every dictionary `D_n ⊆ B_n` of size at least
`⌊2 ^ (n * (α - 2 * ε))⌋` contains codes at every positive rate
`R < α - bacThreshold p Δ - 7 * ε` with maximum decoding error strictly less than `ε`. -/
theorem binaryAsymmetricChannel_positive_rate_achievable
    (p Δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpΔ0 : 0 ≤ p + Δ) (hpΔ1 : p + Δ ≤ 1)
    {α : ℝ} (hα_lo : bacThreshold p Δ < α) (hα_hi : α ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in atTop,
      ∃ B_n : Finset (Fin n → Bool),
        (2 : ℝ) ^ ((n : ℝ) * (1 - 2 * ε)) ≤ (B_n.card : ℝ) ∧
          ∀ D_n ⊆ B_n,
            Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) ≤ D_n.card →
            ∀ R : ℝ, 0 < R → R < α - bacThreshold p Δ - 7 * ε →
              ∃ (C_n : Finset (Fin n → Bool)) (hC : C_n.Nonempty) (g_n : (Fin n → Bool) → C_n),
                C_n ⊆ D_n ∧
                  C_n.card = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ∧
                  generalChannelError (binaryAsymmetricChannel p (p + Δ) hp0 hp1 hpΔ0 hpΔ1)
                    n C_n hC g_n < ε := by
  let pX := PMF.uniformFintype Bool
  let W := binaryAsymmetricChannel p (p + Δ) hp0 hp1 hpΔ0 hpΔ1
  have hHYX : 0 ≤ condEntropyYGivenXBase pX W := condEntropyYGivenXBase_nonneg pX W
  have hHXY : 0 ≤ condEntropyXGivenYBase pX W := condEntropyXGivenYBase_nonneg pX W
  have hsum := condEntropy_sum_binaryAsymmetricChannel p Δ hp0 hp1 hpΔ0 hpΔ1
  have hα₀_nn : 0 ≤ bacThreshold p Δ := hsum ▸ add_nonneg hHYX hHXY
  have hα_pos : 0 < α := hα₀_nn.trans_lt hα_lo
  have hαH : α ≤ pmfEntropyBase (Fintype.card Bool) pX := by
    rw [Fintype.card_bool]
    simpa [pX, pmfEntropyBase_uniformFintype_bool] using hα_hi
  have hthm := general_channel_positive_rate_achievable pX W hα_pos hαH hε
  filter_upwards [hthm] with n hn
  rcases hn with ⟨B_n, hB_card, hB_prop⟩
  rw [Fintype.card_bool] at hB_card hB_prop
  simp only [Nat.cast_ofNat, pX, pmfEntropyBase_uniformFintype_bool] at hB_card hB_prop
  refine ⟨B_n, hB_card, fun D_n hDn_sub hDn_card R hR0 hR_lt ↦ ?_⟩
  have hR_lt' : R < α - condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W - 7 * ε := by
    linarith [hsum]
  exact hB_prop D_n hDn_sub hDn_card R hR0 hR_lt'

/-- **Unrestricted achievability for the binary asymmetric channel** (Section 3):
every positive rate `0 < R < 1 - bacThreshold p Δ` is achievable without dictionary
restrictions (`InformationTheory.IsAchievableMaxRate`). -/
theorem binaryAsymmetricChannel_unrestricted_achievable
    (p Δ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpΔ0 : 0 ≤ p + Δ) (hpΔ1 : p + Δ ≤ 1)
    {R : ℝ} (hR0 : 0 < R) (hR_lt : R < 1 - bacThreshold p Δ) :
    IsAchievableMaxRate (binaryAsymmetricChannel p (p + Δ) hp0 hp1 hpΔ0 hpΔ1) R := by
  let pX := PMF.uniformFintype Bool
  let W := binaryAsymmetricChannel p (p + Δ) hp0 hp1 hpΔ0 hpΔ1
  have hsum := condEntropy_sum_binaryAsymmetricChannel p Δ hp0 hp1 hpΔ0 hpΔ1
  have hR_lt' : R < pmfEntropyBase (Fintype.card Bool) pX -
      condEntropyYGivenXBase pX W - condEntropyXGivenYBase pX W := by
    rw [Fintype.card_bool]
    dsimp [pX]
    rw [pmfEntropyBase_uniformFintype_bool]
    linarith [hsum]
  have hach := general_channel_unrestricted_achievable pX W hR0 hR_lt'
  have hlogb : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by
    rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
  rwa [hlogb, mul_one] at hach

end ThresholdAndRates

section Figure1Witness

private lemma mul_qaryEntropyBase_two_08_le :
    Real.log 2 * Real.qaryEntropyBase 2 (2 / 25) ≤ (8 / 25 : ℝ) * Real.log 2 + 25 / 400 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [qaryEntropyBase_two_eq, mul_div_cancel₀ _ hlog2_pos.ne', Real.negMulLog_def]
  dsimp only
  have h1 : Real.log (25 / 2 : ℝ) ≤ 4 * Real.log 2 - 7 / 32 := by
    have hmul : (25 / 2 : ℝ) = (2 ^ 4 : ℝ) * (25 / 32) := by norm_num
    have hlog_le : Real.log (25 / 32 : ℝ) ≤ 25 / 32 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  have h2 : Real.log (25 / 23 : ℝ) ≤ 2 / 23 := by
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25 / 23)
    linarith
  have hinv1 : -Real.log (2 / 25 : ℝ) = Real.log (25 / 2 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hinv2 : -Real.log (1 - 2 / 25 : ℝ) = Real.log (25 / 23 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hexpand : -(2 / 25 : ℝ) * Real.log (2 / 25) + -(1 - 2 / 25 : ℝ) * Real.log (1 - 2 / 25) =
      (2 / 25 : ℝ) * Real.log (25 / 2) + (23 / 25 : ℝ) * Real.log (25 / 23) := by
    rw [show -(2 / 25 : ℝ) * Real.log (2 / 25) = (2 / 25 : ℝ) * (-Real.log (2 / 25)) by ring,
      show -(1 - 2 / 25 : ℝ) * Real.log (1 - 2 / 25) =
        (23 / 25 : ℝ) * (-Real.log (1 - 2 / 25)) by ring, hinv1, hinv2]
  have hbound : (2 / 25 : ℝ) * Real.log (25 / 2) + (23 / 25 : ℝ) * Real.log (25 / 23) ≤
      (8 / 25 : ℝ) * Real.log 2 + 25 / 400 := by
    nlinarith [h1, h2]
  linarith [hexpand, hbound]

private lemma mul_qaryEntropyBase_two_13_le :
    Real.log 2 * Real.qaryEntropyBase 2 (13 / 100) ≤
      (39 / 100 : ℝ) * Real.log 2 + 125 / 1000 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [qaryEntropyBase_two_eq, mul_div_cancel₀ _ hlog2_pos.ne', Real.negMulLog_def]
  dsimp only
  have h1 : Real.log (100 / 13 : ℝ) ≤ 3 * Real.log 2 - 1 / 26 := by
    have hmul : (100 / 13 : ℝ) = (2 ^ 3 : ℝ) * (25 / 26) := by norm_num
    have hlog_le : Real.log (25 / 26 : ℝ) ≤ 25 / 26 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [hmul, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    linarith
  have h2 : Real.log (100 / 87 : ℝ) ≤ 13 / 87 := by
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 87)
    linarith
  have hinv1 : -Real.log (13 / 100 : ℝ) = Real.log (100 / 13 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hinv2 : -Real.log (1 - 13 / 100 : ℝ) = Real.log (100 / 87 : ℝ) := by
    rw [← Real.log_inv]; norm_num
  have hexpand :
      -(13 / 100 : ℝ) * Real.log (13 / 100) + -(1 - 13 / 100 : ℝ) * Real.log (1 - 13 / 100) =
        (13 / 100 : ℝ) * Real.log (100 / 13) + (87 / 100 : ℝ) * Real.log (100 / 87) := by
    rw [show -(13 / 100 : ℝ) * Real.log (13 / 100) = (13 / 100 : ℝ) * (-Real.log (13 / 100)) by
        ring,
      show -(1 - 13 / 100 : ℝ) * Real.log (1 - 13 / 100) =
        (87 / 100 : ℝ) * (-Real.log (1 - 13 / 100)) by ring, hinv1, hinv2]
  have hbound : (13 / 100 : ℝ) * Real.log (100 / 13) + (87 / 100 : ℝ) * Real.log (100 / 87) ≤
      (39 / 100 : ℝ) * Real.log 2 + 125 / 1000 := by
    nlinarith [h1, h2]
  linarith [hexpand, hbound]

private lemma mul_one_sub_qaryEntropyBase_two_475_le :
    Real.log 2 * (1 - Real.qaryEntropyBase 2 ((1 - 1 / 20 : ℝ) / 2)) ≤ 1 / 400 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [mul_sub, mul_one, qaryEntropyBase_two_eq, mul_div_cancel₀ _ hlog2_pos.ne', Real.negMulLog_def]
  dsimp only
  have hval1 : ((1 - 1 / 20 : ℝ) / 2) = 19 / 40 := by norm_num
  have hval2 : 1 - (19 / 40 : ℝ) = 21 / 40 := by norm_num
  rw [hval1, hval2]
  have hlog_mul1 : Real.log 2 + Real.log (19 / 40 : ℝ) = Real.log (19 / 20 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog_mul2 : Real.log 2 + Real.log (21 / 40 : ℝ) = Real.log (21 / 20 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hrew : Real.log 2 - (-(19 / 40 : ℝ) * Real.log (19 / 40) +
        -(21 / 40 : ℝ) * Real.log (21 / 40)) =
      (19 / 40 : ℝ) * (Real.log 2 + Real.log (19 / 40)) +
        (21 / 40 : ℝ) * (Real.log 2 + Real.log (21 / 40)) := by
    ring
  rw [hrew, hlog_mul1, hlog_mul2]
  have h1 : Real.log (19 / 20 : ℝ) ≤ -1 / 20 := by
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19 / 20)
    linarith
  have h2 : Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
    have hlog_le := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
    linarith
  nlinarith [h1, h2]

/-- Exact verification of the Figure 1 threshold at asymmetry `Δ = 0.05 = 1 / 20` and
zero-crossover probability `p = 0.08 = 2 / 25`: `bacThreshold (2 / 25) (1 / 20) < 1`. -/
theorem bacThreshold_witness_lt_one : bacThreshold (2 / 25) (1 / 20) < 1 := by
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h_sum_lt : Real.log 2 * bacThreshold (2 / 25) (1 / 20) < Real.log 2 := by
    have hrew : Real.log 2 * bacThreshold (2 / 25) (1 / 20) =
        Real.log 2 * Real.qaryEntropyBase 2 (2 / 25) +
          Real.log 2 * Real.qaryEntropyBase 2 (13 / 100) +
          Real.log 2 * (1 - Real.qaryEntropyBase 2 ((1 - 1 / 20 : ℝ) / 2)) := by
      rw [bacThreshold_def]
      norm_num
      ring
    rw [hrew]
    have h1 := mul_qaryEntropyBase_two_08_le
    have h2 := mul_qaryEntropyBase_two_13_le
    have h3 := mul_one_sub_qaryEntropyBase_two_475_le
    have hlt_2 : (71 / 100 : ℝ) * Real.log 2 + 19 / 100 < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    linarith
  exact (mul_lt_mul_iff_right₀ hlog2_pos).mp (by simpa [mul_one] using h_sum_lt)

/-- Concrete Figure 1 achievability witness: for asymmetry factor `Δ = 1 / 20` and `p = 2 / 25`,
the positive rate `(1 - bacThreshold (2 / 25) (1 / 20)) / 2` is achievable on the corresponding
binary asymmetric channel. -/
theorem exists_binaryAsymmetricChannel_figure1_positive_rate :
    let hp0 : (0 : ℝ) ≤ 2 / 25 := by norm_num
    let hp1 : (2 / 25 : ℝ) ≤ 1 := by norm_num
    let hpΔ0 : (0 : ℝ) ≤ 2 / 25 + 1 / 20 := by norm_num
    let hpΔ1 : (2 / 25 : ℝ) + 1 / 20 ≤ 1 := by norm_num
    let R : ℝ := (1 - bacThreshold (2 / 25) (1 / 20)) / 2
    0 < R ∧
      IsAchievableMaxRate
        (binaryAsymmetricChannel (2 / 25) (2 / 25 + 1 / 20) hp0 hp1 hpΔ0 hpΔ1) R := by
  intro hp0 hp1 hpΔ0 hpΔ1 R
  have hlt := bacThreshold_witness_lt_one
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR_lt : R < 1 - bacThreshold (2 / 25) (1 / 20) := by dsimp [R]; linarith
  exact ⟨hR0, binaryAsymmetricChannel_unrestricted_achievable
    (2 / 25) (1 / 20) hp0 hp1 hpΔ0 hpΔ1 hR0 hR_lt⟩

/-- Concrete Figure 1 dictionary-constrained achievability witness: for asymmetry `Δ = 1 / 20`,
`p = 2 / 25`, strict dictionary exponent `α = (1 + bacThreshold (2 / 25) (1 / 20)) / 2 < 1`,
and positive rate `R = (α - bacThreshold (2 / 25) (1 / 20)) / 2`, positive rate `R` is
`D`-achievable for every sequence of sub-dictionaries `D_n ⊆ B_n` of size at least
`⌊2 ^ (n * (α - 2 * ε))⌋`. -/
theorem exists_binaryAsymmetricChannel_figure1_dictionary_rate :
    let hp0 : (0 : ℝ) ≤ 2 / 25 := by norm_num
    let hp1 : (2 / 25 : ℝ) ≤ 1 := by norm_num
    let hpΔ0 : (0 : ℝ) ≤ 2 / 25 + 1 / 20 := by norm_num
    let hpΔ1 : (2 / 25 : ℝ) + 1 / 20 ≤ 1 := by norm_num
    let α : ℝ := (1 + bacThreshold (2 / 25) (1 / 20)) / 2
    let R : ℝ := (α - bacThreshold (2 / 25) (1 / 20)) / 2
    bacThreshold (2 / 25) (1 / 20) < α ∧ α < 1 ∧ 0 < R ∧
      ∀ {ε : ℝ}, 0 < ε → R < α - bacThreshold (2 / 25) (1 / 20) - 7 * ε →
        ∀ᶠ (n : ℕ) in atTop,
          ∃ B_n : Finset (Fin n → Bool),
            (2 : ℝ) ^ ((n : ℝ) * (1 - 2 * ε)) ≤ (B_n.card : ℝ) ∧
              ∀ D_n ⊆ B_n,
                Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (α - 2 * ε))) ≤ D_n.card →
                ∃ (C_n : Finset (Fin n → Bool)) (hC : C_n.Nonempty) (g_n : (Fin n → Bool) → C_n),
                  C_n ⊆ D_n ∧
                    C_n.card = Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R)) ∧
                    generalChannelError
                      (binaryAsymmetricChannel (2 / 25) (2 / 25 + 1 / 20) hp0 hp1 hpΔ0 hpΔ1)
                      n C_n hC g_n < ε := by
  intro hp0 hp1 hpΔ0 hpΔ1 α R
  have hlt := bacThreshold_witness_lt_one
  have hα_lo : bacThreshold (2 / 25) (1 / 20) < α := by dsimp [α]; linarith
  have hα_hi : α < 1 := by dsimp [α]; linarith
  have hR0 : 0 < R := by dsimp [R]; linarith
  refine ⟨hα_lo, hα_hi, hR0, fun hε hR_ε ↦ ?_⟩
  filter_upwards [binaryAsymmetricChannel_positive_rate_achievable
      (2 / 25) (1 / 20) hp0 hp1 hpΔ0 hpΔ1 hα_lo hα_hi.le hε] with n ⟨B_n, hB_card, hB⟩
  exact ⟨B_n, hB_card, fun D_n hDn_sub hDn_card ↦ hB D_n hDn_sub hDn_card R hR0 hR_ε⟩

end Figure1Witness

end

end Papers.arxiv_2012_10897
