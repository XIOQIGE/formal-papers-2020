/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdi Kara, Hakan Kaya, "Improved User
   Fairness in Decode-Forward Relaying Non-orthogonal Multiple Access Schemes with Imperfect
   SIC", arXiv:2004.12353 (v1), https://arxiv.org/abs/2004.12353. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.ExponentialExpectation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2004_12353.SystemModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Counterexamples for Formula Discrepancies in `arXiv:2004.12353v1`

This module formalizes self-contained, genuine-carrier counterexamples for the five formula
discrepancies in Ferdi Kara and Hakan Kaya, *Improved User Fairness in Decode-Forward Relaying
Non-orthogonal Multiple Access Schemes with Imperfect SIC* (`arXiv:2004.12353v1`), all
evaluated under the paper's standing parameter assumptions:

1. **Note 1 — Non-integrable upper limit $\infty$ in Ergodic Capacity Eqs. (20) and (23)**
   (`kara_draft.tex:652, 669`): for any valid R-DFNOMA allocation with imperfect SIC
   ($\Xi_1 > 0$ or $\Xi_r > 0$), the literal integrand
   $\exp(-z / ((\alpha_1 - \alpha_2 z)\rho_s \sigma_{s,r}^2) - z / ((\beta_1 - \beta_2 \Xi_1 z)
   \rho_r \sigma_{r,1}^2)) / (1 + z)$ is bounded below by $(1 + z)^{-1}$ above the interference
   ceilings and is not Lebesgue integrable on $(0, \infty)$
   (`not_integrableOn_paperEcIntegrand1_Ioi`, `not_integrableOn_paperEcIntegrand2_Ioi`).
2. **Note 2 — Omitted $1 +$ inside $\log_2(1 + \eta_i)$ in High-SNR Ergodic Capacity Bounds
   Eqs. (21) and (24)** (`kara_draft.tex:658, 674`): when $\eta_i < 1$ (valid under the paper's
   standing constraints), the literal expression $\frac{1}{2}\log_2 \eta_i$ is strictly negative
   whereas the true high-SNR limit $\frac{1}{2}\log_2(1 + \eta_i)$ is strictly positive
   (`paperHighSnrEc1_lt_zero_of_lt_one`, `paperHighSnrEc2_lt_zero_of_lt_one`).
3. **Note 3 — Omitted saturation $P_i(\mathrm{out}) = 1$ for $\phi_i \ge \eta_i$ in Outage
   Probability Eqs. (28) and (29)** (`kara_draft.tex:698, 705`): above the interference ceilings,
   the unguarded closed-form formula becomes strictly negative (`paperOp1_neg_of_gt_ceilings`,
   `paperOp2_neg_of_gt_ceilings`), whereas the true probability-space outage probability equals
   $1$ (`trueOutageProb1_eq_one_of_gt_ceiling`).
4. **Note 4 — Swapped $(\alpha_1, \alpha_2)$ and omitted $(\alpha_1, \alpha_2) \mapsto
   (\beta_2, \beta_1)$ in QPSK ($M_1 = M_2 = 4$) BEP Coefficients**
   (`kara_draft.tex:748, 757, 769`): substituting the swapped parameters of Eq. (35) yields a
   conditional QPSK SIC BEP strictly below both the true conditional SIC BEP and half the
   single-user QPSK BEP $\frac{1}{2}Q(\sqrt{\alpha_2 \rho_s \gamma})$
   (`paperEq35CondBep_lt_trueQpskSicCondBep_witness`), while Eq. (37) (`kara_draft.tex:757`) and
   Eqs. (39)–(40) (`kara_draft.tex:769`, printed immediately after Eq. (40)) reuse Phase-1
   weights $(\alpha_1, \alpha_2)$ in place of Phase-2 weights $(\beta_2, \beta_1)$
   (`paperEq37CondBep_ne_trueQpskMlCondBep_witness`,
   `paperEq40CondBep_ne_trueQpskSicCondBep_witness`).
5. **Note 5 — Sign and Summation Discrepancies in Eqs. (30)–(31)**
   (`kara_draft.tex:713, 722`): subtracting the intersection once in Eq. (30) yields the union
   $p_1 + p_2 - p_1 p_2$ rather than the modulo-2 symmetric difference
   $p_1 + p_2 - 2 p_1 p_2$ of Eq. (32) (`paperEq30Prob_gt_trueE2eBep`), and the unnormalized
   triple sum in Eq. (31) can exceed $1$ (`paperEq31TripleSum_gt_one_witness`).

## Main declarations

* `Papers.arxiv_2004_12353.paperEcIntegrand1`,
  `Papers.arxiv_2004_12353.not_integrableOn_paperEcIntegrand1_Ioi`,
  `Papers.arxiv_2004_12353.exists_paperEcIntegrand1_not_integrableOn_Ioi`,
  `Papers.arxiv_2004_12353.not_integrableOn_paperEcIntegrand2_Ioi`: Note 1 counterexamples.
* `Papers.arxiv_2004_12353.paperHighSnrEc`, `Papers.arxiv_2004_12353.trueHighSnrEc`,
  `Papers.arxiv_2004_12353.paperHighSnrEc1_lt_zero_of_lt_one`,
  `Papers.arxiv_2004_12353.paperHighSnrEc2_lt_zero_of_lt_one`: Note 2 counterexamples.
* `Papers.arxiv_2004_12353.paperOp1`, `Papers.arxiv_2004_12353.paperOp2`,
  `Papers.arxiv_2004_12353.paperOp1_neg_of_gt_ceilings`,
  `Papers.arxiv_2004_12353.exists_paperOp1_neg_witness`,
  `Papers.arxiv_2004_12353.paperOp2_neg_of_gt_ceilings`: Note 3 counterexamples.
* `Papers.arxiv_2004_12353.paperEq35CondBep`, `Papers.arxiv_2004_12353.trueQpskSicCondBep`,
  `Papers.arxiv_2004_12353.paperEq35CondBep_lt_trueQpskSicCondBep_witness`,
  `Papers.arxiv_2004_12353.paperEq37CondBep_ne_trueQpskMlCondBep_witness`,
  `Papers.arxiv_2004_12353.paperEq40CondBep_ne_trueQpskSicCondBep_witness`: Note 4 counterexamples.
* `Papers.arxiv_2004_12353.paperEq30Prob`, `Papers.arxiv_2004_12353.trueE2eBep`,
  `Papers.arxiv_2004_12353.paperEq30Prob_gt_trueE2eBep`,
  `Papers.arxiv_2004_12353.paperEq31TripleSum_gt_one_witness`: Note 5 counterexamples.

## Source correspondence

Compiled source `kara_draft.tex` (`arXiv:2004.12353v1`):
* Section III.A, Eqs. (20) and (23) (`kara_draft.tex:652, 669`): Note 1.
* Section III.A, Eqs. (21) and (24) (`kara_draft.tex:658, 674`): Note 2.
* Section III.B, Eqs. (28) and (29) (`kara_draft.tex:698, 705`): Note 3.
* Section III.C, Eqs. (35), (37), and (39)–(40) (`kara_draft.tex:748, 757, 769`): Note 4.
* Section III.C, Eqs. (30) and (31) (`kara_draft.tex:713, 722`): Note 5.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full mathematical discussion and repaired formulas.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2004_12353

private def simGeometry : RelayLinkGeometry where
  μ := 10
  τ := 2
  dSr := 5
  dR1 := 1
  dR2 := 3
  ρS := 100
  ρR := 100
  hμ := by norm_num
  hτ := by norm_num
  hdSr := by norm_num
  hdR1 := by norm_num
  hdR_le := by norm_num
  hρS := by norm_num
  hρR := by norm_num

private def mkRDFAlloc (α₁ α₂ β₁ β₂ ΞR Ξ₁ : ℝ) (hα₂ : 0 < α₂) (hα_ord : α₂ < α₁)
    (hα_sum : α₁ + α₂ = 1) (hβ₁ : 0 < β₁) (hβ_ord : β₁ < β₂) (hβ_sum : β₁ + β₂ = 1)
    (hΞR₀ : 0 ≤ ΞR) (hΞR₁ : ΞR ≤ 1) (hΞ₁₀ : 0 ≤ Ξ₁) (hΞ₁₁ : Ξ₁ ≤ 1) :
    RDFPowerAllocation where
  α₁ := α₁
  α₂ := α₂
  β₁ := β₁
  β₂ := β₂
  ΞR := ΞR
  Ξ₁ := Ξ₁
  hα₂ := hα₂
  hα_ord := hα_ord
  hα_sum := hα_sum
  hβ₁ := hβ₁
  hβ_ord := hβ_ord
  hβ_sum := hβ_sum
  hΞR_nonneg := hΞR₀
  hΞR_le_one := hΞR₁
  hΞ₁_nonneg := hΞ₁₀
  hΞ₁_le_one := hΞ₁₁

/-! ### 1. Note 1: Non-integrable upper limit ∞ in Eqs. (20) and (23) -/

/-- The paper's literal integrand in Eq. (20) (`kara_draft.tex:652`) integrated over $(0, \infty)$
without truncating at the interference-limited SINR ceiling $\eta_1$. -/
@[expose] def paperEcIntegrand1 (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z : ℝ) : ℝ :=
  Real.exp (-z / ((α₁ - α₂ * z) * ρS * σSqSr) - z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z)

/-- Unfolding formula for `paperEcIntegrand1`. -/
theorem paperEcIntegrand1_def (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z : ℝ) :
    paperEcIntegrand1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z =
      Real.exp (-z / ((α₁ - α₂ * z) * ρS * σSqSr) -
        z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z) := rfl

/-- Evaluation lemma for `paperEcIntegrand1`. -/
@[simp]
theorem paperEcIntegrand1_apply (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z : ℝ) :
    paperEcIntegrand1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z =
      Real.exp (-z / ((α₁ - α₂ * z) * ρS * σSqSr) -
        z / ((β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1)) / (1 + z) := rfl

/-- The paper's literal integrand in Eq. (23) (`kara_draft.tex:669`) integrated over $(0, \infty)$
without truncating at the interference-limited SINR ceiling $\eta_2$. -/
@[expose] def paperEcIntegrand2 (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 z : ℝ) : ℝ :=
  Real.exp (-z / ((α₂ - α₁ * ΞR * z) * ρS * σSqSr) - z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z)

/-- Unfolding formula for `paperEcIntegrand2`. -/
theorem paperEcIntegrand2_def (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 z : ℝ) :
    paperEcIntegrand2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 z =
      Real.exp (-z / ((α₂ - α₁ * ΞR * z) * ρS * σSqSr) -
        z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z) := rfl

/-- Evaluation lemma for `paperEcIntegrand2`. -/
@[simp]
theorem paperEcIntegrand2_apply (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 z : ℝ) :
    paperEcIntegrand2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 z =
      Real.exp (-z / ((α₂ - α₁ * ΞR * z) * ρS * σSqSr) -
        z / ((β₂ - β₁ * z) * ρR * σSqR2)) / (1 + z) := rfl

private lemma not_integrableOn_Ioi_of_ge_one_div_one_add {f : ℝ → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (_hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi M)))
    (hf_ge : ∀ z ∈ Set.Ioi M, 1 / (1 + z) ≤ f z) :
    ¬ IntegrableOn f (Set.Ioi 0) := by
  intro hint0
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have hintM : IntegrableOn f (Set.Ioi M) := hint0.mono_set (Set.Ioi_subset_Ioi hM0)
  have hmeas_half : Measurable fun z : ℝ ↦ (1 / 2) * z⁻¹ :=
    measurable_const.mul measurable_id.inv
  have hint_half : IntegrableOn (fun z : ℝ ↦ (1 / 2) * z⁻¹) (Set.Ioi M) := by
    refine hintM.mono' hmeas_half.aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_Ioi).mono fun z hz ↦ ?_
    have hzM : M < z := hz
    have hz1 : 1 < z := lt_of_le_of_lt hM hzM
    have hz0 : 0 < z := by linarith
    have h1z0 : 0 < 1 + z := by linarith
    have hle : (1 / 2) * z⁻¹ ≤ 1 / (1 + z) := by
      have hhalf : (1 / 2 : ℝ) * z⁻¹ = 1 / (2 * z) := by ring
      rw [hhalf, div_le_div_iff₀ (by positivity) h1z0]
      linarith
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_trans hle (hf_ge z hz)
  have hint_inv : IntegrableOn (fun z : ℝ ↦ z⁻¹) (Set.Ioi M) := by
    have h2 := hint_half.const_mul (2 : ℝ)
    have hfun : (fun z : ℝ ↦ (2 : ℝ) * ((1 / 2) * z⁻¹)) = fun z : ℝ ↦ z⁻¹ := by
      funext z
      ring
    rwa [hfun] at h2
  exact not_integrableOn_Ioi_inv (a := M) hint_inv

private lemma exp_div_one_add_ge_of_neg_denoms {a₁ b₁ c₁ a₂ b₂ c₂ z : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hz : 0 < z)
    (h1 : a₁ - b₁ * z < 0) (h2 : a₂ - b₂ * z < 0) :
    1 / (1 + z) ≤ Real.exp (-z / ((a₁ - b₁ * z) * c₁) - z / ((a₂ - b₂ * z) * c₂)) / (1 + z) := by
  have hd₁ : (a₁ - b₁ * z) * c₁ < 0 := mul_neg_of_neg_of_pos h1 hc₁
  have hd₂ : (a₂ - b₂ * z) * c₂ < 0 := mul_neg_of_neg_of_pos h2 hc₂
  have ht₁ : 0 < -z / ((a₁ - b₁ * z) * c₁) := div_pos_of_neg_of_neg (neg_lt_zero.mpr hz) hd₁
  have ht₂ : 0 < -z / ((a₂ - b₂ * z) * c₂) := div_pos_of_neg_of_neg (neg_lt_zero.mpr hz) hd₂
  have hsum : 0 < -z / ((a₁ - b₁ * z) * c₁) - z / ((a₂ - b₂ * z) * c₂) := by
    rw [sub_eq_add_neg, ← neg_div]
    exact add_pos ht₁ ht₂
  exact div_le_div_of_nonneg_right (Real.one_le_exp hsum.le) (by linarith)

/-- Even when $\Xi_1 = 0$, Eq. (20)'s integrand (`kara_draft.tex:652`) remains strictly positive
above the Phase-1 interference ceiling $\alpha_1 / \alpha_2$, whereas the true joint survival
probability $P(Z_1 > z)$ is identically zero there. -/
theorem paperEcIntegrand1_pos_of_gt_div {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hz : α₁ / α₂ < z) :
    0 < paperEcIntegrand1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 z := by
  have hz0 : 0 < z := lt_trans (div_pos hα₁ hα₂) hz
  rw [paperEcIntegrand1_apply]
  exact div_pos (Real.exp_pos _) (by linarith)

/-- **Note 1 (Eq. 20, `kara_draft.tex:652`)**: for every valid R-DFNOMA allocation with
imperfect SIC ($\Xi_1 > 0$), the integrand of Eq. (20) is bounded below by $(1 + z)^{-1}$ for
all $z > \max(\alpha_1/\alpha_2, \beta_1/(\beta_2 \Xi_1)) + 1$ and is not Lebesgue integrable on
$(0, \infty)$. -/
theorem not_integrableOn_paperEcIntegrand1_Ioi {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hΞ₁ : 0 < Ξ₁)
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1) :
    ¬ IntegrableOn (paperEcIntegrand1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1) (Set.Ioi 0) := by
  set M := max (α₁ / α₂) (β₁ / (β₂ * Ξ₁)) + 1
  have hM1 : 1 ≤ M := by
    have hpos : 0 < α₁ / α₂ := div_pos hα₁ hα₂
    have hle : α₁ / α₂ ≤ max (α₁ / α₂) (β₁ / (β₂ * Ξ₁)) := le_max_left _ _
    linarith
  refine not_integrableOn_Ioi_of_ge_one_div_one_add hM1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro z hz
    have hzM : M < z := hz
    have h1 : α₁ - α₂ * z < 0 := by
      have hz1 : α₁ / α₂ < z := by linarith [le_max_left (α₁ / α₂) (β₁ / (β₂ * Ξ₁))]
      rw [div_lt_iff₀ hα₂] at hz1
      linarith
    have h2 : β₁ - β₂ * Ξ₁ * z < 0 := by
      have hz2 : β₁ / (β₂ * Ξ₁) < z := by
        linarith [le_max_right (α₁ / α₂) (β₁ / (β₂ * Ξ₁))]
      rw [div_lt_iff₀ (mul_pos hβ₂ hΞ₁)] at hz2
      linarith
    have hd1 : (α₁ - α₂ * z) * ρS * σSqSr ≠ 0 := by
      have : (α₁ - α₂ * z) * ρS * σSqSr < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hρS) hσSr
      exact this.ne
    have hd2 : (β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1 ≠ 0 := by
      have : (β₁ - β₂ * Ξ₁ * z) * ρR * σSqR1 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2 hρR) hσR1
      exact this.ne
    have h1z : 1 + z ≠ 0 := by linarith
    have hfun : paperEcIntegrand1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 =
        fun x ↦ Real.exp (-x / ((α₁ - α₂ * x) * ρS * σSqSr) -
          x / ((β₁ - β₂ * Ξ₁ * x) * ρR * σSqR1)) / (1 + x) :=
      funext (paperEcIntegrand1_def ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1)
    refine ContinuousAt.continuousWithinAt ?_
    rw [hfun]
    fun_prop (disch := assumption)
  · intro z hz
    have hzM : M < z := hz
    have hz0 : 0 < z := by linarith
    have h1 : α₁ - α₂ * z < 0 := by
      have hz1 : α₁ / α₂ < z := by linarith [le_max_left (α₁ / α₂) (β₁ / (β₂ * Ξ₁))]
      rw [div_lt_iff₀ hα₂] at hz1
      linarith
    have h2 : β₁ - β₂ * Ξ₁ * z < 0 := by
      have hz2 : β₁ / (β₂ * Ξ₁) < z := by
        linarith [le_max_right (α₁ / α₂) (β₁ / (β₂ * Ξ₁))]
      rw [div_lt_iff₀ (mul_pos hβ₂ hΞ₁)] at hz2
      linarith
    rw [paperEcIntegrand1_apply, mul_assoc (α₁ - α₂ * z), mul_assoc (β₁ - β₂ * Ξ₁ * z)]
    exact exp_div_one_add_ge_of_neg_denoms (mul_pos hρS hσSr) (mul_pos hρR hσR1) hz0 h1 h2

/-- Packaged Note 1 counterexample for any `RelayLinkGeometry` and `RDFPowerAllocation` with
`0 < p.Ξ₁`. -/
theorem not_integrableOn_paperEcIntegrand1_of_alloc (g : RelayLinkGeometry)
    (p : RDFPowerAllocation) (hΞ₁ : 0 < p.Ξ₁) :
    ¬ IntegrableOn (paperEcIntegrand1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1)
      (Set.Ioi 0) :=
  not_integrableOn_paperEcIntegrand1_Ioi p.hα₁ p.hα₂ p.hβ₂ hΞ₁
    g.hρS g.hρR g.σSqSr_pos g.σSqR1_pos

/-- Concrete numerical witness for Note 1 at the paper's simulation parameters
($\alpha_1 = 0.9, \alpha_2 = 0.1, \beta_1 = 0.2, \beta_2 = 0.8, \Xi_1 = 0.1, \rho_s = \rho_r = 100,
\sigma_{s,r}^2 = 10/25, \sigma_{r,1}^2 = 10$). -/
theorem exists_paperEcIntegrand1_not_integrableOn_Ioi :
    ∃ (g : RelayLinkGeometry) (p : RDFPowerAllocation),
      p.α₁ = 9 / 10 ∧ p.α₂ = 1 / 10 ∧ p.β₁ = 1 / 5 ∧ p.β₂ = 4 / 5 ∧ p.Ξ₁ = 1 / 10 ∧
      g.ρS = 100 ∧ g.ρR = 100 ∧ g.σSqSr = 10 / 25 ∧ g.σSqR1 = 10 ∧
      ¬ IntegrableOn (paperEcIntegrand1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1)
        (Set.Ioi 0) := by
  let p := mkRDFAlloc (9 / 10) (1 / 10) (1 / 5) (4 / 5) (1 / 10) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨simGeometry, p, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · change pathLossVar simGeometry.μ simGeometry.τ simGeometry.dSr = 10 / 25
    simp only [simGeometry, pathLossVar_apply]
    norm_num
  · change pathLossVar simGeometry.μ simGeometry.τ simGeometry.dR1 = 10
    simp only [simGeometry, pathLossVar_apply]
    norm_num
  · exact not_integrableOn_paperEcIntegrand1_of_alloc simGeometry p
      (by dsimp [p, mkRDFAlloc]; norm_num)

/-- **Note 1 (Eq. 23, `kara_draft.tex:669`)**: for every valid R-DFNOMA allocation with
imperfect SIC ($\Xi_r > 0$), the integrand of Eq. (23) is not Lebesgue integrable on $(0, \infty)$.
-/
theorem not_integrableOn_paperEcIntegrand2_Ioi {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hΞR : 0 < ΞR)
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2) :
    ¬ IntegrableOn (paperEcIntegrand2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2) (Set.Ioi 0) := by
  set M := max (α₂ / (α₁ * ΞR)) (β₂ / β₁) + 1
  have hM1 : 1 ≤ M := by
    have hpos : 0 < α₂ / (α₁ * ΞR) := div_pos hα₂ (mul_pos hα₁ hΞR)
    have hle : α₂ / (α₁ * ΞR) ≤ max (α₂ / (α₁ * ΞR)) (β₂ / β₁) := le_max_left _ _
    linarith
  refine not_integrableOn_Ioi_of_ge_one_div_one_add hM1 ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro z hz
    have hzM : M < z := hz
    have h1 : α₂ - α₁ * ΞR * z < 0 := by
      have hz1 : α₂ / (α₁ * ΞR) < z := by
        linarith [le_max_left (α₂ / (α₁ * ΞR)) (β₂ / β₁)]
      rw [div_lt_iff₀ (mul_pos hα₁ hΞR)] at hz1
      linarith
    have h2 : β₂ - β₁ * z < 0 := by
      have hz2 : β₂ / β₁ < z := by linarith [le_max_right (α₂ / (α₁ * ΞR)) (β₂ / β₁)]
      rw [div_lt_iff₀ hβ₁] at hz2
      linarith
    have hd1 : (α₂ - α₁ * ΞR * z) * ρS * σSqSr ≠ 0 := by
      have : (α₂ - α₁ * ΞR * z) * ρS * σSqSr < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hρS) hσSr
      exact this.ne
    have hd2 : (β₂ - β₁ * z) * ρR * σSqR2 ≠ 0 := by
      have : (β₂ - β₁ * z) * ρR * σSqR2 < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2 hρR) hσR2
      exact this.ne
    have h1z : 1 + z ≠ 0 := by linarith
    have hfun : paperEcIntegrand2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 =
        fun x ↦ Real.exp (-x / ((α₂ - α₁ * ΞR * x) * ρS * σSqSr) -
          x / ((β₂ - β₁ * x) * ρR * σSqR2)) / (1 + x) :=
      funext (paperEcIntegrand2_def ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2)
    refine ContinuousAt.continuousWithinAt ?_
    rw [hfun]
    fun_prop (disch := assumption)
  · intro z hz
    have hzM : M < z := hz
    have hz0 : 0 < z := by linarith
    have h1 : α₂ - α₁ * ΞR * z < 0 := by
      have hz1 : α₂ / (α₁ * ΞR) < z := by
        linarith [le_max_left (α₂ / (α₁ * ΞR)) (β₂ / β₁)]
      rw [div_lt_iff₀ (mul_pos hα₁ hΞR)] at hz1
      linarith
    have h2 : β₂ - β₁ * z < 0 := by
      have hz2 : β₂ / β₁ < z := by linarith [le_max_right (α₂ / (α₁ * ΞR)) (β₂ / β₁)]
      rw [div_lt_iff₀ hβ₁] at hz2
      linarith
    rw [paperEcIntegrand2_apply, mul_assoc (α₂ - α₁ * ΞR * z), mul_assoc (β₂ - β₁ * z)]
    exact exp_div_one_add_ge_of_neg_denoms (mul_pos hρS hσSr) (mul_pos hρR hσR2) hz0 h1 h2

/-! ### 2. Note 2: Omitted `1 +` inside `log₂(1 + ηᵢ)` in Eqs. (21) and (24) -/

/-- The paper's literal high-SNR ergodic capacity formula $\frac{1}{2}\log_2 \eta_i$ from Eqs.
(21) and (24) (`kara_draft.tex:658, 674`), omitting the $1 +$ inside the logarithm. -/
@[expose] def paperHighSnrEc (η : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 η

/-- Unfolding formula for `paperHighSnrEc`. -/
theorem paperHighSnrEc_def (η : ℝ) : paperHighSnrEc η = (1 / 2) * Real.logb 2 η := rfl

/-- Evaluation lemma for `paperHighSnrEc`. -/
@[simp]
theorem paperHighSnrEc_apply (η : ℝ) : paperHighSnrEc η = (1 / 2) * Real.logb 2 η := rfl

/-- The true high-SNR ergodic capacity limit $\frac{1}{2}\log_2(1 + \eta_i)$. -/
@[expose] def trueHighSnrEc (η : ℝ) : ℝ :=
  (1 / 2) * Real.logb 2 (1 + η)

/-- Unfolding formula for `trueHighSnrEc`. -/
theorem trueHighSnrEc_def (η : ℝ) : trueHighSnrEc η = (1 / 2) * Real.logb 2 (1 + η) := rfl

/-- Evaluation lemma for `trueHighSnrEc`. -/
@[simp]
theorem trueHighSnrEc_apply (η : ℝ) : trueHighSnrEc η = (1 / 2) * Real.logb 2 (1 + η) := rfl

/-- For every $\eta > 0$, the omitted-$1$ formula $\frac{1}{2}\log_2 \eta$ is strictly smaller
than the true high-SNR capacity limit $\frac{1}{2}\log_2(1 + \eta)$. -/
theorem paperHighSnrEc_lt_trueHighSnrEc {η : ℝ} (hη : 0 < η) :
    paperHighSnrEc η < trueHighSnrEc η := by
  simp only [paperHighSnrEc_apply, trueHighSnrEc_apply]
  have hlog : Real.logb 2 η < Real.logb 2 (1 + η) :=
    Real.logb_lt_logb (by norm_num) hη (by linarith)
  linarith

/-- Whenever $0 < \eta < 1$, the paper's literal formula $\frac{1}{2}\log_2 \eta$ is strictly
negative while the true limit $\frac{1}{2}\log_2(1 + \eta)$ is strictly positive. -/
theorem paperHighSnrEc_neg_of_lt_one {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    paperHighSnrEc η < 0 ∧ 0 < trueHighSnrEc η := by
  simp only [paperHighSnrEc_apply, trueHighSnrEc_apply]
  refine ⟨?_, ?_⟩
  · have hneg : Real.logb 2 η < 0 := Real.logb_neg (by norm_num) hη₀ hη₁
    linarith
  · have hpos : 0 < Real.logb 2 (1 + η) := Real.logb_pos (by norm_num) (by linarith)
    linarith

/-- **Note 2 (Eq. 21, `kara_draft.tex:658`)**: at the valid R-DFNOMA allocation
$\alpha_1 = 3/5, \alpha_2 = 2/5, \beta_1 = 1/5, \beta_2 = 4/5, \Xi_1 = 1/2$, we have
$\eta_1 = \min(\alpha_1/\alpha_2, \beta_1/(\Xi_1 \beta_2)) = 1/2 < 1$, giving
$\frac{1}{2}\log_2 \eta_1 = -1/2 < 0 < \frac{1}{2}\log_2(1 + \eta_1)$. -/
theorem paperHighSnrEc1_lt_zero_of_lt_one :
    ∃ p : RDFPowerAllocation,
      p.α₁ = 3 / 5 ∧ p.α₂ = 2 / 5 ∧ p.β₁ = 1 / 5 ∧ p.β₂ = 4 / 5 ∧ p.Ξ₁ = 1 / 2 ∧
      let η₁ := min (p.α₁ / p.α₂) (p.β₁ / (p.Ξ₁ * p.β₂))
      η₁ = 1 / 2 ∧ paperHighSnrEc η₁ = -1 / 2 ∧ paperHighSnrEc η₁ < 0 ∧ 0 < trueHighSnrEc η₁ := by
  let p := mkRDFAlloc (3 / 5) (2 / 5) (1 / 5) (4 / 5) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  have hη : min (p.α₁ / p.α₂) (p.β₁ / (p.Ξ₁ * p.β₂)) = 1 / 2 := by
    simp only [p, mkRDFAlloc]
    norm_num
  have hval : paperHighSnrEc (1 / 2) = -1 / 2 := by
    rw [paperHighSnrEc_apply, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  have hsigns := paperHighSnrEc_neg_of_lt_one (η := 1 / 2) (by norm_num) (by norm_num)
  rw [hη]
  exact ⟨rfl, hval, hsigns.1, hsigns.2⟩

/-- **Note 2 at simulation parameters (`kara_draft.tex:658`)**: at
$\alpha_1 = 9/10, \alpha_2 = 1/10, \beta_1 = 1/5, \beta_2 = 4/5, \Xi_1 = 1/10$, we have
$\eta_1 = 5/2$ and $\frac{1}{2}\log_2(5/2) < \frac{1}{2}\log_2(7/2)$. -/
theorem paperHighSnrEc1_sim_params_ne :
    ∃ p : RDFPowerAllocation,
      p.α₁ = 9 / 10 ∧ p.α₂ = 1 / 10 ∧ p.β₁ = 1 / 5 ∧ p.β₂ = 4 / 5 ∧ p.Ξ₁ = 1 / 10 ∧
      let η₁ := min (p.α₁ / p.α₂) (p.β₁ / (p.Ξ₁ * p.β₂))
      η₁ = 5 / 2 ∧ paperHighSnrEc η₁ < trueHighSnrEc η₁ := by
  let p := mkRDFAlloc (9 / 10) (1 / 10) (1 / 5) (4 / 5) (1 / 10) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  have hη : min (p.α₁ / p.α₂) (p.β₁ / (p.Ξ₁ * p.β₂)) = 5 / 2 := by
    simp only [p, mkRDFAlloc]
    norm_num
  rw [hη]
  exact ⟨rfl, paperHighSnrEc_lt_trueHighSnrEc (by norm_num)⟩

/-- **Note 2 (Eq. 24, `kara_draft.tex:674`)**: at
$\alpha_1 = 4/5, \alpha_2 = 1/5, \beta_1 = 1/5, \beta_2 = 4/5, \Xi_r = 1/2$, we have
$\eta_2 = \min(\alpha_2/(\Xi_r \alpha_1), \beta_2/\beta_1) = 1/2 < 1$, giving
$\frac{1}{2}\log_2 \eta_2 = -1/2 < 0 < \frac{1}{2}\log_2(1 + \eta_2)$. -/
theorem paperHighSnrEc2_lt_zero_of_lt_one :
    ∃ p : RDFPowerAllocation,
      p.α₁ = 4 / 5 ∧ p.α₂ = 1 / 5 ∧ p.β₁ = 1 / 5 ∧ p.β₂ = 4 / 5 ∧ p.ΞR = 1 / 2 ∧
      let η₂ := min (p.α₂ / (p.ΞR * p.α₁)) (p.β₂ / p.β₁)
      η₂ = 1 / 2 ∧ paperHighSnrEc η₂ = -1 / 2 ∧ paperHighSnrEc η₂ < 0 ∧ 0 < trueHighSnrEc η₂ := by
  let p := mkRDFAlloc (4 / 5) (1 / 5) (1 / 5) (4 / 5) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨p, rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only
  have hη : min (p.α₂ / (p.ΞR * p.α₁)) (p.β₂ / p.β₁) = 1 / 2 := by
    simp only [p, mkRDFAlloc]
    norm_num
  have hval : paperHighSnrEc (1 / 2) = -1 / 2 := by
    rw [paperHighSnrEc_apply, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
    ring
  have hsigns := paperHighSnrEc_neg_of_lt_one (η := 1 / 2) (by norm_num) (by norm_num)
  rw [hη]
  exact ⟨rfl, hval, hsigns.1, hsigns.2⟩

/-! ### 3. Note 3: Omitted saturation `Pᵢ(out) = 1` in Eqs. (28) and (29) -/

/-- The paper's literal unguarded outage probability expression for $D_1$ in Eq. (28)
(`kara_draft.tex:698`), omitting saturation to $1$ above the interference ceiling. -/
@[expose] def paperOp1 (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ) : ℝ :=
  1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) - φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1))

/-- Unfolding formula for `paperOp1`. -/
theorem paperOp1_def (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ) :
    paperOp1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ =
      1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1)) := rfl

/-- Evaluation lemma for `paperOp1`. -/
@[simp]
theorem paperOp1_apply (ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ) :
    paperOp1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ =
      1 - Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
        φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1)) := rfl

/-- The paper's literal unguarded outage probability expression for $D_2$ in Eq. (29)
(`kara_draft.tex:705`), omitting saturation to $1$ above the interference ceiling. -/
@[expose] def paperOp2 (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ) : ℝ :=
  1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) - φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2))

/-- Unfolding formula for `paperOp2`. -/
theorem paperOp2_def (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ) :
    paperOp2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ =
      1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
        φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2)) := rfl

/-- Evaluation lemma for `paperOp2`. -/
@[simp]
theorem paperOp2_apply (ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ) :
    paperOp2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ =
      1 - Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
        φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2)) := rfl

/-- **Note 3 (Eq. 28, `kara_draft.tex:698`)**: whenever $\phi_1$ exceeds both hop ceilings
$\alpha_1 / \alpha_2$ and $\beta_1 / (\beta_2 \Xi_1)$ with $\Xi_1 > 0$, `paperOp1` is strictly
negative, violating the probability axiom $0 \le P_1(\mathrm{out})$. -/
theorem paperOp1_neg_of_gt_ceilings {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂) (hΞ₁ : 0 < Ξ₁)
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hσSr : 0 < σSqSr) (hσR1 : 0 < σSqR1)
    (hφ₁_sr : α₁ / α₂ < φ₁) (hφ₁_r1 : β₁ / (β₂ * Ξ₁) < φ₁) :
    paperOp1 ρS ρR α₁ α₂ β₁ β₂ Ξ₁ σSqSr σSqR1 φ₁ < 0 := by
  have hφ₁_pos : 0 < φ₁ := lt_trans (div_pos hα₁ hα₂) hφ₁_sr
  have h1 : α₁ - α₂ * φ₁ < 0 := by
    rw [div_lt_iff₀ hα₂] at hφ₁_sr
    linarith
  have h2 : β₁ - β₂ * Ξ₁ * φ₁ < 0 := by
    rw [div_lt_iff₀ (mul_pos hβ₂ hΞ₁)] at hφ₁_r1
    linarith
  have hd1 : (α₁ - α₂ * φ₁) * ρS * σSqSr < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hρS) hσSr
  have hd2 : (β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2 hρR) hσR1
  have ht1 : 0 < -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hφ₁_pos) hd1
  have ht2 : 0 < -φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hφ₁_pos) hd2
  have hsum : 0 < -φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
      φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1) := by
    rw [sub_eq_add_neg, ← neg_div]
    exact add_pos ht1 ht2
  have hexp : 1 < Real.exp (-φ₁ / ((α₁ - α₂ * φ₁) * ρS * σSqSr) -
      φ₁ / ((β₁ - β₂ * Ξ₁ * φ₁) * ρR * σSqR1)) :=
    Real.one_lt_exp_iff.mpr hsum
  rw [paperOp1_apply]
  linarith

/-- On any probability space, when $\alpha_1 / \alpha_2 < \phi_1$, the true probability-space
outage probability $\mathbb{P}(\min\{\mathrm{SINR}_1^{(s,r)}, \mathrm{SINR}_1^{(r,1)}\} < \phi_1)$
equals $1$. -/
theorem trueOutageProb1_eq_one_of_gt_ceiling {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ρS ρR α₁ α₂ β₁ β₂ Ξ₁ φ₁ : ℝ} {γSr γR1 : Ω → ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hρS : 0 < ρS) (hγSr : ∀ ω, 0 ≤ γSr ω)
    (hφ₁ : α₁ / α₂ < φ₁) :
    P.real {ω | min (sinrR1Sr ρS α₁ α₂ (γSr ω)) (sinrR1R1 ρR β₁ β₂ Ξ₁ (γR1 ω)) < φ₁} = 1 := by
  have huniv : {ω | min (sinrR1Sr ρS α₁ α₂ (γSr ω)) (sinrR1R1 ρR β₁ β₂ Ξ₁ (γR1 ω)) < φ₁} =
      Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hlt : sinrR1Sr ρS α₁ α₂ (γSr ω) < (ρS * α₁) / (ρS * α₂) := by
      rw [sinrR1Sr_apply]
      exact sinrFrac_lt_div (mul_pos hρS hα₁) (mul_pos hρS hα₂) (hγSr ω)
    have hdiv : (ρS * α₁) / (ρS * α₂) = α₁ / α₂ := mul_div_mul_left α₁ α₂ hρS.ne'
    exact lt_of_le_of_lt (min_le_left _ _) (lt_trans (hdiv ▸ hlt) hφ₁)
  rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Concrete witness for Note 3 (Eq. 28): at $\alpha_1 = 0.8, \alpha_2 = 0.2, \beta_1 = 0.2,
\beta_2 = 0.8, \Xi_1 = 0.1, \rho_s = \rho_r = 100, \sigma_{s,r}^2 = 0.4, \sigma_{r,1}^2 = 10$ and
target rate $\acute{R}_1 = 2$ ($\phi_1 = 2^4 - 1 = 15 > \max(4, 2.5)$), `paperOp1` is strictly
negative while the true outage probability on `canonicalRelayFadingProcess` equals $1$. -/
theorem exists_paperOp1_neg_witness :
    ∃ (g : RelayLinkGeometry) (p : RDFPowerAllocation) (rTarget : ℝ),
      let φ₁ := (2 : ℝ) ^ (2 * rTarget) - 1
      rTarget = 2 ∧ φ₁ = 15 ∧
      paperOp1 g.ρS g.ρR p.α₁ p.α₂ p.β₁ p.β₂ p.Ξ₁ g.σSqSr g.σSqR1 φ₁ < 0 ∧
      let proc := canonicalRelayFadingProcess g
      ((InformationTheory.complexGaussian1D 0 g.σSqSr).prod
        ((InformationTheory.complexGaussian1D 0 g.σSqR1).prod
          (InformationTheory.complexGaussian1D 0 g.σSqR2))).real
        {ω | min (sinrR1Sr g.ρS p.α₁ p.α₂ (proc.γSr ω))
          (sinrR1R1 g.ρR p.β₁ p.β₂ p.Ξ₁ (proc.γR1 ω)) < φ₁} = 1 := by
  let p := mkRDFAlloc (4 / 5) (1 / 5) (1 / 5) (4 / 5) (1 / 10) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨simGeometry, p, 2, ?_⟩
  dsimp only
  have hφ : (2 : ℝ) ^ (2 * (2 : ℝ)) - 1 = 15 := by norm_num
  rw [hφ]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · exact paperOp1_neg_of_gt_ceilings p.hα₁ p.hα₂ p.hβ₂
      (by dsimp [p, mkRDFAlloc]; norm_num) simGeometry.hρS
      simGeometry.hρR simGeometry.σSqSr_pos simGeometry.σSqR1_pos
      (by dsimp [p, mkRDFAlloc]; norm_num) (by dsimp [p, mkRDFAlloc]; norm_num)
  · exact trueOutageProb1_eq_one_of_gt_ceiling p.hα₁ p.hα₂ simGeometry.hρS (fun ω ↦ sq_nonneg _)
      (by dsimp [p, mkRDFAlloc]; norm_num)

/-- **Note 3 (Eq. 29, `kara_draft.tex:705`)**: whenever $\phi_2$ exceeds both hop ceilings
$\alpha_2 / (\alpha_1 \Xi_r)$ and $\beta_2 / \beta_1$ with $\Xi_r > 0$, `paperOp2` is strictly
negative, violating $0 \le P_2(\mathrm{out})$. -/
theorem paperOp2_neg_of_gt_ceilings {ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hβ₁ : 0 < β₁) (hΞR : 0 < ΞR)
    (hρS : 0 < ρS) (hρR : 0 < ρR) (hσSr : 0 < σSqSr) (hσR2 : 0 < σSqR2)
    (hφ₂_sr : α₂ / (α₁ * ΞR) < φ₂) (hφ₂_r2 : β₂ / β₁ < φ₂) :
    paperOp2 ρS ρR α₁ α₂ β₁ β₂ ΞR σSqSr σSqR2 φ₂ < 0 := by
  have hφ₂_pos : 0 < φ₂ := lt_trans (div_pos hα₂ (mul_pos hα₁ hΞR)) hφ₂_sr
  have h1 : α₂ - α₁ * ΞR * φ₂ < 0 := by
    rw [div_lt_iff₀ (mul_pos hα₁ hΞR)] at hφ₂_sr
    linarith
  have h2 : β₂ - β₁ * φ₂ < 0 := by
    rw [div_lt_iff₀ hβ₁] at hφ₂_r2
    linarith
  have hd1 : (α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h1 hρS) hσSr
  have hd2 : (β₂ - β₁ * φ₂) * ρR * σSqR2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h2 hρR) hσR2
  have ht1 : 0 < -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hφ₂_pos) hd1
  have ht2 : 0 < -φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) :=
    div_pos_of_neg_of_neg (neg_lt_zero.mpr hφ₂_pos) hd2
  have hsum : 0 < -φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
      φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2) := by
    rw [sub_eq_add_neg, ← neg_div]
    exact add_pos ht1 ht2
  have hexp : 1 < Real.exp (-φ₂ / ((α₂ - α₁ * ΞR * φ₂) * ρS * σSqSr) -
      φ₂ / ((β₂ - β₁ * φ₂) * ρR * σSqR2)) :=
    Real.one_lt_exp_iff.mpr hsum
  rw [paperOp2_apply]
  linarith

/-! ### 4. Note 4: Swapped power weights in QPSK BEP Eqs. (35), (37), and (39)–(40) -/

/-- True conditional QPSK ($M_1 = M_2 = 4$) BEP for the lower-power SIC-detected symbol with
higher-power interference weight $w_{\mathrm{hi}}$ and desired signal weight $w_{\mathrm{lo}}$.
-/
@[expose] def trueQpskSicCondBep (wHi wLo ρ γ : ℝ) : ℝ :=
  gaussianQ (Real.sqrt (2 * (wLo / 2) * ρ * γ)) +
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ))

/-- Unfolding formula for `trueQpskSicCondBep`. -/
theorem trueQpskSicCondBep_def (wHi wLo ρ γ : ℝ) :
    trueQpskSicCondBep wHi wLo ρ γ =
      gaussianQ (Real.sqrt (2 * (wLo / 2) * ρ * γ)) +
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) :=
  rfl

/-- Evaluation lemma for `trueQpskSicCondBep`. -/
@[simp]
theorem trueQpskSicCondBep_apply (wHi wLo ρ γ : ℝ) :
    trueQpskSicCondBep wHi wLo ρ γ =
      gaussianQ (Real.sqrt (2 * (wLo / 2) * ρ * γ)) +
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) -
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) *
          gaussianQ (Real.sqrt (2 * ((2 * Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) :=
  rfl

/-- The paper's literal Eq. (35) conditional QPSK SIC BEP (`kara_draft.tex:748`), which swaps
$\alpha_1$ and $\alpha_2$ in $\nu_{2,1}^{(s,r)} = \alpha_1/2$ and
$\nu_{2,4}^{(s,r)}, \nu_{2,5}^{(s,r)} = (2\sqrt{\alpha_2} \mp \sqrt{\alpha_1})^2 / 2$. -/
@[expose] def paperEq35CondBep (α₁ α₂ ρ γ : ℝ) : ℝ :=
  trueQpskSicCondBep α₂ α₁ ρ γ

/-- Unfolding formula for `paperEq35CondBep`. -/
theorem paperEq35CondBep_def (α₁ α₂ ρ γ : ℝ) :
    paperEq35CondBep α₁ α₂ ρ γ = trueQpskSicCondBep α₂ α₁ ρ γ := rfl

/-- Evaluation lemma for `paperEq35CondBep`. -/
@[simp]
theorem paperEq35CondBep_apply (α₁ α₂ ρ γ : ℝ) :
    paperEq35CondBep α₁ α₂ ρ γ = trueQpskSicCondBep α₂ α₁ ρ γ := rfl

/-- True conditional QPSK ($M_1 = M_2 = 4$) ML BEP for the higher-power symbol with desired weight
$w_{\mathrm{hi}}$ and interference weight $w_{\mathrm{lo}}$. -/
@[expose] def trueQpskMlCondBep (wHi wLo ρ γ : ℝ) : ℝ :=
  (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
    (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ))

/-- Unfolding formula for `trueQpskMlCondBep`. -/
theorem trueQpskMlCondBep_def (wHi wLo ρ γ : ℝ) :
    trueQpskMlCondBep wHi wLo ρ γ =
      (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) :=
  rfl

/-- Evaluation lemma for `trueQpskMlCondBep`. -/
@[simp]
theorem trueQpskMlCondBep_apply (wHi wLo ρ γ : ℝ) :
    trueQpskMlCondBep wHi wLo ρ γ =
      (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi - Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) +
        (1 / 2) * gaussianQ (Real.sqrt (2 * ((Real.sqrt wHi + Real.sqrt wLo) ^ 2 / 2) * ρ * γ)) :=
  rfl

/-- The paper's literal Eq. (37) conditional QPSK ML BEP (`kara_draft.tex:757`), which sets
$\nu_{2,q}^{(r,2)} \triangleq \nu_{1,q}^{(s,r)}$ using Phase-1 weights $(\alpha_1, \alpha_2)$
instead of Phase-2 weights $(\beta_2, \beta_1)$. -/
@[expose] def paperEq37CondBep (α₁ α₂ ρ γ : ℝ) : ℝ :=
  trueQpskMlCondBep α₁ α₂ ρ γ

/-- Unfolding formula for `paperEq37CondBep`. -/
theorem paperEq37CondBep_def (α₁ α₂ ρ γ : ℝ) :
    paperEq37CondBep α₁ α₂ ρ γ = trueQpskMlCondBep α₁ α₂ ρ γ := rfl

/-- Evaluation lemma for `paperEq37CondBep`. -/
@[simp]
theorem paperEq37CondBep_apply (α₁ α₂ ρ γ : ℝ) :
    paperEq37CondBep α₁ α₂ ρ γ = trueQpskMlCondBep α₁ α₂ ρ γ := rfl

/-- The paper's literal conditional QPSK SIC BEP of Eq. (39) evaluated using the coefficient
definition printed immediately after Eq. (40) (`kara_draft.tex:769`), which copies
$\nu_{1,q}^{(r,1)} \triangleq \nu_{2,q}^{(s,r)}$ unchanged without substituting
$(\alpha_1, \alpha_2) \mapsto (\beta_2, \beta_1)$. -/
@[expose] def paperEq40CondBep (α₁ α₂ ρ γ : ℝ) : ℝ :=
  paperEq35CondBep α₁ α₂ ρ γ

/-- Unfolding formula for `paperEq40CondBep`. -/
theorem paperEq40CondBep_def (α₁ α₂ ρ γ : ℝ) :
    paperEq40CondBep α₁ α₂ ρ γ = paperEq35CondBep α₁ α₂ ρ γ := rfl

/-- Evaluation lemma for `paperEq40CondBep`. -/
@[simp]
theorem paperEq40CondBep_apply (α₁ α₂ ρ γ : ℝ) :
    paperEq40CondBep α₁ α₂ ρ γ = paperEq35CondBep α₁ α₂ ρ γ := rfl

private lemma sqrt_nine_tenths : Real.sqrt (9 / 10 : ℝ) = 3 * Real.sqrt (1 / 10 : ℝ) := by
  have h : (9 / 10 : ℝ) = 3 ^ 2 * (1 / 10 : ℝ) := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma two_mul_gaussianQ_three_lt_half_gaussianQ_one :
    2 * gaussianQ 3 < (1 / 2) * gaussianQ 1 := by
  have hpi : Real.sqrt (2 * Real.pi) < 3 := by
    have h2pi : 2 * Real.pi < 3 ^ 2 := by linarith [Real.pi_lt_four]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_lt_sqrt (by positivity) h2pi
  have hsqrt5 : Real.sqrt 5 < 3 := by
    have h5 : (5 : ℝ) < 3 ^ 2 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_lt_sqrt (by positivity) h5
  have hlow := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (1 : ℝ)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hlow
  have h1sq : (1 : ℝ) ^ 2 + 4 = 5 := by norm_num
  rw [h1sq] at hlow
  have hnum_pos : 0 < 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2 / 2))) := by
    positivity
  have hden1 : Real.sqrt 5 + 1 < 4 := by linarith
  have hstep1 :
      (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2 / 2)))) / 4 <
        (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2 / 2)))) /
          (Real.sqrt 5 + 1) :=
    div_lt_div_of_pos_left hnum_pos (by positivity) hden1
  have hinv_pi : (3 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hpi
  have hstep2 :
      Real.exp (-(1 / 2 : ℝ)) / 12 <
        (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 : ℝ) ^ 2 / 2)))) / 4 := by
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    have h12 : -((1 : ℝ) ^ 2 / 2) = -(1 / 2 : ℝ) := by norm_num
    rw [h12]
    nlinarith
  have hq1_lower : Real.exp (-(1 / 2 : ℝ)) / 24 < (1 / 2) * gaussianQ 1 := by
    linarith [lt_trans (lt_trans hstep2 hstep1) hlow]
  have hup := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := 3) (by norm_num)
  have hexp4 : (24 : ℝ) ≤ Real.exp 4 := by
    have hsum : (163 / 60 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      norm_num at hs
      linarith
    have hsq : (26569 / 3600 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have h4_eq : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
    rw [h4, h4_eq]
    nlinarith [sq_nonneg ((Real.exp 1) ^ 2)]
  have hexp_split : Real.exp (-(3 ^ 2 / 2 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) / Real.exp 4 := by
    rw [← Real.exp_sub]
    congr 1
    norm_num
  have hq3_upper : 2 * gaussianQ 3 < Real.exp (-(1 / 2 : ℝ)) / 24 := by
    have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ)) := Real.exp_pos _
    have h1 : 2 * gaussianQ 3 < Real.exp (-(3 ^ 2 / 2 : ℝ)) := by linarith
    rw [hexp_split] at h1
    have hdiv : Real.exp (-(1 / 2 : ℝ)) / Real.exp 4 ≤ Real.exp (-(1 / 2 : ℝ)) / 24 :=
      div_le_div_of_nonneg_left hexp_pos.le (by norm_num) hexp4
    linarith
  exact lt_trans hq3_upper hq1_lower

/-- **Note 4 (Eq. 35, `kara_draft.tex:748`)**: at $\alpha_1 = 0.9, \alpha_2 = 0.1$ and
$\rho_s = 10, \gamma_{s,r} = 1$, substituting the swapped weights of Eq. (35) yields a conditional
QPSK SIC BEP strictly smaller than both the true conditional QPSK SIC BEP and half the
single-user QPSK BEP $\frac{1}{2}Q(\sqrt{\alpha_2 \rho_s \gamma_{s,r}}) = \frac{1}{2}Q(1)$. -/
theorem paperEq35CondBep_lt_trueQpskSicCondBep_witness :
    paperEq35CondBep (9 / 10) (1 / 10) 10 1 < trueQpskSicCondBep (9 / 10) (1 / 10) 10 1 ∧
      paperEq35CondBep (9 / 10) (1 / 10) 10 1 <
        (1 / 2) * gaussianQ (Real.sqrt ((1 / 10) * 10 * 1)) := by
  have hs10 : Real.sqrt (1 / 10 : ℝ) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  have hpaper : paperEq35CondBep (9 / 10) (1 / 10) 10 1 =
      gaussianQ 3 + (1 / 2) * gaussianQ 2 - (1 / 2) * gaussianQ 4 -
        (1 / 2) * gaussianQ 1 + (1 / 2) * gaussianQ 5 := by
    simp only [paperEq35CondBep_apply, trueQpskSicCondBep_apply, sqrt_nine_tenths]
    have ha1 : Real.sqrt (2 * ((9 / 10 : ℝ) / 2) * 10 * 1) = 3 := by
      rw [show (2 : ℝ) * ((9 / 10) / 2) * 10 * 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have ha2 : Real.sqrt (2 * ((Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
        2 := by
      have hsq : (Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = 4 * (1 / 10 : ℝ) := by
        calc
          (Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = 4 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 4 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((4 * (1 / 10)) / 2) * 10 * 1 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have ha3 : Real.sqrt (2 * ((Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
        4 := by
      have hsq : (Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 = 16 * (1 / 10 : ℝ) := by
        calc
          (Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 =
              16 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 16 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((16 * (1 / 10)) / 2) * 10 * 1 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have ha4 :
        Real.sqrt (2 * ((2 * Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
          1 := by
      have hsq : (2 * Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = (1 / 10 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 1 / 10 := hs10
      rw [hsq, show (2 : ℝ) * ((1 / 10) / 2) * 10 * 1 = 1 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have ha5 :
        Real.sqrt (2 * ((2 * Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
          5 := by
      have hsq : (2 * Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 = 25 * (1 / 10 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 =
              25 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 25 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((25 * (1 / 10)) / 2) * 10 * 1 = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [ha1, ha2, ha3, ha4, ha5]
  have htrue : trueQpskSicCondBep (9 / 10) (1 / 10) 10 1 =
      gaussianQ 1 + (1 / 2) * gaussianQ 2 - (1 / 2) * gaussianQ 4 -
        (1 / 2) * gaussianQ 5 + (1 / 2) * gaussianQ 7 := by
    simp only [trueQpskSicCondBep_apply, sqrt_nine_tenths]
    have hb1 : Real.sqrt (2 * ((1 / 10 : ℝ) / 2) * 10 * 1) = 1 := by
      rw [show (2 : ℝ) * ((1 / 10) / 2) * 10 * 1 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb2 : Real.sqrt (2 * ((3 * Real.sqrt (1 / 10) - Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
        2 := by
      have hsq : (3 * Real.sqrt (1 / 10) - Real.sqrt (1 / 10)) ^ 2 = 4 * (1 / 10 : ℝ) := by
        calc
          (3 * Real.sqrt (1 / 10) - Real.sqrt (1 / 10)) ^ 2 = 4 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 4 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((4 * (1 / 10)) / 2) * 10 * 1 = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb3 : Real.sqrt (2 * ((3 * Real.sqrt (1 / 10) + Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
        4 := by
      have hsq : (3 * Real.sqrt (1 / 10) + Real.sqrt (1 / 10)) ^ 2 = 16 * (1 / 10 : ℝ) := by
        calc
          (3 * Real.sqrt (1 / 10) + Real.sqrt (1 / 10)) ^ 2 =
              16 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 16 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((16 * (1 / 10)) / 2) * 10 * 1 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb4 :
        Real.sqrt (2 * ((2 * (3 * Real.sqrt (1 / 10)) - Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
          5 := by
      have hsq : (2 * (3 * Real.sqrt (1 / 10)) - Real.sqrt (1 / 10)) ^ 2 = 25 * (1 / 10 : ℝ) := by
        calc
          (2 * (3 * Real.sqrt (1 / 10)) - Real.sqrt (1 / 10)) ^ 2 =
              25 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 25 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((25 * (1 / 10)) / 2) * 10 * 1 = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb5 :
        Real.sqrt (2 * ((2 * (3 * Real.sqrt (1 / 10)) + Real.sqrt (1 / 10)) ^ 2 / 2) * 10 * 1) =
          7 := by
      have hsq : (2 * (3 * Real.sqrt (1 / 10)) + Real.sqrt (1 / 10)) ^ 2 = 49 * (1 / 10 : ℝ) := by
        calc
          (2 * (3 * Real.sqrt (1 / 10)) + Real.sqrt (1 / 10)) ^ 2 =
              49 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 49 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq, show (2 : ℝ) * ((49 * (1 / 10)) / 2) * 10 * 1 = 7 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hb1, hb2, hb3, hb4, hb5]
  have hq1_pos : 0 < gaussianQ 1 := gaussianQ_pos 1
  have hq2_lt_q1 : gaussianQ 2 < gaussianQ 1 := strictAnti_gaussianQ (by norm_num)
  have hq4_pos : 0 < gaussianQ 4 := gaussianQ_pos 4
  have hq5_lt_q3 : gaussianQ 5 < gaussianQ 3 := strictAnti_gaussianQ (by norm_num)
  have hq7_pos : 0 < gaussianQ 7 := gaussianQ_pos 7
  have hmain := two_mul_gaussianQ_three_lt_half_gaussianQ_one
  have hsub : Real.sqrt ((1 / 10 : ℝ) * 10 * 1) = 1 := by
    rw [show (1 / 10 : ℝ) * 10 * 1 = 1 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hpaper, htrue, hsub]
  exact ⟨by linarith, by linarith⟩

private lemma sqrt_four_fifths : Real.sqrt (4 / 5 : ℝ) = 2 * Real.sqrt (1 / 5 : ℝ) := by
  have h : (4 / 5 : ℝ) = 2 ^ 2 * (1 / 5 : ℝ) := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma two_mul_gaussianQ_five_lt_half_gaussianQ_four :
    2 * gaussianQ 5 < (1 / 2) * gaussianQ 4 := by
  have hpi : Real.sqrt (2 * Real.pi) < 3 := by
    have h2pi : 2 * Real.pi < 3 ^ 2 := by linarith [Real.pi_lt_four]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_lt_sqrt (by positivity) h2pi
  have hsqrt20_lt : Real.sqrt ((4 : ℝ) ^ 2 + 4) < 5 := by
    have h20 : (4 : ℝ) ^ 2 + 4 < 5 ^ 2 := by norm_num
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using Real.sqrt_lt_sqrt (by positivity) h20
  have hlow := two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 4
  rw [TauCeti.Probability.gaussianPDFReal_zero_one] at hlow
  have hnum_pos : 0 < 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((4 : ℝ) ^ 2 / 2))) := by
    positivity
  have hden : Real.sqrt ((4 : ℝ) ^ 2 + 4) + 4 < 9 := by linarith
  have hstep1 :
      (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((4 : ℝ) ^ 2 / 2)))) / 9 <
        (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((4 : ℝ) ^ 2 / 2)))) /
          (Real.sqrt ((4 : ℝ) ^ 2 + 4) + 4) :=
    div_lt_div_of_pos_left hnum_pos (by positivity) hden
  have hinv_pi : (3 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hpi
  have hstep2 :
      Real.exp (-8 : ℝ) / 27 <
        (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((4 : ℝ) ^ 2 / 2)))) / 9 := by
    have hexp_pos : 0 < Real.exp (-8 : ℝ) := Real.exp_pos _
    have h42 : -((4 : ℝ) ^ 2 / 2) = -8 := by norm_num
    rw [h42]
    nlinarith
  have hq4_lower : Real.exp (-8 : ℝ) / 54 < (1 / 2) * gaussianQ 4 := by
    linarith [lt_trans (lt_trans hstep2 hstep1) hlow]
  have hup := gaussianQ_lt_half_mul_exp_neg_sq_div_two (x := 5) (by norm_num)
  have hexp4 : (54 : ℝ) ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    have hsum : (163 / 60 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hs
      norm_num at hs
      linarith
    have hsq : (26569 / 3600 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    have h4_eq : (Real.exp 1) ^ 4 = ((Real.exp 1) ^ 2) ^ 2 := by ring
    rw [h4, h4_eq]
    nlinarith [sq_nonneg ((Real.exp 1) ^ 2)]
  have hexp_split : Real.exp (-(5 ^ 2 / 2 : ℝ)) = Real.exp (-8 : ℝ) / Real.exp (9 / 2 : ℝ) := by
    rw [← Real.exp_sub]
    congr 1
    norm_num
  have hexp4_le : Real.exp 4 ≤ Real.exp (9 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have hq5_upper : 2 * gaussianQ 5 < Real.exp (-8 : ℝ) / 54 := by
    have h1 : 2 * gaussianQ 5 < Real.exp (-(5 ^ 2 / 2 : ℝ)) := by linarith
    rw [hexp_split] at h1
    have hdiv : Real.exp (-8 : ℝ) / Real.exp (9 / 2 : ℝ) ≤ Real.exp (-8 : ℝ) / 54 :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) (le_trans hexp4 hexp4_le)
    linarith [Real.exp_pos (-8 : ℝ)]
  exact lt_trans hq5_upper hq4_lower

/-- **Note 4 (Eq. 37, `kara_draft.tex:757`)**: at $\alpha_1 = 0.9, \alpha_2 = 0.1,
\beta_1 = 0.2, \beta_2 = 0.8$ and $\rho_r = 80, \gamma_{r,2} = 1$, equating $\nu_{2,q}^{(r,2)}$ to
Phase-1 $\nu_{1,q}^{(s,r)}$ instead of substituting
$(\alpha_1, \alpha_2) \mapsto (\beta_2, \beta_1)$ gives
`paperEq37CondBep (9/10) (1/10) 80 1 ≠ trueQpskMlCondBep (4/5) (1/5) 80 1`. -/
theorem paperEq37CondBep_ne_trueQpskMlCondBep_witness :
    paperEq37CondBep (9 / 10) (1 / 10) 80 1 ≠ trueQpskMlCondBep (4 / 5) (1 / 5) 80 1 := by
  have hs10 : Real.sqrt (1 / 10 : ℝ) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt (1 / 5 : ℝ) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hpaper : paperEq37CondBep (9 / 10) (1 / 10) 80 1 =
      (1 / 2) * gaussianQ (Real.sqrt 32) + (1 / 2) * gaussianQ (Real.sqrt 128) := by
    simp only [paperEq37CondBep_apply, trueQpskMlCondBep_apply, sqrt_nine_tenths]
    have ha1 : Real.sqrt (2 * ((3 * Real.sqrt (1 / 10) - Real.sqrt (1 / 10)) ^ 2 / 2) * 80 * 1) =
        Real.sqrt 32 := by
      have hsq : (3 * Real.sqrt (1 / 10) - Real.sqrt (1 / 10)) ^ 2 = 4 * (1 / 10 : ℝ) := by
        calc
          (3 * Real.sqrt (1 / 10) - Real.sqrt (1 / 10)) ^ 2 = 4 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 4 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq]
      congr 1
      norm_num
    have ha2 : Real.sqrt (2 * ((3 * Real.sqrt (1 / 10) + Real.sqrt (1 / 10)) ^ 2 / 2) * 80 * 1) =
        Real.sqrt 128 := by
      have hsq : (3 * Real.sqrt (1 / 10) + Real.sqrt (1 / 10)) ^ 2 = 16 * (1 / 10 : ℝ) := by
        calc
          (3 * Real.sqrt (1 / 10) + Real.sqrt (1 / 10)) ^ 2 =
              16 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 16 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq]
      congr 1
      norm_num
    rw [ha1, ha2]
  have htrue : trueQpskMlCondBep (4 / 5) (1 / 5) 80 1 =
      (1 / 2) * gaussianQ 4 + (1 / 2) * gaussianQ 12 := by
    simp only [trueQpskMlCondBep_apply, sqrt_four_fifths]
    have hb1 : Real.sqrt (2 * ((2 * Real.sqrt (1 / 5) - Real.sqrt (1 / 5)) ^ 2 / 2) * 80 * 1) =
        4 := by
      have hsq : (2 * Real.sqrt (1 / 5) - Real.sqrt (1 / 5)) ^ 2 = (1 / 5 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 5) - Real.sqrt (1 / 5)) ^ 2 = Real.sqrt (1 / 5) ^ 2 := by ring
          _ = 1 / 5 := hs5
      rw [hsq, show (2 : ℝ) * ((1 / 5) / 2) * 80 * 1 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb2 : Real.sqrt (2 * ((2 * Real.sqrt (1 / 5) + Real.sqrt (1 / 5)) ^ 2 / 2) * 80 * 1) =
        12 := by
      have hsq : (2 * Real.sqrt (1 / 5) + Real.sqrt (1 / 5)) ^ 2 = 9 * (1 / 5 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 5) + Real.sqrt (1 / 5)) ^ 2 = 9 * Real.sqrt (1 / 5) ^ 2 := by ring
          _ = 9 * (1 / 5 : ℝ) := by rw [hs5]
      rw [hsq, show (2 : ℝ) * ((9 * (1 / 5)) / 2) * 80 * 1 = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hb1, hb2]
  have h5_lt_s32 : (5 : ℝ) < Real.sqrt 32 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) ^ 2 < 32)
  have h5_lt_s128 : (5 : ℝ) < Real.sqrt 128 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) ^ 2 < 128)
  have hq32_lt_q5 : gaussianQ (Real.sqrt 32) < gaussianQ 5 := strictAnti_gaussianQ h5_lt_s32
  have hq128_lt_q5 : gaussianQ (Real.sqrt 128) < gaussianQ 5 := strictAnti_gaussianQ h5_lt_s128
  have hq5_pos : 0 < gaussianQ 5 := gaussianQ_pos 5
  have hq12_pos : 0 < gaussianQ 12 := gaussianQ_pos 12
  have hmain := two_mul_gaussianQ_five_lt_half_gaussianQ_four
  rw [hpaper, htrue]
  linarith

/-- **Note 4 (Eq. (39) with coefficient clause after Eq. (40), `kara_draft.tex:769`)**: at
$\alpha_1 = 0.9, \alpha_2 = 0.1, \beta_1 = 0.2, \beta_2 = 0.8$ and $\rho_r = 80, \gamma_{r,1} = 1$,
copying $\nu_{1,q}^{(r,1)} \triangleq \nu_{2,q}^{(s,r)}$ unchanged without substituting
$(\alpha_1, \alpha_2) \mapsto (\beta_2, \beta_1)$ gives
`paperEq40CondBep (9/10) (1/10) 80 1 ≠ trueQpskSicCondBep (4/5) (1/5) 80 1`. -/
theorem paperEq40CondBep_ne_trueQpskSicCondBep_witness :
    paperEq40CondBep (9 / 10) (1 / 10) 80 1 ≠ trueQpskSicCondBep (4 / 5) (1 / 5) 80 1 := by
  have hs10 : Real.sqrt (1 / 10 : ℝ) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt (1 / 5 : ℝ) ^ 2 = 1 / 5 := Real.sq_sqrt (by norm_num)
  have hpaper : paperEq40CondBep (9 / 10) (1 / 10) 80 1 =
      gaussianQ (Real.sqrt 72) + (1 / 2) * gaussianQ (Real.sqrt 32) -
        (1 / 2) * gaussianQ (Real.sqrt 128) - (1 / 2) * gaussianQ (Real.sqrt 8) +
        (1 / 2) * gaussianQ (Real.sqrt 200) := by
    simp only [paperEq40CondBep_apply, paperEq35CondBep_apply, trueQpskSicCondBep_apply,
      sqrt_nine_tenths]
    have ha1 : Real.sqrt (2 * ((9 / 10 : ℝ) / 2) * 80 * 1) = Real.sqrt 72 := by
      congr 1; norm_num
    have ha2 : Real.sqrt (2 * ((Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 80 * 1) =
        Real.sqrt 32 := by
      have hsq : (Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = 4 * (1 / 10 : ℝ) := by
        calc
          (Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = 4 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 4 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq]
      congr 1
      norm_num
    have ha3 : Real.sqrt (2 * ((Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 80 * 1) =
        Real.sqrt 128 := by
      have hsq : (Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 = 16 * (1 / 10 : ℝ) := by
        calc
          (Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 =
              16 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 16 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq]
      congr 1
      norm_num
    have ha4 :
        Real.sqrt (2 * ((2 * Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 80 * 1) =
          Real.sqrt 8 := by
      have hsq : (2 * Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = (1 / 10 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 10) - 3 * Real.sqrt (1 / 10)) ^ 2 = Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 1 / 10 := hs10
      rw [hsq]
      congr 1
      norm_num
    have ha5 :
        Real.sqrt (2 * ((2 * Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 / 2) * 80 * 1) =
          Real.sqrt 200 := by
      have hsq : (2 * Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 = 25 * (1 / 10 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 10) + 3 * Real.sqrt (1 / 10)) ^ 2 =
              25 * Real.sqrt (1 / 10) ^ 2 := by ring
          _ = 25 * (1 / 10 : ℝ) := by rw [hs10]
      rw [hsq]
      congr 1
      norm_num
    rw [ha1, ha2, ha3, ha4, ha5]
  have htrue : trueQpskSicCondBep (4 / 5) (1 / 5) 80 1 =
      (3 / 2) * gaussianQ 4 - gaussianQ 12 + (1 / 2) * gaussianQ 20 := by
    simp only [trueQpskSicCondBep_apply, sqrt_four_fifths]
    have hb1 : Real.sqrt (2 * ((1 / 5 : ℝ) / 2) * 80 * 1) = 4 := by
      rw [show (2 : ℝ) * ((1 / 5) / 2) * 80 * 1 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb2 : Real.sqrt (2 * ((2 * Real.sqrt (1 / 5) - Real.sqrt (1 / 5)) ^ 2 / 2) * 80 * 1) =
        4 := by
      have hsq : (2 * Real.sqrt (1 / 5) - Real.sqrt (1 / 5)) ^ 2 = (1 / 5 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 5) - Real.sqrt (1 / 5)) ^ 2 = Real.sqrt (1 / 5) ^ 2 := by ring
          _ = 1 / 5 := hs5
      rw [hsq, show (2 : ℝ) * ((1 / 5) / 2) * 80 * 1 = 4 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb3 : Real.sqrt (2 * ((2 * Real.sqrt (1 / 5) + Real.sqrt (1 / 5)) ^ 2 / 2) * 80 * 1) =
        12 := by
      have hsq : (2 * Real.sqrt (1 / 5) + Real.sqrt (1 / 5)) ^ 2 = 9 * (1 / 5 : ℝ) := by
        calc
          (2 * Real.sqrt (1 / 5) + Real.sqrt (1 / 5)) ^ 2 = 9 * Real.sqrt (1 / 5) ^ 2 := by ring
          _ = 9 * (1 / 5 : ℝ) := by rw [hs5]
      rw [hsq, show (2 : ℝ) * ((9 * (1 / 5)) / 2) * 80 * 1 = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb4 :
        Real.sqrt (2 * ((2 * (2 * Real.sqrt (1 / 5)) - Real.sqrt (1 / 5)) ^ 2 / 2) * 80 * 1) =
          12 := by
      have hsq : (2 * (2 * Real.sqrt (1 / 5)) - Real.sqrt (1 / 5)) ^ 2 = 9 * (1 / 5 : ℝ) := by
        calc
          (2 * (2 * Real.sqrt (1 / 5)) - Real.sqrt (1 / 5)) ^ 2 =
              9 * Real.sqrt (1 / 5) ^ 2 := by ring
          _ = 9 * (1 / 5 : ℝ) := by rw [hs5]
      rw [hsq, show (2 : ℝ) * ((9 * (1 / 5)) / 2) * 80 * 1 = 12 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hb5 :
        Real.sqrt (2 * ((2 * (2 * Real.sqrt (1 / 5)) + Real.sqrt (1 / 5)) ^ 2 / 2) * 80 * 1) =
          20 := by
      have hsq : (2 * (2 * Real.sqrt (1 / 5)) + Real.sqrt (1 / 5)) ^ 2 = 25 * (1 / 5 : ℝ) := by
        calc
          (2 * (2 * Real.sqrt (1 / 5)) + Real.sqrt (1 / 5)) ^ 2 =
              25 * Real.sqrt (1 / 5) ^ 2 := by ring
          _ = 25 * (1 / 5 : ℝ) := by rw [hs5]
      rw [hsq, show (2 : ℝ) * ((25 * (1 / 5)) / 2) * 80 * 1 = 20 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hb1, hb2, hb3, hb4, hb5]
    ring
  have h5_lt_s32 : (5 : ℝ) < Real.sqrt 32 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) ^ 2 < 32)
  have h5_lt_s72 : (5 : ℝ) < Real.sqrt 72 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) ^ 2 < 72)
  have h5_lt_s200 : (5 : ℝ) < Real.sqrt 200 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) ^ 2 < 200)
  have hq32_lt_q5 : gaussianQ (Real.sqrt 32) < gaussianQ 5 := strictAnti_gaussianQ h5_lt_s32
  have hq72_lt_q5 : gaussianQ (Real.sqrt 72) < gaussianQ 5 := strictAnti_gaussianQ h5_lt_s72
  have hq200_lt_q5 : gaussianQ (Real.sqrt 200) < gaussianQ 5 := strictAnti_gaussianQ h5_lt_s200
  have hq128_pos : 0 < gaussianQ (Real.sqrt 128) := gaussianQ_pos _
  have hq8_pos : 0 < gaussianQ (Real.sqrt 8) := gaussianQ_pos _
  have hq12_lt_q4 : gaussianQ 12 < gaussianQ 4 := strictAnti_gaussianQ (by norm_num)
  have hq20_pos : 0 < gaussianQ 20 := gaussianQ_pos 20
  have hmain := two_mul_gaussianQ_five_lt_half_gaussianQ_four
  rw [hpaper, htrue]
  linarith

/-! ### 5. Note 5: Sign and summation discrepancies in Eqs. (30)–(31) -/

/-- The union probability $p_1 + p_2 - p_1 p_2$ corresponding to subtracting the intersection
once in Eq. (30) (`kara_draft.tex:713`). -/
@[expose] def paperEq30Prob (p₁ p₂ : ℝ) : ℝ :=
  p₁ + p₂ - p₁ * p₂

/-- Unfolding formula for `paperEq30Prob`. -/
theorem paperEq30Prob_def (p₁ p₂ : ℝ) : paperEq30Prob p₁ p₂ = p₁ + p₂ - p₁ * p₂ := rfl

/-- Evaluation lemma for `paperEq30Prob`. -/
@[simp]
theorem paperEq30Prob_apply (p₁ p₂ : ℝ) : paperEq30Prob p₁ p₂ = p₁ + p₂ - p₁ * p₂ := rfl

/-- The true modulo-2 end-to-end bit error probability $p_1(1 - p_2) + (1 - p_1)p_2 =
p_1 + p_2 - 2 p_1 p_2$ from Eq. (32) (`kara_draft.tex:733`). -/
@[expose] def trueE2eBep (p₁ p₂ : ℝ) : ℝ :=
  p₁ * (1 - p₂) + (1 - p₁) * p₂

/-- Unfolding formula for `trueE2eBep`. -/
theorem trueE2eBep_def (p₁ p₂ : ℝ) : trueE2eBep p₁ p₂ = p₁ * (1 - p₂) + (1 - p₁) * p₂ := rfl

/-- Evaluation lemma for `trueE2eBep`. -/
@[simp]
theorem trueE2eBep_apply (p₁ p₂ : ℝ) : trueE2eBep p₁ p₂ = p₁ * (1 - p₂) + (1 - p₁) * p₂ := rfl

/-- **Note 5 (Eq. 30 vs. Eq. 32, `kara_draft.tex:713, 733`)**: for all $p_1, p_2 > 0$,
`paperEq30Prob p₁ p₂` exceeds `trueE2eBep p₁ p₂` by $p_1 p_2 > 0$. -/
theorem paperEq30Prob_gt_trueE2eBep {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    trueE2eBep p₁ p₂ < paperEq30Prob p₁ p₂ ∧
      paperEq30Prob p₁ p₂ - trueE2eBep p₁ p₂ = p₁ * p₂ := by
  simp only [paperEq30Prob_apply, trueE2eBep_apply]
  have hmul : 0 < p₁ * p₂ := mul_pos hp₁ hp₂
  exact ⟨by linarith, by ring⟩

/-- Concrete witness for Eq. (30) vs. Eq. (32): at $p_1 = p_2 = 1/2$, `paperEq30Prob` gives
$3/4 \ne 1/2 = \mathrm{trueE2eBep}$, and at $p_1 = p_2 = 3/4$, `paperEq30Prob` gives
$15/16 > 1/2 > 3/8 = \mathrm{trueE2eBep}$. -/
theorem paperEq30Prob_witness :
    paperEq30Prob (1 / 2) (1 / 2) = 3 / 4 ∧ trueE2eBep (1 / 2) (1 / 2) = 1 / 2 ∧
      1 / 2 < paperEq30Prob (3 / 4) (3 / 4) ∧ trueE2eBep (3 / 4) (3 / 4) < 1 / 2 := by
  simp only [paperEq30Prob_apply, trueE2eBep_apply]
  norm_num

/-- Set-cardinality identity explaining Eq. (30) (`kara_draft.tex:713`): subtracting
$|E_1 \cap E_2|$ once yields $|E_1 \cup E_2|$, whereas end-to-end modulo-2 error cancellation
$|E_1 \triangle E_2| = |(E_1 \setminus E_2) \cup (E_2 \setminus E_1)|$ requires subtracting
$2 |E_1 \cap E_2|$. -/
theorem finset_symmDiff_card_eq_add_sub_two_inter {n : ℕ} (e₁ e₂ : Finset (Fin n)) :
    ((e₁ \ e₂) ∪ (e₂ \ e₁)).card + 2 * (e₁ ∩ e₂).card = e₁.card + e₂.card ∧
      (e₁ ∪ e₂).card + (e₁ ∩ e₂).card = e₁.card + e₂.card := by
  refine ⟨?_, Finset.card_union_add_card_inter e₁ e₂⟩
  have hdisj : Disjoint (e₁ \ e₂) (e₂ \ e₁) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  have hs1 : (e₁ \ e₂).card + (e₁ ∩ e₂).card = e₁.card := Finset.card_sdiff_add_card_inter e₁ e₂
  have hs2 : (e₂ \ e₁).card + (e₂ ∩ e₁).card = e₂.card := Finset.card_sdiff_add_card_inter e₂ e₁
  rw [Finset.card_union_of_disjoint hdisj, Finset.inter_comm e₂ e₁] at *
  omega

/-- The unnormalized triple sum in Eq. (31) (`kara_draft.tex:722`) evaluated over all
$(k, l \ne k, p \ne l)$ without conditioning on the relay decision or normalizing by the
constellation prior. -/
@[expose] def paperEq31TripleSum (m : ℕ) (n1 n2 : Fin m → Fin m → ℝ) : ℝ :=
  (1 / ((m : ℝ) * Real.logb 2 m)) *
    ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ∑ p ∈ Finset.univ.erase l,
      (n1 k l + n2 l p - n1 k l * n2 l p)

/-- Unfolding formula for `paperEq31TripleSum`. -/
theorem paperEq31TripleSum_def (m : ℕ) (n1 n2 : Fin m → Fin m → ℝ) :
    paperEq31TripleSum m n1 n2 =
      (1 / ((m : ℝ) * Real.logb 2 m)) *
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ∑ p ∈ Finset.univ.erase l,
          (n1 k l + n2 l p - n1 k l * n2 l p) :=
  rfl

/-- Evaluation lemma for `paperEq31TripleSum`. -/
@[simp]
theorem paperEq31TripleSum_apply (m : ℕ) (n1 n2 : Fin m → Fin m → ℝ) :
    paperEq31TripleSum m n1 n2 =
      (1 / ((m : ℝ) * Real.logb 2 m)) *
        ∑ k : Fin m, ∑ l ∈ Finset.univ.erase k, ∑ p ∈ Finset.univ.erase l,
          (n1 k l + n2 l p - n1 k l * n2 l p) :=
  rfl

/-- **Note 5 (Eq. 31, `kara_draft.tex:722`)**: for QPSK ($M_i = 4$) with uniform transition
bit-error contribution $1/2$, the unnormalized triple sum in Eq. (31) evaluates to
$27 / 8 > 1$, exceeding unity and failing to define a valid bit error probability. -/
theorem paperEq31TripleSum_gt_one_witness :
    paperEq31TripleSum 4 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) = 27 / 8 ∧
      1 < paperEq31TripleSum 4 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) := by
  have hlog : Real.logb 2 (4 : ℕ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hsum :
      (∑ k : Fin 4, ∑ l ∈ Finset.univ.erase k, ∑ p ∈ Finset.univ.erase l,
        ((1 / 2 : ℝ) + 1 / 2 - (1 / 2) * (1 / 2))) = 27 := by
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have heq : paperEq31TripleSum 4 (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 1 / 2) = 27 / 8 := by
    rw [paperEq31TripleSum_apply, hlog, hsum]
    norm_num
  exact ⟨heq, by linarith⟩

end Papers.arxiv_2004_12353

end
